From Candidate Require Import ProofBatch0028 ProofBatch0021 ProofBatch0020 ProofBatch0014 ProofBatch0012 ProofBatch0013 ProofBatch0000 ProofBatch0003 ProofBatch0006 ProofBatch0038 ProofBatch0023 ProofBatch0039 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0004 ProofBatch0002 ProofBatch0037 ProofBatch0011 ProofBatch0024 ProofBatch0001 ProofBatch0033 ProofBatch0045 ProofBatch0042 ProofBatch0026 ProofBatch0009 ProofBatch0010 ProofBatch0005 ProofBatch0007 ProofBatch0008 ProofBatch0027 ProofBatch0025 ProofBatch0030 ProofBatch0031 ProofBatch0041 ProofBatch0044 ProofBatch0022 ProofBatch0017 ProofBatch0043 ProofBatch0034.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.

Module Qza00.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import Qz384 Qz2a0 Qz29e Qz1c7 Qz195 Qz191 Qz1a2 Qz194 Qz19b Qz3 Qz1a3 Qz7e Qz5 Qzdb Qz192 Qz1.
Open Scope N_scope.
Local Opaque guest_table.
Definition constructor_tail:=match find_binding(strlit "hdr") attempt_body with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qza00.

Module Qza01.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Definition outside_system f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_general_purpose_requests";"process_checked_system_transaction";"process_unchecked_system_transaction"]).
Example header_excludes_system:forallb(excluded_entry system_body_marker outside_system)(functions guestAst)=true /\excludes_site system_body_marker outside_system payload_header_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qza01.

Module Qza02.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz159 Qz19f Qz1a3 Qz7f Qz3e Qzdb Qz4d Qz79f Qz19b.
Definition limit_store_tail:=Seq(gas_copy 104 88)(Seq(gas_copy 112 96)copy_tail).
Definition reaches_copy_framed(p:prog 64):=forall F(s t:state 64 F)hdr ret,
mapped s ->has_word s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached p s limit_store_tail pre /\evaluate(limit_store_tail,pre)=(Some(panSem.Return ret),last) /\
has_word pre(strlit "h")hdr /\FLOOKUP(locals pre)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\forall a,w2n a<w2n hdr ->memory pre a=memory s a.
Lemma copy_frame_here:reaches_copy_framed limit_store_tail.
Proof. intros F s t h ret M H B E;exists s,t;split;[apply reached_root|];auto. Qed.
Lemma copy_frame_store addr val off q:fixed_offset(strlit "h")addr=Some off ->off<248 ->reaches_copy_framed q ->
reaches_copy_framed(Seq(Store addr val)q).
Proof.
intros Offset Small Tail F s t h r M H B E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & S & R).
assert(Hu:has_word u(strlit "h")h) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ S));exact H).
destruct(Tail F u t h r (mapped_preserved _ _ _ _ S M) Hu B R) as(pre & last & At & Run & Hp & Pl & Kept).
exists pre,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|].
split;[exact Run|];split;[exact Hp|];split;[rewrite Pl,(proj1(store_keeps_bindings _ _ _ _ S));reflexivity|];intros a Lo;rewrite Kept by exact Lo.
exact(proj1(record_store _ 248 addr val off Offset Small F s u None h a M H B Lo S)).
Qed.
Lemma copy_frame_alloc k sh args q:k<>strlit "h" ->k<>strlit "pl" ->reaches_copy_framed q ->
reaches_copy_framed(DecCall k sh(strlit "alloc")args q).
Proof.
intros Ne Npl Tail F s t h r M H B E.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E) as(vs & pc & ls & rt & v & z & end_ & Args & L & _ & Call & Cont & Run).
rewrite(proj1 M) in L;pose proof(allocating_call_memory _ _ _ _ (dec_clock s) _ _ L (proj1 M) Call) as Mem.
lazymatch type of Run with evaluate(_,?st)=_=>set(bound:=st) in * end.
assert(Hb:has_word bound(strlit "h")h) by(apply bind_other;[exact Ne|exact H]).
destruct(Tail F bound end_ h r (mapped_preserved _ _ _ _ Call M) Hb B Run) as(pre & last & At & Pay & Hp & Pl & Keep).
exists pre,last;split;[eapply reached_trans;eassumption|];split;[exact Pay|];split;[exact Hp|];split.
- rewrite Pl;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a Lo;rewrite Keep by exact Lo;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Definition after_ommers_hash:=match byte_tail with Seq _ q=>q|_=>panLang.Skip end.
Theorem after_ommers_preserves_payload:reaches_copy_framed after_ommers_hash.
Proof.
unfold after_ommers_hash,byte_tail,marked_tail;cbn [prefix_target byte_prefix payload_header_body function_body guestFn_payload_header body].
repeat first[exact copy_frame_here|eapply copy_frame_store;[reflexivity|vm_compute;reflexivity|]|apply copy_frame_alloc;[discriminate|discriminate|]].
Qed.
End Qza02.

Module Qza03.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz159 Qz19f Qz1a3 Qz7f Qzdb Qz4d Qz79f Qz19b.
Import Qz195 Qza02 Qz6a3 Qza4 Qz7 Qz400 Qz29e.
Import Qz4d4 Qz194 Qz3e.
Definition header_record_fields:=match payload_header_body with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ p))=>p|_=>panLang.Skip end.
Definition header_ommer_alloc:=match header_record_fields with Seq _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.




Definition header_write_frame(p:prog 64):=forall F(s t:state 64 F)hdr a,mapped s ->has_word s(strlit "h")hdr ->
w2n hdr+248<=dimword 64 ->w2n a+8<=w2n hdr ->evaluate(p,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\memory t a=memory s a.
Lemma header_clear_frame:header_write_frame(dynamic_clear(loc "h")(panLang.Const(n2w 248))).
Proof.
intros F s t hdr a M H B Lo E.
destruct(dynamic_clear_range s t (loc "h")(panLang.Const(n2w 248)) hdr 248 (proj1 M) H eq_refl eq_refl B E) as(L & G & Mem).
exact(conj L(conj G(Mem a(or_introl Lo)))).
Qed.
Lemma header_store_frame addr val off:fixed_offset(strlit "h")addr=Some off ->off<248 ->header_write_frame(Store addr val).
Proof.
intros Offset Small F s t hdr a M H B Lo E;destruct(record_store _ 248 addr val off Offset Small F s t None hdr a M H B ltac:(lia) E) as(Mem & G).
exact(conj(proj1(store_keeps_bindings _ _ _ _ E))(conj G Mem)).
Qed.
End Qza03.

Module Qza04.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz159 Qz19f Qz1a3 Qz7f Qz3e Qzdb Qz4d Qz79f Qz19b.
Import Qz195 Qza02 Qz6a3 Qza4 Qz7 Qz400 Qz29e.
Definition ommers_hash:=discard "keccak256"[loc "tmp";panLang.Const(n2w 1);loc "oh"].
Example ommers_hash_site:byte_tail=Seq ommers_hash after_ommers_hash.
Proof. reflexivity. Qed.
End Qza04.

Module Qza05.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46.
Import Qz6ad Qz2f5.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz159 Qz19f Qz1a3 Qz7f Qz3e Qzdb Qz4d Qz79f Qz19b.
Import Qz400 Qz7 Qze8 Qz4b Qz7ce Qz22 Qz7ae Qz63 Qz49.
Lemma reached_literal_allocation {F}(start s t:state 64 F) root key tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->
reached root start (DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail)s ->
evaluate(DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
globals b=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w n))) /\
w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin).
Proof.
intros M Ptr Bound Small Path Run;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Path Run)
as(vs & pc & ls & rt & val & z & fin & Args & Look & _ & Call & Cont & Body).
injection Args as <-. unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & H & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
specialize(Room Bound);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end.
split;[exact Cont|];split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|].
split;[exact Gl|];auto.
Qed.
End Qza05.

Module Qza06.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz159 Qz19f Qz1a3 Qz7f Qzdb Qz4d Qz79f Qz19b.
Import Qz195 Qza02 Qz6a3 Qza4 Qz7 Qz400 Qz29e.
Import Qz4d4 Qz194 Qz3e.

Import Qza03.
Definition all_cells_to_ommer(p:prog 64):=forall F(s t:state 64 F) ret hdr,
mapped s ->has_word s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached p s header_ommer_alloc u /\mapped u /\locals u=locals s /\globals u=globals s /\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a) /\evaluate(header_ommer_alloc,u)=(Some(panSem.Return ret),last).
Lemma ommer_frame_done:all_cells_to_ommer header_ommer_alloc.
Proof. intros F s t ret hdr M H Lo Fit E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma ommer_frame_step x q:falls_through x=true ->header_write_frame x ->all_cells_to_ommer q ->all_cells_to_ommer(Seq x q).
Proof.
intros Fall Frame Tail F s t ret hdr M H Lo Fit E;destruct(returning_sequence x q s t ret Fall E)as(v & X & R).
destruct(Frame F s v hdr (n2w 0) M H Fit ltac:(exact Lo) X)as(L & G & _).
assert(Hv:has_word v(strlit "h")hdr)by(unfold has_word;rewrite L;exact H).
destruct(Tail F v t ret hdr (mapped_preserved _ _ _ _ X M) Hv Lo Fit R)as(u & last & At & Mu & Lu & Gu & Keep & End).
exists u,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,X]|exact At]|].
split;[exact Mu|split;[congruence|split;[congruence|split;[|exact End]]]].
intros a Below;rewrite Keep by exact Below;exact(proj2(proj2(Frame F s v hdr a M H Fit Below X))).
Qed.
Theorem all_initial_header_fields:all_cells_to_ommer header_record_fields.
Proof.
unfold header_record_fields;cbn[payload_header_body function_body guestFn_payload_header body].
repeat first[exact ommer_frame_done|apply ommer_frame_step;[reflexivity|first[exact header_clear_frame|eapply header_store_frame;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End Qza06.

Module Qza07.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz162 Qz4b Qz40a Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz159 Qz19f Qz1a3 Qz7f Qz3e Qzdb Qz4d Qz79f Qz19b.
Import Qz195 Qza02 Qz6a3 Qza4 Qz7 Qz400 Qz29e.
Import Qza04.
Theorem hash_to_payload_cells {F}(s t:state 64 F) ret hdr tmp oh st pad frontier:
mapped s ->has_word s(strlit "h")hdr ->has_word s(strlit "tmp")tmp ->has_word s(strlit "oh")oh ->
keccak_scratch_layout s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->
w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->evaluate(Seq byte_command byte_tail,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached(Seq byte_command byte_tail)s limit_store_tail pre /\evaluate(limit_store_tail,pre)=(Some(panSem.Return ret),last) /\
has_word pre(strlit "h")hdr /\forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H Tmp Out (St & Pad & As & Ap & Bst & Bp) Fit Bt Bo Of E.
destruct(after_byte_store _ _ _ _ _ _ E) as(b & Byte & More).
destruct(byte_write_range (loc "tmp") (panLang.Const(n2w 192)) s b tmp (w2n tmp) 1 Tmp ltac:(lia) Byte) as(LocB & GlB & ByteMem).
rewrite ommers_hash_site in More;destruct(returning_sequence ommers_hash after_ommers_hash b t ret eq_refl More) as(c & Hash & Tail).
pose proof(mapped_preserved _ _ _ _ Byte M) as Mb;pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh)) by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(discard_call_locals _ _ _ _ Hash) as LocC.
assert(Hc:has_word c(strlit "h")hdr) by(unfold has_word;rewrite LocC,LocB;exact H).
destruct(after_ommers_preserves_payload F c t hdr ret Mc Hc Fit Tail) as(pre & last & At & Run & Hp & Pl & Mem).
exists pre,last;split.
- eapply reached_trans;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite <-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Run|split;[exact Hp|]];intros a Low Below;rewrite Mem by lia.
rewrite(keccak_preserves_low_cell b c (loc "tmp")(panLang.Const(n2w 1))(loc "oh") st pad oh (n2w 1) a (proj1 Mb)
ltac:(rewrite GlB;exact St) ltac:(rewrite GlB;exact Pad) O eq_refl As Ap ltac:(lia) ltac:(lia) ltac:(lia) Of Hash).
apply ByteMem;left;lia.
Qed.
End Qza07.

Module Qza08.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad Qz2f5.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz159 Qz19f Qz1a3 Qz7f Qz3e Qzdb Qz4d Qz79f Qz19b.
Import Qz195 Qza02 Qz6a3 Qza4 Qz7 Qz400 Qz29e.
Import Qza03 Qza04 Qza05 Qz29f Qz162 Qz4b Qz40a.
Definition header_alloc_tail:=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]header_record_fields.
Definition header_raw_decl:=Dec(strlit "raw")One(header_load(strlit "pl")0)header_alloc_tail.
Definition header_tmp_alloc:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 8)](Seq byte_command byte_tail).
End Qza08.

Module Qza09.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz159 Qz19f Qz1a3 Qz7f Qz3e Qzdb Qz4d Qz79f Qz19b.
Import Qz195 Qza02 Qz6a3 Qza4 Qz7 Qz400 Qz29e.
Import Qza03 Qza04 Qza05 Qz29f Qz162 Qz4b Qz40a.
Import Qza06 Qza07 Qza08 Qz9ed Qz436 Qz99a Qz9e5 Qz2f5 Qz2ff.

Example header_keeps_block_key:keeps_key(strlit "bs")after_init_name payload_header_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem payload_copy_block_table {F}(s t:state 64 F) ret hp st pad:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->sponge_block_table s hp ->
keccak_scratch_layout s st pad sponge_frontier ->evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached payload_header_body s limit_store_tail pre /\evaluate(limit_store_tail,pre)=(Some(panSem.Return ret),last) /\
has_word pre(strlit "h")hp /\sponge_block_table pre hp.
Proof.
intros M Hp Upper Table (St & Pad & Bounds) Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs & tab & _ & _ & _ & _ & Bound & _);lia).
change(evaluate(Dec(strlit "pl")One(header_load(strlit "si")0)header_raw_decl,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ (reached_root _ _) Run) as(v & t1 & Read & _ & R1 & E1).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ R1 E1) as(raw & t2 & _ & _ & R2 & E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(reached_literal_allocation s entry t2 _ (strlit "h") header_record_fields 248 hp ret M Hp Upper eq_refl R2 E2)
as(b & lastb & Rb & Mb & Lb & Memb & Gb & First & Cap1 & Eb).
set(oh:=heap_next hp(n2w 248)) in *.
assert(Hb:has_word b(strlit "h")hp) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64) by(pose proof(w2n_lt oh);lia).
destruct(all_initial_header_fields F b lastb ret hp Mb Hb Lo Fit Eb) as(c & lastc & Rc & Mc & Lc & Gc & Memc & Ec).
assert(Hc:heap_ptr_at c oh) by(unfold heap_ptr_at;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]header_tmp_alloc,c)=(Some(panSem.Return ret),lastc)) in Ec.
destruct(reached_literal_allocation b c lastc _ (strlit "oh") header_tmp_alloc 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)
as(d & lastd & Rd & Md & Ld & Memd & Gd & Second & Cap2 & Ed).
set(tmp:=heap_next oh(n2w 32)) in *.
assert(Hd:heap_ptr_at d tmp) by(unfold heap_ptr_at;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(reached_literal_allocation b d lastd _ (strlit "tmp") (Seq byte_command byte_tail) 8 tmp ret Md Hd Cap2 eq_refl Rd Ed)
as(e & laste & Re & Me & Le & Meme & Ge & Third & Cap3 & Ee).
assert(He:has_word e(strlit "h")hp) by(unfold has_word;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:has_word e(strlit "oh")oh) by(unfold has_word;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:has_word e(strlit "tmp")tmp) by(unfold has_word;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:keccak_scratch_layout e st pad sponge_frontier) by(unfold keccak_scratch_layout;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(hash_to_payload_cells e laste ret hp tmp oh st pad sponge_frontier Me He Te Oe Ke Fit ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt tmp);lia) Ee)as(pre & last & At & Pay & H & Mem).
assert(Visit:reached payload_header_body s limit_store_tail pre)by(eapply reached_trans;[exact Rb|];eapply reached_trans;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
apply(sponge_block_table_frame s pre hp hp Table (N.le_refl _)).
- exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ pre (proj1 M) header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity.
Qed.
End Qza09.

Module Qza0a.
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
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.

Import Qza02 Qz384 Qz19f.
Definition copy_header_mark (p:prog 64):=match p with Seq(panLang.Store a _) _=>bool_decide(fixed_offset(strlit "h")a=Some 104)|_=>false end.
Example payload_floor_checks:
forallb(excluded_entry copy_header_mark writer_family)(functions guestAst)=true /\
check_marks [] payload_header_body=true /\writes_other_heap payload_header_body=true /\
excludes_site mem_init_mark after_memory_init payload_header_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma header_copy_heap_floor {F}(s pre:state 64 F)low:
code s=guest_table ->allocated_through low(globals s) ->reached payload_header_body s limit_store_tail pre ->
allocated_through low(globals pre).
Proof.
intros C Floor At;destruct payload_floor_checks as(T & Marks & Pure & No);destruct permanent_sponge_checks as(Closed & _).
refine(runtime_heap_floor payload_header_body s low C _ copy_header_mark T Marks Pure Floor _ pre At eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
Qed.
End Qza0a.

Module Qza0b.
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
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz384.
Definition header_entry_mark (p:prog 64):=match p with
|Dec x One _ (Dec y One _ (DecCall h One f _ _)) =>
bool_decide(x=strlit "pl" /\y=strlit "raw" /\h=strlit "h" /\f=strlit "alloc")
|_=>false end.
Example early_header_exclusion:forallb(excluded_entry header_entry_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_payload_header {F} a b(s u:state 64 F):code s=guest_table ->excludes_site header_entry_mark early_calls a=true ->
reached(Seq a b)s payload_header_body u ->exists t,evaluate(a,s)=(None,t) /\reached b t payload_header_body u.
Proof.
intros C Clean Path;destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[discriminate Eq|].
inversion Edge;subst;[pose proof(excluded_reach _ _ early_header_exclusion _ _ _ _ C Clean Rest)as Bad;discriminate Bad|eauto].
Qed.
Theorem payload_header_scratch_layout {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
reached Qz1d.entry_call s payload_header_body u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;destruct(reach_first _ _ _ _ Path) as [(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x payload_header_body u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_payload_header first_initializer _ entry u C eq_refl Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_payload_header sha_start _ a u Ca eq_refl T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_payload_header sponge_start _ b u Cb eq_refl T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
End Qza0b.

Module Qza0c.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz1a3 Qz7f Qz3e Qzdb Qz79f Qz19b.
Import Qza02 Qz6a3 Qza4 Qz7 Qz400 Qz29e.
Import Qza04 Qza05 Qz29f Qz162 Qz4b Qz40a.
Import Qza06 Qza07 Qza08 Qz9ed Qz436 Qz99a Qz9e5 Qz2f5 Qz2ff.


Import Qz4d4 Qz4d Qz19f Qz195 Qza03 Qz159.
Fixpoint length_binding(p:prog 64):prog 64:=match p with
|Seq _ q|Dec _ _ _ q=>length_binding q
|DecCall _ _ f _ q=>if bool_decide(f=strlit "block_rlp_length")then p else length_binding q
|_=>panLang.Skip end.
Definition header_length_binding:=Eval cbn[length_binding limit_store_tail]in length_binding limit_store_tail.
Definition header_length_prefix p:=forall F(s t:state 64 F) ret hdr,
mapped s ->has_word s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->allocated_through(w2n hdr)(globals s) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached p s header_length_binding u /\evaluate(header_length_binding,u)=(Some(panSem.Return ret),last) /\
has_word u(strlit "h")hdr /\allocated_through(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma header_length_done:header_length_prefix header_length_binding.
Proof. intros F s t ret hdr M H Fit Floor E;exists s,t;split;[apply reached_root|auto 8]. Qed.
Lemma header_length_store a v q off:fixed_offset(strlit "h")a=Some off ->off<248 ->header_length_prefix q ->header_length_prefix(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t ret hdr M H Fit Floor E.
destruct(returning_sequence (panLang.Store a v) q s t ret eq_refl E)as(z & W & Run).
destruct(store_keeps_bindings _ _ _ _ W)as(L & G).
destruct(More F z t ret hdr (mapped_preserved _ _ _ _ W M) ltac:(unfold has_word;rewrite L;exact H) Fit ltac:(rewrite G;exact Floor) Run)as(u & last & At & End & Hu & Credit & Keep).
exists u,last;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(header_store_frame a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma header_length_decl k sh e q:k<>strlit "h" ->header_length_prefix q ->header_length_prefix(Dec k sh e q).
Proof.
intros Ne More F s t ret hdr M H Fit Floor E.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(v & last & _ & _ & At & Run).
destruct(More F (set_var k v s) last ret hdr M (bind_other s k v _ hdr Ne H) Fit Floor Run)as(z & fin & Site & End & Hz & Credit & Keep).
exists z,fin;split;[eapply reached_trans;[exact At|exact Site]|auto 8].
Qed.
Lemma header_length_alloc k n q:k<>strlit "h" ->n<dimword 64 ->header_length_prefix q ->
header_length_prefix(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t ret hdr M H Fit (hp & Hp & Low & Hi) E.
destruct(reached_literal_allocation s s t _ k q n hp ret M Hp Hi Small (reached_root _ _) E)
as(b & last & At & Mb & L & Mem & G & Space & Lim & Run).
assert(Hb:has_word b(strlit "h")hdr)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:allocated_through(w2n hdr)(globals b))by(exists(heap_next hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b last ret hdr Mb Hb Fit Credit Run)as(z & fin & Site & End & Hz & Cz & Keep).
exists z,fin;split;[eapply reached_trans;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.

Lemma header_length_zero_alloc name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->header_length_prefix q ->
header_length_prefix(DecCall(strlit name) One(strlit "alloc")[panLang.Const(n2w n)](Seq(dynamic_clear(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t ret hdr M H Fit (hp & Hp & Low & Hi) E.
destruct(reached_literal_allocation s s t _ (strlit name) _ n hp ret M Hp Hi ltac:(lia) (reached_root _ _) E)
as(b & last & At & Mb & L & Mem & G & Space & Lim & Run).
assert(Hb:has_word b(strlit "h")hdr)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:has_word b(strlit name)hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(returning_sequence (dynamic_clear(loc name)(panLang.Const(n2w n))) q b last ret eq_refl Run)as(z & Clear & Tail).
destruct(dynamic_clear_range b z (loc name)(panLang.Const(n2w n)) hp n (proj1 Mb) K eq_refl Small ltac:(pose proof(w2n_lt(heap_next hp(n2w n)));lia) Clear)as(Lz & Gz & Same).
assert(Credit:allocated_through(w2n hdr)(globals z))by(exists(heap_next hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z last ret hdr (mapped_preserved _ _ _ _ Clear Mb) ltac:(unfold has_word;rewrite Lz;exact Hb) Fit Credit Tail)as(u & fin & Site & End & Hz & Cz & Keep).
exists u,fin;split;[eapply reached_trans;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell (or_introl Enough)),Mem;reflexivity.
Qed.
Theorem metadata_to_length:header_length_prefix limit_store_tail.
Proof.
unfold limit_store_tail,Qz384.copy_tail;cbn[marked_tail prefix_target payload_header_body function_body guestFn_payload_header body].
repeat first[exact header_length_done|eapply header_length_store;[reflexivity|vm_compute;reflexivity|]|apply header_length_decl;[discriminate|]|
apply header_length_zero_alloc;[discriminate|vm_compute;reflexivity|]|apply header_length_alloc;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qza0c.

Module Qza0d.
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
Import Qz1c7 Qz194 Qz609.
Import Qz3b0 Qz3da Qz29f Qz60a.
Lemma header_byte_write {F}(s z:state 64 F) src size vs pc ls sh val p:
mapped s ->has_word s(strlit "p")p ->w2n p+128<dimword 64 ->
(forall v,eval s size=Some v ->exists w,v=ValWord w) ->
OPT_MMAP(eval s)[loc "p";src;size]=Some vs ->
lookup_code(code s)(strlit "rlp_encode_bytes")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
exists k,1<=k /\w2n p+k<=string_frontier p /\val=ValWord(n2w k) /\globals z=globals s /\
forall a,w2n a+8<=w2n p ->memory z a=memory s a.
Proof.
intros M P Room Word Args Look Run;cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s src) as[source|] in Args;[|discriminate Args];destruct(eval s size) as[v|] eqn:V in Args;[injection Args as <-|discriminate Args].
destruct(Word v V) as(n & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D:has_word entry(strlit "dst")p) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word entry(strlit "n")n) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(completed_bytes_output entry z _ n val M D N Room Run) as(k & Lo & Hi & Val & G & W).
exists k;split;[exact Lo|split;[exact Hi|split;[exact Val|split;[exact G|intros a Low;apply W;left;exact Low]]]].
Qed.
Definition header_byte_field src size:=width_call(strlit "rlp_encode_bytes")[loc "p";src;size].
Lemma header_bytes_cursor {F} src size cap:
(forall(s:state 64 F)v,eval s size=Some v ->exists w,v=ValWord w) ->
heapEnd+31<=cap ->cap+128<dimword 64 ->
@anchored_cursor F (Seq(header_byte_field src size)cursor_advance) cap (cap+9).
Proof.
intros Word Limit Fit s t base top p M P Pos Hp Floor E.
destruct(seq_done _ _ _ _ E) as(u & B & A).
destruct(width_call_result _ _ _ _ B) as(vs & pc & ls & sh & val & z & Args & L & Run & ->).
destruct(header_byte_write s z src size vs pc ls sh val p M P ltac:(lia) (Word s) Args L Run) as(k & Lo & End & -> & G & W).
destruct(advance_by_width s z t p k P A) as(Q & Gt & Mt);unfold string_frontier in End.
exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[congruence|intros a Low;rewrite Mt;apply W;lia]]].
Qed.
Lemma header_scalar_cursor {F} e cap:cap+56<dimword 64 ->
@anchored_cursor F (Seq(width_call(strlit "rlp_put_u256")[loc "p";e])cursor_advance)cap(cap+33).
Proof.
intros Fit s t base top p M P Pos Hp Range E.
apply(anchored_scalar e cap Fit s t base top p M P Pos Hp Range).
destruct(seq_done _ _ _ _ E) as(u & Call & Step);rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
assert(Equal:evaluate(put_scalar e,s)=evaluate(width_call(strlit "rlp_put_u256")[loc "p";e],s)).
{ unfold put_scalar,width_call;rewrite (evaluate_eqn(panLang.Call _ (strlit "tx_put_u256") _)),(evaluate_eqn(panLang.Call _ (strlit "rlp_put_u256") _));cbn [evaluate_body].
rewrite(proj1 M);destruct(OPT_MMAP _ _) as[vs|];[|reflexivity];cbn [option.OPTION_BIND];unfold lookup_code.
assert(A:FLOOKUP guest_table(strlit "rlp_put_u256")=FLOOKUP guest_table(strlit "tx_put_u256")) by(vm_compute;reflexivity).
rewrite A;reflexivity. }
rewrite Equal,Call;exact Step.
Qed.
End Qza0d.

Module Qza0e.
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
Import Qz1c7 Qz194 Qz609.
Definition header_final_fields:=match declaration_named(strlit "payload_len")(function_body guestFn_encode_header) with
| Some p=>p|None=>Skip end.
Lemma header_payload_prefix_frame {F} (s t:state 64 F) (base:word 64) ret:
code s=guest_table ->has_word s(strlit "buf")base ->w2n base+20<dimword 64 ->
evaluate(header_final_fields,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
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
unfold s1 in V;cbn [eval loc OPT_MMAP set_var set_locals locals] in V;rewrite !FLOOKUP_UPDATE in V;rewrite B in V;injection V as <-;rewrite(proj1 WORD_ADD_0) in Tail.
set(dst:=(base+n2w 9-n2w width)%w).
assert(B10:w2n(base+n2w 9)%w=w2n base+9) by (apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by (rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n base+9-width) by (unfold dst;rewrite word_sub_w2n;[rewrite B10,W;reflexivity|apply WORD_LS;rewrite B10,W;lia]).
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
rewrite evaluate_eqn in After;cbn [evaluate_body] in After.
destruct(eval (set_locals(locals at_start)done_) _) as [res|] in After;[|discriminate After];destruct(_ <=? _) in After;[injection After as _ <-|discriminate After].
split;[exact(eq_trans Gh (f_equal snd Data))|intros addr Low].
change(memory done_ addr=memory s addr);assert(Safe:w2n addr+8<=w2n dst) by lia.
exact(eq_trans(Mem addr (or_introl Safe))(f_equal(fun mg=>fst mg addr)Data)).
Qed.
End Qza0e.

Module Qza0f.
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
Import Qz1c7 Qz194 Qz609.
Import Qz3b0 Qz3da Qz29f Qz60a.
Import Qza0d Qza0e.
Definition header_tail_frame {F} cmd cap:=forall (s t:state 64 F) (base top p:word 64) ret,
mapped s ->has_word s(strlit "buf")base ->has_word s(strlit "p")p ->
w2n base<=w2n p<=cap ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n heap_limit ->evaluate(cmd,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Lemma header_prepend_frame {F} head tail a b:@cannot_return F head ->(forall (s t:state 64 F),evaluate(head,s)=(None,t) ->FLOOKUP(locals t)(strlit "buf")=FLOOKUP(locals s)(strlit "buf")) ->
@anchored_cursor F head a b ->@header_tail_frame F tail b ->@header_tail_frame F (Seq head tail) a.
Proof.
intros No Fr Head Tail s t base top p ret M Body P Pos Hp Range E;destruct(seq_return_after _ _ _ _ _ No E) as (u & H & End).
destruct(Head s u base top p M P Pos Hp Range H) as (q & Q & B & G & Mem).
assert(Bu:has_word u(strlit "buf")base) by (unfold has_word;rewrite(Fr _ _ H);exact Body).
destruct(Tail u t base top q ret (mapped_preserved _ _ _ _ H M) Bu Q ltac:(lia) ltac:(rewrite G;exact Hp) Range End) as (Gt & K).
split;[congruence|intros addr H';exact(eq_trans(K addr H')(Mem addr H'))].
Qed.
Lemma header_prepend_field {F} head tail a b:@cannot_return F head ->framed(strlit "buf")head=true ->
@anchored_cursor F head a b ->@header_tail_frame F tail b ->@header_tail_frame F (Seq head tail) a.
Proof. intros No Fr;apply header_prepend_frame;[exact No|intros s t E;exact(framed_sound _ _ Fr _ _ _ E Logic.I)]. Qed.
Lemma header_prepend_ordinary {F} head tail a b:falls_through head=true ->framed(strlit "buf")head=true ->
@anchored_cursor F head a b ->@header_tail_frame F tail b ->@header_tail_frame F (Seq head tail) a.
Proof. intros Fh;apply header_prepend_field;intros s t v E;exact(falls_through_sound _ Fh _ _ _ E). Qed.
Lemma header_prepend_pair {F} call tail a b:falls_through call=true ->framed(strlit "buf")call=true ->
@anchored_cursor F (Seq call cursor_advance) a b ->@header_tail_frame F tail b ->@header_tail_frame F (Seq call(Seq cursor_advance tail)) a.
Proof.
intros Fall Fr H T s t base top p ret M B P Pos Hp Range E;rewrite sequence_assoc_eval in E.
eapply(header_prepend_ordinary (Seq call cursor_advance) tail a b);[cbn [falls_through];rewrite Fall;reflexivity|cbn [framed];rewrite Fr;reflexivity|exact H|exact T|exact M|exact B|exact P|exact Pos|exact Hp|exact Range|exact E].
Qed.
Definition after_first_header_field:=match function_body guestFn_encode_header with
|DecCall _ _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ tail)))=>tail|_=>Skip end.
Local Ltac header_size:=intros st v Read;first[exact(scalar_load_word _ _ _ Read)|injection Read as <-;eexists;reflexivity].
Local Ltac header_pair:=first[apply header_bytes_cursor;[header_size|vm_compute;discriminate || reflexivity|vm_compute;reflexivity]|
apply anchored_word;vm_compute;reflexivity|apply header_scalar_cursor;vm_compute;reflexivity].
Theorem header_field_tail {F}:@header_tail_frame F after_first_header_field (heapEnd+40).
Proof.
unfold after_first_header_field;cbv beta iota zeta delta [function_body guestFn_encode_header body].
repeat lazymatch goal with |-header_tail_frame (Seq (Call _ ?f ?args)(Seq _ _)) _=>
eapply(header_prepend_pair (Call _ f args));[reflexivity|reflexivity|header_pair|] end.
eapply header_prepend_ordinary;[reflexivity|reflexivity| |].
- eapply anchored_optional;[shelve|eapply anchored_pair_then;[header_pair|header_pair]].
- intros s t base top p ret M Buf P Pos Hp Range E;apply(header_payload_prefix_frame s t base ret (proj1 M) Buf);[change(w2n heap_limit) with 2952790016 in Range;change(dimword 64) with 18446744073709551616;lia|exact E].
Unshelve. vm_compute;discriminate || reflexivity.
Qed.
End Qza0f.

Module Qza10.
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
Import Qz1c7 Qz194 Qz609.
Import Qz3b0 Qz3da Qz29f Qz60a.
Import Qza0d Qza0f Qz393 Qz162 Qza6 Qz2f9.
Theorem header_encoding_frame {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_encode_header,s)=(Some(panSem.Return ret),t) ->
globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 1024))) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ptr Ok E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & last & Args & L & Alloc & Run & ->).
cbn [OPT_MMAP eval] in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 1024) v (proj1 M) eq_refl Alloc) as(base & At & Room & Limit & -> & Mem & Glob) end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;unfold heap_ptr_at in Ptr;rewrite Ptr in At;injection At as <-.
set(top:=heap_next hp(n2w 1024)) in *;specialize(Room Ok);change(w2n hp+1024<=w2n top) in Room.
lazymatch type of Run with evaluate(_,?en)=_=>set(buf:=en) in * end.
assert(Buf:has_word buf(strlit "buf")hp) by(unfold buf,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run) as(p & u & V & Bind & ->).
change(eval buf(increment(strlit "buf")(n2w 9))=Some p) in V.
rewrite(increment_eval buf (strlit "buf")hp (n2w 9) Buf) in V;injection V as <-.
set(p:=(hp+n2w 9)%w) in *;set(first:=set_var(strlit "p")(ValWord p)buf) in *.
assert(P:has_word first(strlit "p")p) by(unfold first,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mf:mapped first) by(exact(mapped_preserved _ _ _ _ Alloc M)).
assert(Pos:w2n p=w2n hp+9) by(unfold p;apply frame_slot_offset;pose proof(w2n_lt top);lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(args & fn & params & sh & val & mid & done_ & A & Look & Byte & Body & ->).
destruct(header_byte_write first mid _ (panLang.Const(n2w 32)) args fn params sh val p Mf P ltac:(change(w2n heap_limit) with 2952790016 in Ok;change(dimword 64) with 18446744073709551616;lia)
ltac:(intros x [= <-];eexists;reflexivity) A Look Byte) as(k & Lo & End & -> & G & Older).
lazymatch type of Body with evaluate(_,?en)=_=>set(width:=en) in * end.
destruct(returning_sequence cursor_advance after_first_header_field width done_ ret eq_refl Body) as(next & Advance & R).
destruct(advance_by_width first mid next p k P Advance) as(Q & Gn & Mn).
assert(Bn:has_word next(strlit "buf")hp).
{ unfold has_word;rewrite(framed_sound (strlit "buf") cursor_advance eq_refl _ _ _ Advance Logic.I).
unfold width,first;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(H:globals next=globals s |+ (strlit "heap_ptr",ValWord top)) by(exact(eq_trans Gn(eq_trans G Glob))).
assert(Mnxt:mapped next) by(exact(mapped_preserved _ width _ _ Advance (mapped_preserved _ _ _ _ Byte Mf))).
assert(Space:w2n heap_limit+512<heapEnd /\heapEnd+512<dimword 64) by(split;vm_compute;reflexivity).
assert(Cap:w2n p+k<=heapEnd+40) by(unfold string_frontier in End;lia).
assert(Qn:w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
destruct(header_field_tail next done_ hp top _ ret Mnxt Bn Q ltac:(lia) ltac:(rewrite H,FLOOKUP_UPDATE;reflexivity) ltac:(lia) R) as(Gt & W).
split;[exact(eq_trans Gt H)|intros addr Low;change(memory done_ addr=memory s addr);rewrite W,Mn by exact Low;rewrite Older by lia;change(memory z addr=memory s addr);rewrite Mem;reflexivity].
Qed.
End Qza10.

Module Qza11.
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
Import Qz1c7 Qz194 Qz609.
Import Qz3b0 Qz3da Qz29f Qz60a.
Import Qza0d Qza0f Qz393 Qz162 Qza6 Qz2f9.
Import alignment.
Import Qz1a2 Qza10 Qz6a3 Qz400 Qz3fc Qz748 Qz39b Qz1ad Qz50e Qz50f Qz7.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].

Import Qz464 Qz123 Qz51.
Definition length_reads:=match function_body guestFn_block_rlp_length with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ r))=>r|_=>Skip end.
Example length_reads_checked:arithmetic_read_only(arithmetic_reader 8)length_reads=true.
Proof. vm_compute;reflexivity. Qed.
Theorem block_rlp_length_frame {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_block_rlp_length,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark H Read) as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & enc & ps & sh & v & mid & end_ & _ & Find & Encode & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_header")=Some([(strlit "h",One)],(function_body guestFn_encode_header,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body marked _ _ _ _ _ _ _ _ (proj1 M) Fn Find) as ->.
destruct(header_encoding_frame (set_locals ps(dec_clock marked)) mid hp v M H Cap Encode) as(G & W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en) in * end.
change(evaluate(Seq(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])length_reads,entry)=(Some(panSem.Return ret),end_))in Tail.
destruct(returning_sequence (Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) length_reads entry end_ ret eq_refl Tail)as(r & Release & End).
assert(C:code entry=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(Mark:has_word entry(strlit "mark")hp)by(unfold entry,marked,has_word;cbn[locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(release_mark_effect entry r hp C Mark Release)as(_ & Mem & Gr).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) length_reads length_reads_checked r end_ _ (eq_trans(evaluate_code_invariant _ _ _ _ Release)C) End)as Data.
pose proof(f_equal fst Data)as E;change(memory end_=memory r)in E;pose proof(f_equal snd Data)as Gl;change(globals end_=globals r)in Gl.
split;[change(FLOOKUP(globals end_)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,Gr,FLOOKUP_UPDATE;reflexivity|].
intros a Low;change(memory end_ a=memory s a);rewrite E,Mem;exact(W a Low).
Qed.
End Qza11.

Module Qza12.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz7e Qz191 Qz3c Qz63 Qz50 Qz1.
Open Scope N_scope.
Local Opaque evaluate.
Lemma binding_returns_to_frame {F} root (start s t:state 64 F) key sh f args q ret:
reached root start (DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q (set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros At Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & mid & last & A & L & Get & End & Exit).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & Visit & Get1 & Post & End1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;reflexivity]]]]]].
Qed.
Lemma direct_return_frame {F}(s t:state 64 F) e ret:evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->state_frame t=state_frame s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[|discriminate];destruct(_ <=? 32);[intros[= _ <-];reflexivity|discriminate].
Qed.
Open Scope N_scope.
Lemma unary_forward_return {F} root (start s t:state 64 F) key sh f arg p val psh ret:
reached root start (DecCall key sh f [Var Local arg](panLang.Return(Var Local key)))s ->
FLOOKUP(code s)f=Some([(strlit "addr",One)],(p,psh)) ->has_word s arg val ->
evaluate(DecCall key sh f [Var Local arg](panLang.Return(Var Local key)),s)=(Some(panSem.Return ret),t) ->
exists en fin v,reached root start p en /\has_word en(strlit "addr")val /\state_frame en=state_frame s /\
evaluate(p,en)=(Some(panSem.Return v),fin) /\state_frame t=state_frame fin.
Proof.
intros At Decl K Run;destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & v & mid & last & A & L & Visit & Body & _ & End & Exit).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in K;rewrite K in A;injection A as <-.
unfold lookup_code in L;rewrite Decl in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,mid,v end;split;[exact Visit|split;[reflexivity|split;[reflexivity|split;[exact Body|]]]].
rewrite Exit,(direct_return_frame _ _ _ _ End);reflexivity.
Qed.
End Qza12.

Module Qza13.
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
Import Qz1c7 Qz194 Qz609.
Import Qz3b0 Qz3da Qz29f Qz60a.
Import Qza0d Qza0f Qz393 Qz162 Qza6 Qz2f9.
Import alignment.
Import Qz1a2 Qza10 Qz6a3 Qz400 Qz3fc Qz748 Qz39b Qz1ad Qz50e Qz50f Qz7.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].
Theorem returning_header_hash {F}(s t:state 64 F) hp st pad frontier out ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_header_hash,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\forall frame,owned_below frame hp ->hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M H Cap (St & Pad & As & Ap & Gap & Room) Out Fit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & mark & z & last & _ & L & Read & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark H Read) as(-> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(marked:=en) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(args & enc & ps & sh & v & mid & end_ & _ & Find & Encode & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_header")=Some([(strlit "h",One)],(function_body guestFn_encode_header,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body marked _ _ _ _ _ _ _ _ (proj1 M) Fn Find) as ->.
destruct(header_encoding_frame (set_locals ps(dec_clock marked)) mid hp v M H Cap Encode) as(G & W).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(returning_sequence digest_header_call _ entry end_ ret eq_refl Tail) as(u & Hash & Done).
destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ u end_ ret eq_refl Done) as(r & Release & Exit).
assert(C:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Encode)(proj1 M))).
assert(S:FLOOKUP(globals entry)(strlit "keccak_st")=Some(ValWord st)) by(change(globals entry) with(globals mid);rewrite G,FLOOKUP_UPDATE;exact St).
assert(P:FLOOKUP(globals entry)(strlit "keccak_pad")=Some(ValWord pad)) by(change(globals entry) with(globals mid);rewrite G,FLOOKUP_UPDATE;exact Pad).
assert(O:has_word entry(strlit "out")out) by(unfold has_word,entry,marked;cbn [locals set_locals set_var];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:has_word u(strlit "mark")hp) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));unfold entry,marked;cbn [locals set_locals set_var];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(release_mark_effect u r hp (eq_trans(evaluate_code_invariant _ _ _ _ Hash)C) Mark Release) as(_ & Mem & Gr).
apply returned_empty_locals in Exit;subst end_.
split;[change(FLOOKUP(globals r)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gr,FLOOKUP_UPDATE;reflexivity|].
intros frame Below Perm Own;destruct(hash_call_length_operand entry u _ _ _ C Hash) as(n & Len).
change(holds frame(memory r));rewrite Mem.
eapply(word_keccak_call_frame entry u (encoded_part 0)(encoded_part 1)(loc "out") st pad out n C S P O Len As Ap);[pose proof(w2n_lt pad);lia|pose proof(w2n_lt frontier);lia|exact Fit|exact Hash|exact Perm|].
apply(frame_below frame hp (memory s) (memory entry));[exact W|exact Below|exact Own].
Qed.
End Qza13.

Module Qza14.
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
Import alignment.
Import Qz5 Qz3 Qz1 Qz17 Qz69f Qz6a4 Qz6a7 Qz29 Qz465 Qz6ab Qz3e Qz49.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6ac Qz5d1 Qz72 Qz356 Qz2a5 Qz131 Qz2a0 Qz70 Qz46 Qz63.
Import Qz6ad.
Import Qz384 Qz7e Qz79c Qz191 Qz17 Qz1a3 Qz7f Qz3e Qzdb Qz79f Qz19b.
Import Qza02 Qz6a3 Qza4 Qz7 Qz400 Qz29e.
Import Qza04 Qza05 Qz29f Qz162 Qz4b Qz40a.
Import Qza06 Qza07 Qza08 Qz9ed Qz436 Qz99a Qz9e5 Qz2f5 Qz2ff.


Import Qz4d4 Qz4d Qz19f Qz195 Qza03 Qz159.

Import asm.
Import Qza0c Qza11 Qza0a Qza12 Qz196 Qz1a2 Qz4d0 Qz9b6 Qza13.
Local Opaque guestAst guest_table evaluate.
Definition indexed_transactions:=match header_length_binding with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard (Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:header_length_binding=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F) size ret:
has_word s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->
w2n size<=8388608 /\reached(Seq reject_size indexed_transactions)s indexed_transactions s /\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _) s)in E;cbn[evaluate_body]in E;rewrite G in E.
change (match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s) with
|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite (evaluate_eqn(Raise _ _)s) in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_ && _)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _) s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem block_table_at_indexed_transactions {F}(s t:state 64 F) hp ret:
mapped s ->has_word s(strlit "h")hp ->w2n hp<=w2n heap_limit ->sponge_block_table s hp ->allocated_through(w2n hp)(globals s) ->
evaluate(limit_store_tail,s)=(Some(panSem.Return ret),t) ->
exists u fin size,reached limit_store_tail s indexed_transactions u /\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\
has_word u(strlit "bl")size /\w2n size<=8388608 /\allocated_through(w2n hp)(globals u) /\sponge_block_table u hp.
Proof.
intros M H Hi R Credit E.
destruct(metadata_to_length F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia) Credit E)
as(en & end_ & Site & Body & Hh & (base & Hp & Floor & Fit) & Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")after_init_name limit_store_tail=true)by(vm_compute;reflexivity).
assert(Re:sponge_block_table en hp).
{ apply(sponge_block_table_frame s en hp hp R (N.le_refl _));[exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ en (proj1 M) Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Body)as(vs & p & ls & rt & v & mid & last & Args & L & In & Call & Post & Tail & Exit).
assert(Fn:FLOOKUP guest_table(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(function_body guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(shaped_one v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(block_rlp_length_frame st mid base _ Me Hp Fit Call)as(Ptr & Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(K:has_word u(strlit "bl")size)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap & Step & Run).
exists u,last,size;split;[exact(reached_trans _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
apply(sponge_block_table_frame en u hp hp Re (N.le_refl _)).
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ u (proj1 M) Key Post)),(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ en (proj1 M) Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End Qza14.

Module Qza15.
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
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qz436 Qza02.
Import Qz8c6 Qz8c Qz2a0 Qz29e.
Definition header_trie_args: list(exp 64):=[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")].
Definition after_header_trie:=match indexed_transactions with Seq _ q=>q|_=>panLang.Skip end.
Example index_transactions_call:indexed_transactions=Seq(Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args)after_header_trie.
Proof. reflexivity. Qed.
End Qza15.

Module Qza16.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz5 Qz3 Qz1b Qz17 Qz3b1 Qz5fe Qza4 Qz46.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The second integer, address and amount start after the first integer. *)
Definition withdrawal_fields (validator address amount:exp 64) :=
Seq (emit_word validator) (Seq (Seq (put_fixed_bytes address 20) cursor_advance) (emit_word amount)).

Theorem withdrawal_fields_range {F} (s t:state 64 F) p validator address amount:
mapped s -> has_word s(strlit "p")p -> w2n p+160<dimword 64 ->
evaluate(withdrawal_fields validator address amount,s)=(None,t) ->
exists n,23<=n<=39 /\ has_word t(strlit "p")(p+n2w n)%w /\
globals t=globals s /\ unchanged_around_bytes s t (w2n p) n.
Proof.
intros M P Room E.
destruct(seq_done _ _ _ _ E) as (u & First & Rest).
destruct(seq_done _ _ _ _ Rest) as (v & Address & Amount).
destruct(seq_done _ _ _ _ Address) as (z & Call & Advance).
destruct(word_emission_range _ _ _ _ (proj1 M) P ltac:(lia) First)
as (a & A & Pu & Gu & Mu).
assert(U:w2n(p+n2w a)%w=w2n p+a) by (apply frame_slot_offset;lia).
pose proof(mapped_preserved _ _ _ _ First M) as M1.
destruct(fixed_bytes_advance _ _ _ _ _ 20 M1 Pu ltac:(lia) ltac:(rewrite U;lia) Call Advance)
as (Pv & _ & Gv & Mv & _).
change(has_word v(strlit "p")((p+n2w a)+n2w 21)%w) in Pv.
change(unchanged_around_bytes u v (w2n(p+n2w a)%w) 21) in Mv.
assert(V:w2n((p+n2w a)+n2w 21)%w=w2n p+a+21) by (rewrite frame_slot_offset by (rewrite U;lia);lia).
pose proof(mapped_preserved _ _ _ _ Address M1) as M2.
destruct(word_emission_range _ _ _ _ (proj1 M2) Pv ltac:(rewrite V;lia) Amount)
as (b & B & Pt & Gt & Mt).
exists(a+21+b);split;[lia|split].
- rewrite <- !word_add_n2w, !WORD_ADD_ASSOC;exact Pt.
- split;[congruence|intros x H;rewrite Mt by (rewrite V;lia);rewrite Mv by (rewrite U;lia);apply Mu;lia].
Qed.
End Qza16.

Module Qza17.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import finite_map.
Import Qz3e.
Import Ast.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qz5fe Qza16.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition withdrawal_after_index :=
match function_body guestFn_encode_withdrawal_rlp with
| DecCall _ _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ rest))) => rest
| _ => Skip end.
Definition withdrawal_finish :=
match withdrawal_after_index with
| Seq _ (Seq _ (Seq _ (Seq _ (Seq _ (Seq _ tail))))) => tail
| _ => Skip end.

Lemma normal_seq_join {F} (s u t:state 64 F) a b:
evaluate(a,s)=(None,u) -> evaluate(b,u)=(None,t) -> evaluate(Seq a b,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem withdrawal_reaches_finish {F} (s t:state 64 F) p ret:
mapped s -> has_word s(strlit "p")p -> w2n p+160<dimword 64 ->
evaluate(withdrawal_after_index,s)=(Some(panSem.Return ret),t) ->
exists u n, evaluate(withdrawal_finish,u)=(Some(panSem.Return ret),t) /\
mapped u /\ FLOOKUP(locals u)(strlit "buf")=FLOOKUP(locals s)(strlit "buf") /\
23<=n<=39 /\ has_word u(strlit "p")(p+n2w n)%w /\
globals u=globals s /\ unchanged_around_bytes s u (w2n p) n.
Proof.
intros M P Room Run.
cbv [withdrawal_after_index function_body guestFn_encode_withdrawal_rlp body] in Run.
do 6 (lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_ => let a:=fresh "head" in let h:=fresh "Step" in destruct(returning_sequence p q st t ret eq_refl Run) as (a & h & Rest);clear Run;rename Rest into Run end).
lazymatch type of Step with evaluate(Call _ _ [_;?validator],_)=_ =>
lazymatch type of Step1 with evaluate(Call _ _ [_;?addr;_],_)=_ =>
lazymatch type of Step3 with evaluate(Call _ _ [_;?amount],_)=_ =>
assert(Fields:evaluate(withdrawal_fields validator addr amount,s)=(None,head4)) by
(unfold withdrawal_fields,emit_word;repeat first [eassumption|eapply normal_seq_join]);
destruct(withdrawal_fields_range _ _ _ _ _ _ M P Room Fields) as (n & B);
exists head4,n;split;[exact Run|split;[exact(mapped_preserved _ _ _ _ Fields M)|split;[exact(framed_sound (strlit "buf") (withdrawal_fields validator addr amount) eq_refl _ _ _ Fields Logic.I)|exact B]]]
end end end.
Qed.
End Qza17.

Module Qza18.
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
Import Qz5 Qz17 Qz63 Qz4b Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz3c.
Lemma normal_allocate_binding {F}(s t:state 64 F) key e tail (size hp:word 64):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s e=Some(ValWord size) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(None,t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp size) /\w2n hp+w2n size<=w2n(heap_next hp size) /\w2n(heap_next hp size)<=w2n heap_limit /\
evaluate(tail,b)=(None,fin) /\memory t=memory fin /\globals t=globals fin /\globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp size)) /\t=leave_local s fin key.
Proof.
intros M H Fit V E;destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z size val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body (conj eq_refl (conj eq_refl (conj Gl eq_refl)))))).
Qed.
End Qza18.

Module Qza19.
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
Import Parameters SourceSemantics.
Import Qz633 Qz7 Qz613 Qz17e Qz93 Qz8c Qz194 Qz2a6 Qz3fa.
Definition request_bytes:exp 64:=Panop Mul[loc "cnt";loc "sz"].
Definition request_blob_copy:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";request_bytes].

Theorem request_blob_copy_range {F}(s t:state 64 F) blob len:
mapped s ->has_word s(strlit "blob")blob ->eval s request_bytes=Some(ValWord len) ->w2n blob<=scratchStart ->
evaluate(request_blob_copy,s)=(None,t) ->
w2n len<=heapEnd+31 /\locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1) by(apply frame_slot_offset;change scratchStart with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w)) by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ copy_globals_env request_blob_copy eq_refl s t _ (proj1 M) Run)).
assert(L:locals t=locals s)by(exact(discard_call_locals _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];loc "p";request_bytes]=Some vs) in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(loc "p"))as[v|] in Args;[injection Args as <-|discriminate].
rewrite(proj1 M)in Look;destruct(lookup_copy_parameters _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(memcpy_unsigned_limit en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite <-Pos;apply(Qz3fa.copy_call_range s t (Op asm.Add[loc "blob";Const(n2w 1)]) (loc "p") request_bytes (blob+n2w 1)%w (w2n len) (proj1 M) A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31) with 33806089735 in Bound;change(dimword 64) with 18446744073709551616;lia.
Qed.
End Qza19.

Module Qza1a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1 Qz3c Qz1b.
Open Scope N_scope.
Local Opaque evaluate.

Definition combine_ceiling (f:N->N->N)(x y:option N):option N:=
match x,y with Some a,Some b=>Some(f a b)|_,_=>None end.

(* A path may increment a local on only one arm of a conditional. *)
Fixpoint counter_ceiling (key:mlstring)(p:prog 64):option N:=
match p with
| Seq a b=>combine_ceiling N.add (counter_ceiling key a)(counter_ceiling key b)
| If _ a b=>combine_ceiling N.max (counter_ceiling key a)(counter_ceiling key b)
| Dec name _ _ q|DecCall name _ _ _ q=>if decide(name=key) then None else counter_ceiling key q
| _=>counter_effect key p
end.
End Qza1a.

Module Qza1b.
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
Import Qza1a Qz465 Qz3e.
Definition request_array_body:=match function_body guestFn_encode_execution_requests with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition request_array_loop:=match request_array_body with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>Skip end.
Definition request_array_row:=match request_array_loop with While _ p=>p|_=>Skip end.
Example request_counter_checks:counter_ceiling(strlit "n")request_array_row=Some 1 /\counter_effect(strlit "i")request_array_row=Some 1.
Proof. vm_compute;auto. Qed.
End Qza1b.

Module Qza1c.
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
Import Qza1b Qza19 Qz4d Qz4c Qz1b.
Definition request_blob_branch:=match request_array_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ (Seq _ (Seq (If _ yes _) _)))))))=>yes|_=>Skip end.
Definition request_blob_body:=match request_blob_branch with DecCall _ _ _ _ b=>b|_=>Skip end.
Definition request_blob_publish:=match request_blob_body with Seq _ (Seq _ b)=>b|_=>Skip end.
Definition request_blob_space:exp 64:=Op asm.Add[request_bytes;Const(n2w 8)].
Example request_blob_shape:request_blob_branch=DecCall(strlit "blob")One(strlit "alloc")[request_blob_space]request_blob_body /\
request_blob_body=Seq(StoreByte(loc "blob")(loc "i"))(Seq request_blob_copy request_blob_publish).
Proof. split;reflexivity. Qed.

Lemma request_bytes_locals {F}(s t:state 64 F):locals t=locals s ->eval t request_bytes=eval s request_bytes.
Proof. intros L;unfold request_bytes;cbn[loc eval OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma request_bytes_resume {F}(s t:state 64 F)buf:
locals t=locals s |+(strlit "blob",ValWord buf) ->eval t request_bytes=eval s request_bytes.
Proof. intros L;unfold request_bytes;cbn[loc eval OPT_MMAP];rewrite L,!FLOOKUP_UPDATE;reflexivity. Qed.

Theorem request_blob_published {F}(s t:state 64 F)base n blob bytes:
has_word s(strlit "arr")base ->has_word s(strlit "n")n ->has_word s(strlit "blob")blob ->
eval s request_bytes=Some(ValWord bytes) ->evaluate(request_blob_publish,s)=(None,t) ->
let slot:=(base+n*n2w 16)%w in
locals t=locals s |+(strlit "n",ValWord(n+n2w 1)%w) /\globals t=globals s /\
memory t slot=Word blob /\memory t(slot+n2w 8)%w=Word(bytes+n2w 1)%w /\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base Nn Blob Bytes Run;cbn zeta.
destruct(seq_done _ _ _ _ Run)as(u & A & Rest);destruct(seq_done _ _ _ _ Rest)as(v & B & Adv).
destruct(store_keeps_bindings _ _ _ _ A)as(Lu & Gu);destruct(store_keeps_bindings _ _ _ _ B)as(Lv & Gv).
set(slot:=(base+n*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de _,s)=_ =>
assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity)end.
destruct(stored_word _ _ _ (loc "blob") _ _ D Blob A)as(_ & Wa & Fa).
lazymatch type of B with evaluate(Store ?de _,u)=_ =>
assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Base,Nn;change(Some(ValWord(base+(n*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity)end.
assert(Bu:eval u request_bytes=Some(ValWord bytes))by(rewrite(request_bytes_locals s u Lu);exact Bytes).
assert(V:eval u(Op asm.Add[request_bytes;Const(n2w 1)])=Some(ValWord(bytes+n2w 1)%w)) by(cbn[eval OPT_MMAP];rewrite Bu;reflexivity).
destruct(stored_word _ _ _ _ _ _ D' V B)as(_ & Wb & Fb).
assert(Ne:slot<>(slot+n2w 8)%w) by(intro Eq;apply(f_equal(fun x=>(x-slot)%w)) in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate).
destruct(assignment_state _ _ _ _ Adv)as(val & Inc & ->);cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,Nn in Inc;injection Inc as <-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End Qza1c.

Module Qza1d.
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
Theorem active_request_blob {F}(s t:state 64 F) hp base n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "arr")base ->has_word s(strlit "n")n ->
evaluate(request_blob_branch,s)=(None,t) ->
exists len next,let slot:=(base+n*n2w 16)%w in
w2n hp+w2n len+8<=w2n next /\w2n next<=w2n heap_limit /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\
has_word t(strlit "n")(n+n2w 1)%w /\memory t slot=Word hp /\memory t(slot+n2w 8)%w=Word(len+n2w 1)%w /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr Nn E;rewrite(proj1 request_blob_shape)in E.
assert(Valid:exists len,eval s request_bytes=Some(ValWord len)).
{ destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & u & Args & _).
change(OPT_MMAP(eval s)[Op asm.Add[request_bytes;Const(n2w 8)]]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;destruct(eval s request_bytes)as[[[len]| |]|]eqn:V in Args;try discriminate Args;eauto. }
destruct Valid as(len & Bytes).
assert(A:eval s request_blob_space=Some(ValWord(len+n2w 8)%w))by(unfold request_blob_space;cbn[eval OPT_MMAP];rewrite Bytes;reflexivity).
destruct(normal_allocate_binding s t (strlit "blob") request_blob_space request_blob_body _ hp M H Cap A E)
as(b & fin & Mb & Lb & Mem & Hb & Room & Limit & Body & Mt & Gt & Gb & Exit).
rewrite(proj2 request_blob_shape)in Body;destruct(seq_done _ _ _ _ Body)as(u & Tag & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & Copy & Pub).
assert(Blob:has_word b(strlit "blob")hp) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(byte_write_range (loc "blob")(loc "i") b u hp (w2n hp) 1 Blob ltac:(lia) Tag)as(Lu & Gu & Bu).
assert(Bu':has_word u(strlit "blob")hp)by(unfold has_word;rewrite Lu;exact Blob).
assert(U:eval u request_bytes=Some(ValWord len))by(rewrite(request_bytes_locals b u Lu),(request_bytes_resume s b hp Lb);exact Bytes).
destruct(request_blob_copy_range u v hp len (mapped_preserved _ _ _ _ Tag Mb) Bu' U Cap Copy)as(Small & Lv & Gv & W).
assert(Now:w2n(len+n2w 8)%w=w2n len+8)by(apply frame_slot_offset;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
assert(Bv:has_word v(strlit "blob")hp)by(unfold has_word;rewrite Lv;exact Bu').
assert(Av:has_word v(strlit "arr")base)by(unfold has_word;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Arr).
assert(Nv:has_word v(strlit "n")n)by(unfold has_word;rewrite Lv,Lu,Lb,FLOOKUP_UPDATE;exact Nn).
destruct(request_blob_published v fin base n hp len Av Nv Bv ltac:(rewrite(request_bytes_locals u v Lv);exact U) Pub)
as(Lf & Gf & C0 & C8 & Keep).
exists len,(heap_next hp(len+n2w 8)%w);cbn zeta;split;[lia|split;[exact Limit|split;[rewrite Gt,Gf,Gv,Gu,Gb;reflexivity|split]]].
- rewrite Exit;apply leave_word;[discriminate|unfold has_word;rewrite Lf,FLOOKUP_UPDATE;reflexivity].
- split;[rewrite Mt;exact C0|split;[rewrite Mt;exact C8|intros a Low X Y;rewrite Mt,Keep by assumption;rewrite W by(left;lia);rewrite Bu by(left;lia);exact(f_equal(fun m=>m a)Mem)]].
Qed.
End Qza1d.

Module Qza1e.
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
Import Qza1d Qza1b Qza1c Qz3c Qz1b Qz51 Qz52 Qz3e Qza17 Qz159.
Definition request_width_selection:=match request_array_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq a(Seq b(Seq c(Seq d _))))))=>Seq a(Seq b(Seq c d))
|_=>Skip end.
Definition choose_request_blob:=If(Cmp asm.NotEqual(loc "cnt")(Const(n2w 0)))request_blob_branch Skip.
Theorem request_row_choice {F}(s t:state 64 F) base n:
mapped s ->has_word s(strlit "arr")base ->has_word s(strlit "n")n ->evaluate(request_array_row,s)=(None,t) ->
exists b v:state 64 F,mapped b /\memory b=memory s /\globals b=globals s /\has_word b(strlit "arr")base /\has_word b(strlit "n")n /\
evaluate(choose_request_blob,b)=(None,v) /\memory t=memory v /\globals t=globals v /\
(forall x,has_word v(strlit "n")x ->has_word t(strlit "n")x).
Proof.
intros M Arr Nn Run.
do 3(let x:=fresh "value" in let u:=fresh "out" in destruct(normal_decl _ _ _ _ _ _ Run)as(x & u & _ & Next & ->);clear Run;rename Next into Run).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
do 4(let u:=fresh "phase" in let a:=fresh "Guard" in destruct(seq_done _ _ _ _ Run)as(u & a & Next);clear Run;rename Next into Run).
destruct(seq_done _ _ _ _ Run)as(v & Choose & Inc).
assert(Width:evaluate(request_width_selection,entry)=(None,phase2)) by(unfold request_width_selection;repeat first[eassumption|eapply normal_seq_join]).
pose proof(read_only_sound no_reads no_reads_sound request_width_selection eq_refl entry phase2 None (proj1 M) Width)as Data.
destruct(assignment_state _ _ _ _ Inc)as(x & _ & ->).
exists phase2,v;split;[exact(mapped_preserved _ _ _ _ Width M)|split;[exact(f_equal fst Data)|split;[exact(f_equal snd Data)|split]]].
- unfold has_word;rewrite(framed_sound (strlit "arr")request_width_selection eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Arr.
- split;[unfold has_word;rewrite(framed_sound (strlit "n")request_width_selection eq_refl _ _ _ Width Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn|].
split;[exact Choose|split;[reflexivity|split;[reflexivity|]]].
intros w W;do 3(apply leave_word;[discriminate|]);apply bind_other;[discriminate|exact W].
Qed.
End Qza1e.

Module Qza1f.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Import Qz891 Qz88b Qz436 Qz400.
Import Qz78e Qz89f Qz317 Qz31b.
Import Qz8c3.
Import Qz9cc.
Example block_index_workspace_checks:
List.forallb(excluded_entry block_allocation_mark before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry block_allocation_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_block_index_workspace {F} a b(s u:state 64 F)p:code s=guest_table ->block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark before_database_calls a=true ->
block_allocation_mark p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 block_index_workspace_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem block_index_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->block_allocation_mark p=true ->reached Qz1d.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ allocated_through(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_block_index_workspace first_initializer _ entry u p (proj1 M0) eq_refl eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_block_index_workspace sha_start _ a u p (proj1 Ma) eq_refl eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_block_index_workspace sponge_start _ b u p (proj1 Mb) eq_refl eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_block_index_workspace mpt_ssz_start _ c u p (proj1 Mc) eq_refl eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_block_index_workspace mpt_start _ d u p (proj1 Md) eq_refl eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable block_allocation_mark (proj2 block_index_workspace_checks) p u T5 Mark) as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qza1f.

Module Qza20.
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
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz2a0 Qz7f Qz6b1 Qz2f5 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz191 Qz400 Qz5f Qz72.

Import Qz9cd Qz9e5 Qz9cc Qz99a Qz436 Qz2ff Qz4da Qz40a.
Import Qz9e6 Qza1f Qz891.
Theorem state_init_after_index_workspace {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists key bs,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros M Base Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(block_index_workspace start u block_creation M Base eq_refl Visit)as(key & Startup & _ & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists key,bs;split;[exact Startup|];split;[|exact Low];rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs.
Qed.
End Qza20.

Module Qza21.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qza20 Qz891.
Theorem block_index_order_in_attempt input ctxt s0 k st p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st p u ->
exists key bs,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Site To.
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
assert(E:reached Qz1d.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_after_index_workspace start _ _ _ M (declaration_base _ _ _ D) E Run)as(key & bs & Key & Bs & Bound).
exists key,bs;split;[exact Key|split;[|exact Bound]].
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ (proj1(path_mapped _ _ _ _ M Site)) (proj2 block_pointer_after_init) To));exact Bs.
Qed.
End Qza21.

Module Qza22.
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
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qza20 Qz891.
Import Qza21 Qz23b Qz8c4.
Definition index_key_writer_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "klen" /\ f=strlit "rlp_encode_word")|_=>false end.
Definition outside_header_index f:=safe_before_init f &&negb(bool_decide(f=strlit "build_mpt_indexed" \/ f=strlit "payload_header")).
Example index_row_after_init_checks:
forallb(cut_entry tail_marker index_key_writer_site outside_header_index)(functions guestAst)=true /\
before_cut tail_marker index_key_writer_site outside_header_index Qz1d.entry_call=true /\
before_cut tail_marker index_key_writer_site outside_header_index trie_row=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem indexed_row_key_below_block input ctxt s0 k row:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start trie_row row ->
exists key bs,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\
FLOOKUP(globals row)(strlit "bs")=Some(ValWord bs) /\w2n key+16<=w2n bs.
Proof.
intros D start Seen;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct index_row_after_init_checks as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Seen)as(q & st & Mark & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach Mark)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(block_index_order_in_attempt input ctxt s0 k st trie_row row D Reach Sub)as(key & bs & K & B & Low).
destruct(installed_index_workspace start row trie_row M (declaration_base _ _ _ D) eq_refl Seen)as(actual & A & Here & _).
change(FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key))in K;rewrite A in K;injection K as <-.
exists actual,bs;auto.
Qed.
End Qza22.

Module Qza23.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz3 Qz5 Qz89e Qz49 Qz3fa Qz3ac Qz17e Qz2a0 Qz93.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Definition empty_digest_copy:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "out");Var Global(strlit "empty_trie_root");panLang.Const(n2w 32)].
Definition nonempty_root_hash:=match function_body guestFn_mpt_root with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem empty_index_root_around {F}(s t:state 64 F) handle dst ret:
code s=guest_table ->has_word s(strlit "m")handle ->memory s handle=Word(n2w 0) ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros C H Root Out Fit Eval;destruct(returned_decl _ _ _ _ _ _ _ Eval)as(v & last & Read & Tail & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Cell & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-.
rewrite Root in Cell;injection Cell as <-.
set(entry:=set_var(strlit "root")(ValWord(n2w 0))s)in *.
assert(K:has_word entry(strlit "root")(n2w 0))by(unfold has_word,entry;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite K in Tail.
change(match evaluate(Seq empty_digest_copy (panLang.Return(panLang.Const(n2w 0))),entry) with |(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(nonempty_root_hash,z)end=(Some(panSem.Return ret),last))in Tail.
destruct(evaluate(Seq empty_digest_copy (panLang.Return(panLang.Const(n2w 0))),entry))as[[r|]z]eqn:Done in Tail.
- injection Tail as -> <-.
destruct(returning_sequence empty_digest_copy (panLang.Return(panLang.Const(n2w 0))) entry z ret eq_refl Done)as(u & Copy & End).
destruct(encoding_return u z (panLang.Const(n2w 0))(n2w 0) ret eq_refl End)as(-> & ->).
assert(D:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(Qz3fa.copy_call_range entry u (Var Local(strlit "out")) (Var Global(strlit "empty_trie_root")) (panLang.Const(n2w 32)) dst 32 C D eq_refl eq_refl Fit Copy)as Same.
split;[|intros a Away;apply Same;exact Away].
exact(Qz93.globals_check_sound _ copy_globals_env empty_digest_copy eq_refl entry u None C Copy).
- rewrite(evaluate_eqn(Seq _ _))in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate in Done.
destruct(evaluate(empty_digest_copy,entry))as[[r|]mid];[discriminate|rewrite(evaluate_eqn(panLang.Return _))in Done;cbn[evaluate_body eval]in Done;discriminate].
Qed.
End Qza23.

Module Qza24.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz3 Qz5 Qz89e Qz49 Qz3fa Qz3ac Qz17e Qz2a0 Qz93.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Qza23.
Definition empty_digest_copy:=Qza23.empty_digest_copy.
Definition nonempty_root_hash:=Qza23.nonempty_root_hash.
Theorem empty_index_root_around {F}(s t:state 64 F) handle dst ret:
code s=guest_table ->has_word s(strlit "m")handle ->memory s handle=Word(n2w 0) ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof. exact(Qza23.empty_index_root_around s t handle dst ret). Qed.
Theorem empty_index_root_frame {F}(s t:state 64 F) handle dst ret:
code s=guest_table ->has_word s(strlit "m")handle ->memory s handle=Word(n2w 0) ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros C H R O Fit Run;destruct(empty_index_root_around s t handle dst ret C H R O Fit Run)as(G & Frame).
split;[exact G|intros a Low;apply Frame;left;exact Low].
Qed.
End Qza24.

Module Qza25.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9ed Qz436.
Open Scope N_scope.
Section Frame.
Context (track:bool).
Definition index_table_frame {F}(s:state 64 F)(hp:word 64):=if track then sponge_block_table s hp else True.
Lemma transport_index_table_frame {F}(s t:state 64 F)(hp next:word 64):
index_table_frame s hp ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->index_table_frame t next.
Proof.
unfold index_table_frame;destruct track;[apply sponge_block_table_frame|auto].
Qed.
End Frame.
End Qza25.

Module Qza26.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz922 Qz4c Qz40c Qz91f.
Import Qz9ed Qz926.
Lemma framed_pool_node_table_frame (track:bool) {F}(s t:state 64 F) h hp live kinds node offsets p ret hdr:
split_path_pool s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=trie_block_bytes(kinds node)) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(p,s)=(ret,t) ->globals t=globals s ->
writes_within(node_changed node offsets)(memory s)(memory t) ->(index_table_frame track) t hdr.
Proof.
intros (out & dst & sec & P & O & D & Room & Low & Idx & Above & Sec & Blocks & _) In Off Le Table E G W.
specialize(Above node In);pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp)as Lim.
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply W;intros (i & Member & Eq);specialize(Off i Member).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.


Theorem framed_branch_attachment_table (track:bool) {F}(s t:state 64 F) h hp live kinds br i child a rhs hdr:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
eval s a=Some(ValWord(Qz40c.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
(index_table_frame track) t hdr.
Proof.
intros Pool In K I Le Table A R E.
destruct(store_keeps_bindings _ _ _ _ E)as(_ & G).
apply((framed_pool_node_table_frame track) s t h hp live kinds br [32+i*8] (panLang.Store a rhs) None hdr Pool In);[|exact Le|exact Table|exact E|exact G|].
- intros off [<-|[]];rewrite K;change(32+i*8+8<=176);lia.
- destruct(stored_word s t a rhs _ _ A R E)as(_ & _ & Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End Qza26.

Module Qza27.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz9ed Qza26.
Theorem framed_split_terminal_table (track:bool) {F}(s t:state 64 F) h hp live kinds br v vl ptr size hdr:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->has_word s v ptr ->has_word s vl size ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros Pool In Kind Br V L Low Table Run;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(seq_done _ _ _ _ Run) as(u & A & B).
destruct(terminal_value_frame s u t(w2n hp) kinds live br (strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia) Blocks In Kind Graph Br V L A B) as(Post & G & Loc & Away).
assert(W:Qz39b.writes_within(Qz922.node_changed br [160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
apply((framed_pool_node_table_frame track) s t h hp live kinds br [160;168] (terminal_stores(strlit "br")v vl) None hdr Pool In);try assumption.
intros off [<-|[<-|[]]];rewrite Kind;cbn;lia.
Qed.
Definition split_terminal_table {F} := @framed_split_terminal_table true F.
End Qza27.

Module Qza28.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qza26 Qza27 Qz9ed.
Theorem framed_split_attached_table (track:bool) {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(split_attach lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
has_word s k key ->has_word s l len ->has_word s v ptr ->has_word s vl size ->
lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->split_buffer s h hp live kinds key len ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Low Table Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & ret & z & u & Args & Look & Enter & Alloc & _ & Site & Write & ->).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "nib")(key+n2w 1)%w /\has_word en(strlit "nlen")(len-n2w 1)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni & Ln & Pt & Sz).
pose proof Pool as(out0 & dst0 & sec0 & Hp0 & _ & _ & Room0 & _).
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_leaf) M B eq_refl Enter) as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite Hp0 in Ptr;injection Ptr as <-.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])en) by(intros q [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh en z hp ret (path_code _ _ (proj1 M) _ _ Enter) Hp0 Cap Sc Alloc)as(_ & _ & _ & Gl & Away).
assert(Tz:(index_table_frame track) z hdr).
{ apply((transport_index_table_frame track) en z hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(split_allocated_leaf start en z h hp live kinds _ _ ptr size ret M B Enter Pool (split_buffer_tail s h hp live kinds key len Nz Buf) Ni Ln Pt Sz Alloc) as(-> & New & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Keys:has_word after lf hp /\has_word after(strlit "br")br /\has_word after k key).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf & N & Key).
destruct(Keep key len Buf) as ((Alt & _) & _);destruct Alt as [Bad|(Fit & Bytes)];[contradiction|].
assert(Pos:0<w2n len) by(destruct(N.eq_dec(w2n len)0) as[Z|];[exfalso;apply Nz;rewrite <-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0) in Bytes.
destruct(small_nibble_index after key Bytes) as(i & I & Byte).
pose proof(split_slot_address after _ _ br key i N Key Byte) as Addr.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (FitOld & _) & _).
assert(Old:forall n,live n ->extended_kind kinds hp leaf_block n=kinds n).
{ intros n H;unfold extended_kind;destruct(decide _) as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
exact((framed_branch_attachment_table track) after u h (heap_next hp(n2w 64))(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) br i hp _ (Var Local lf) hdr New (or_introl In) (eq_trans (Old br In) Kind) I Low Tz Addr Leaf Write).
Qed.
End Qza28.

Module Qza29.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qza28 Qza27 Qz929 Qz9ed.
Lemma framed_split_named_table (track:bool) {F}(start s t:state 64 F) h hp live kinds br lf k l v vl hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(split_step lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
lf<>strlit "br" ->lf<>k ->split_local_input s h hp live kinds k l v vl ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(split_step lf k l v vl,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros M B Site P In Kind Br FB FK (key & len & ptr & size & K & L & V & VL & Buf) Low Table Run.
pose proof(branch_guard s l len (n2w 0) L)as G;unfold split_step in Site,Run.
destruct(bool_decide(len=n2w 0))eqn:Z.
- rewrite(take_true _ _ _ _ G)in Run;exact((framed_split_terminal_table track) s t h hp live kinds br v vl ptr size hdr P In Kind Br V VL Low Table Run).
- rewrite(take_false _ _ _ _ G)in Run;pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ _ _ G))as Side.
eapply((framed_split_attached_table track) start s t h hp live kinds br lf k l v vl key len ptr size hdr);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
Qed.


Theorem framed_two_leaf_pool_table (track:bool) {F}(start s t:state 64 F) h hp live kinds ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start split_body s ->
split_path_pool s h hp live kinds ->
split_local_input s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
split_local_input s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
(index_table_frame track) t hdr.
Proof.
intros M B At Pool First Second Low Table Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
pose proof Pool as(out & dst & sec & H0 & _ & _ & Room & _).
destruct(node_alloc_site_heap start en (function_body guestFn_node_new_branch) M B eq_refl Enter)as(base & Ptr & _ & Cap & Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
destruct(branch_fresh en z hp val(path_code _ _ (proj1 M) _ _ Enter) H0 Cap Al Alloc)as(_ & _ & _ & Gl & Away).
assert(Tz:(index_table_frame track) z hdr).
{ apply((transport_index_table_frame track) en z hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ Bound;apply Away;left;lia]. }
destruct(split_allocated_branch start en z h hp live kinds val M B Enter Pool Alloc) as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Loc:forall name w,name<>strlit "br" ->has_word s name w ->has_word entry name w).
{ intros name w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:has_word entry(strlit "br")hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=split_step (strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=split_step (strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u)) in Tail.
change(reached Qz1d.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br"))))) entry) in Site.
destruct(returning_sequence one _ entry u ret eq_refl Tail) as(x & A & T1).
destruct(returning_sequence two _ x u ret eq_refl T1) as(y & B2 & End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A)) as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _)) as At2.
set(h0:=heap_next hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=extended_kind kinds hp branch_block).
assert(R:live0 hp) by(right;reflexivity).
assert(T:ks0 hp=branch_block) by(unfold ks0,extended_kind;destruct(decide _);congruence).
assert(F1:split_local_input entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply transport_split_input;[exact First| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:split_local_input entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_split_input;[exact Second| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
pose proof((framed_split_named_table track) start entry x h h0 live0 ks0 hp _ _ _ _ _ hdr M B At1 New R T Br ltac:(discriminate) ltac:(discriminate) F1 Low Tz A)as Tx.
destruct(split_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate) ltac:(discriminate) F1 A) as(h1 & live1 & ks1 & P1 & R1 & T1' & L1 & Old1 & Keep1).
assert(Bx:has_word x(strlit "br")hp) by(unfold has_word;rewrite L1;exact Br).
assert(X2:split_local_input x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_split_input;[exact F2| |exact Keep1];intros name w _ W;unfold has_word;rewrite L1;exact W. }
pose proof((framed_split_named_table track) start x y h h1 live1 ks1 hp _ _ _ _ _ hdr M B At2 P1 R1 T1' Bx ltac:(discriminate) ltac:(discriminate) X2 Low Tx B2)as Ty.
destruct(split_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate) ltac:(discriminate) X2 B2) as(h2 & live2 & ks2 & P2 & R2 & T2 & L2 & Old2 & Keep2).
assert(By:has_word y(strlit "br")hp) by(unfold has_word;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite By in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
exact Ty.
Qed.
End Qza29.

Module Qza2a.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz8f3 Qz36c Qz8f2 Qz383 Qz3ac.
Import Qz9ed.
Theorem framed_split_extension_table (track:bool) {F}(start s t:state 64 F) h hp live kinds nib len child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->live_child live child ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B Site Pool (Data & Low) Ni Ln Ch Valid Le Table Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & Room & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_ext) M B eq_refl Site) as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret C Hp Cap Sc Run) as Fresh.
destruct Fresh as(_ & _ & _ & Gl & Away).
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a _ Bound;apply Away;left;lia].
Qed.
Definition split_extension_table {F} := @framed_split_extension_table true F.
Theorem framed_tail_split_extension_table (track:bool) {F}(start s t:state 64 F) h hp live kinds x y z nib len child ret hdr:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros args call M B At Pool Buf Valid X Y Z Le Table E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:(index_table_frame track) u hdr ->(index_table_frame track) t hdr).
{ intro H;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E.
destruct(clock s=?0) eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _) in E;[discriminate|];injection E as <-;exact H. }
unfold args in A;cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
apply End;exact((framed_split_extension_table track) start entry u h hp live kinds nib len child ret hdr M B Site Pool Buf N Len Ch Valid Le Table Run).
Qed.


Theorem framed_leaf_split_end_table (track:bool) {F}(start s t:state 64 F) h hp live kinds nib pl child ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start leaf_split_end s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib pl ->live_child live child ->has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")child ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool Buf Valid X Y Z Le Table E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) child ret Z R) as(-> & ->);exact Table. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
eapply((framed_tail_split_extension_table track) start s t h hp live kinds _ _ _ nib pl child ret hdr M B Side Pool Buf Valid X Y Z Le Table Tail).
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
End Qza2a.

Module Qza2b.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz92a Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qza29 Qza2a Qz9ed.
Theorem framed_leaf_split_binding_table (track:bool) {F}(start s t:state 64 F) h hp live kinds ek el rk rl pl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start leaf_split_bind s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 Low Table E.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
let a:=eval hnf in es in lazymatch a with [?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;destruct(eval s v) as[vp|] eqn:P;[|repeat destruct(eval s _) in Args;discriminate Args];
destruct(eval s vl) as[vn|] eqn:Sz;[|repeat destruct(eval s _) in Args;discriminate Args] end.
destruct(scalar_load_word _ _ _ P) as(oldp & ->);destruct(scalar_load_word _ _ _ Sz) as(oldsz & ->).
cbn [eval extra.OPT_MMAP] in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(F1:split_local_input en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:split_local_input en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds rk rl pl Incoming B2)]]]]. }
pose proof((framed_two_leaf_pool_table track) start en z h hp live kinds val hdr M B Enter Pool F1 F2 Low Table Run)as Tz.
destruct(two_leaf_stored_paths start en z h hp live kinds val M B Enter Pool F1 F2 Run) as(-> & next & more & ks & Post & Live & _ & _ & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "ek")ek /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
exact((framed_leaf_split_end_table track) start after u h next more ks ek pl hp ret hdr M B Site Post (Keep ek pl(split_buffer_prefix s h hp live kinds ek el pl Old B1)) (or_intror Live) X Y Z Low Tz End).
Qed.
End Qza2b.

Module Qza2c.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz309 Qz54c.
Import Qz92d Qza2b Qz9ed.
Import Qz903 Qz881 Qz30a Qz4d Qz51.
Definition push_cursor {F}(u:state 64 F)(parent key level len:word 64):=
has_word u top_key parent /\has_word u(strlit "key")key /\has_word u(strlit "level")level /\has_word u(strlit "klen")len.
Theorem extension_delete_prefix_cases {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start delete_prefix_binding s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(delete_prefix_binding,s)=(None,t) ->
(has_word t(strlit "res")node /\memory t=memory s /\globals t=globals s /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall k w,k<>strlit "res" ->k<>strlit "pl" ->has_word s k w ->has_word t k w) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
push_cursor u parent key level len /\evaluate(allocating_push true,u)=(None,z) /\t=leave_local s z(strlit "pl")).
Proof.
intros C At Pool Table N S L K Lv Len Top E.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & mid & last & Args & Look & Enter & Run & _ & Site & Arm & ->).
pose proof(path_code _ _ C _ _ At)as Cs;rewrite Cs in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))mid _ Cs Run)as Obs.
pose proof(normal_bind_clock _ _ _ _ _ _ _ E)as Tick.
assert(Call:Qz7e.entry_call s(strlit "common_prefix_length")insertion_prefix_args pc ls rt).
{ exists vs;split;[exact Args|split;[rewrite Cs;exact Look|exact Tick]]. }
destruct(insertion_matched_prefix s mid pc ls rt val seg sl key level len Cs S L K Lv Len Call Run)as(pl & -> & Bsl & Blen).
lazymatch type of Arm with evaluate(_,?x)=_=>set(u:=x)in * end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & BE & _).
destruct(split_read_frame s u h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE)as(P & _).
assert(T:sponge_block_table u hdr).
{ apply(sponge_block_table_frame s u hdr hdr Table (N.le_refl _));[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals mid=globals s);reflexivity|exact D|intros a _ _;change(memory mid a=memory s a);rewrite(f_equal fst Obs:memory mid=memory s);reflexivity]. }
assert(Guard:eval u delete_match_guard=Some(ValWord(if w2n pl<?w2n sl then n2w 1 else n2w 0))).
{ unfold u,delete_match_guard;cbn [eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;change(Some(ValWord(if (pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord(if w2n pl<?w2n sl then (n2w 1:word 64) else n2w 0)));rewrite word_lo_w2n;reflexivity. }
unfold extension_choice in Arm,Site;destruct(w2n pl<?w2n sl)eqn:Side.
- rewrite(take_true _ _ _ _ Guard)in Arm.
assert(Nu:has_word u(strlit "node")node)by exact N.
rewrite(assign_from_word _ _ _ _ _ Nu Arm);left.
split;[apply leave_word;[discriminate|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[exact(P Pool)|split;[exact T|]]]].
intros k w Nr Npl H;apply leave_word;[congruence|];unfold u,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite(take_false _ _ _ _ Guard)in Arm;right;apply N.ltb_ge in Side.
split;[lia|exists u,last;split;[eapply reached_child;[exact Site|exact(branch_run _ _ _ _ _ Guard)]|]].
split;[exact(P Pool)|split;[exact T|split;[exact N|split;[exact(conj Top(conj K(conj Lv Len)))|auto]]]].
Qed.
End Qza2c.

Module Qza2d.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Definition ext_delete_arm:=match kind_dispatch with If _ _ (If _ arm _) =>arm|_=>panLang.Skip end.
Theorem extension_delete_arm_cases {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node seg sl key level len parent:
code start=guest_table ->reached origin start ext_delete_arm s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->
has_word s(strlit "node")node ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s top_key parent ->evaluate(ext_delete_arm,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall k w,List.In k [strlit "go";strlit "top"] ->has_word s k w ->has_word t k w)) \/
(w2n sl<=w2n(len-level)%w /\exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\push_cursor u parent key level len /\evaluate(allocating_push true,u)=(None,z)).
Proof.
intros C At Pool Tab Nd Seg Sl K Lv Len Top E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & z & Read & At1 & R1 & ->).
pose proof(node_field_value s node 32 seg v Nd Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in *.
assert(Na:has_word a(strlit "node")node)by exact Nd.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At1 R1)as(v & mid & Read2 & Site & Run & ->).
pose proof(node_field_value a node 40 sl v Na Sl Read2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in * end.
change(reached origin start delete_prefix_binding en)in Site.
assert(S:has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "node")node /\has_word en(strlit "key")key /\has_word en(strlit "level")level /\has_word en(strlit "klen")len).
{ unfold en,a,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct S as(S & L & N & X & Y & Z).
destruct(extension_delete_prefix_cases start en mid h hp live kinds hdr node seg sl key level len parent C Site Pool Tab N S L X Y Z Top Run)as[(R & _ & _ & P & T & Keep)|(Fit & u & last & A & P & T & N' & Cursor & Call & _)].
- left;split;[repeat(apply leave_word;[discriminate|]);exact R|split;[exact P|split;[exact T|]]].
intros k w [<-|[<-|[]]] W;repeat(apply leave_word;[discriminate|]);apply Keep;[discriminate|discriminate|exact W|discriminate|discriminate|exact W].
- right;split;[exact Fit|exists u,last;auto 8].
Qed.
End Qza2d.

Module Qza2e.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qz9ed Qz921 Qza2d Qz30c Qz82e.
Definition node_hash_uncached:=match function_body guestFn_node_hash with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem hash_table_via_uncached_from {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->reached root start(function_body guestFn_node_hash)s ->split_path_pool s h hp live kinds ->
live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
(forall u,reached root start node_hash_uncached u ->memory u(node+n2w 24)%w=Word(n2w 0) ->
has_word u(strlit "node")node ->split_path_pool u h hp live kinds ->sponge_block_table u hdr ->
forall fin,evaluate(node_hash_uncached,u)=(Some(panSem.Return ret),fin) ->sponge_block_table fin hdr) ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M At P In Nd T Cold E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(sponge_block_table last hdr);apply(Cold en Next Cell);[unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact P|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;exact T.
Qed.
End Qza2e.

Module Qza2f.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz6a3 Qz191 ProtectedGlobal Qz2a5 Qz7 Qz402 Qz4c.
Definition publish_root_digest:=match node_hash_uncached with DecCall _ _ _ _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem publish_root_digest_table {F}(s t:state 64 F)hdr node dst len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
sponge_block_table s hdr ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
ret=ValWord dst /\memory t(node+n2w 24)%w=Word dst /\sponge_block_table t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Node Dst Len Low Base Fit T E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E)as(u & Hash & Tail)end.
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Nu:has_word u(strlit "node")node)by(unfold has_word;rewrite Lu;exact Node).
assert(Du:has_word u(strlit "h")dst)by(unfold has_word;rewrite Lu;exact Dst).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & Store & Done).
destruct(stored_word u v _ (Var Local(strlit "h")) _ dst (increment_eval u _ _ _ Nu) Du Store)as(_ & W & Away).
destruct(store_keeps_bindings _ _ _ _ Store)as(Lv & Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(encoding_return v t _ _ _ Dv Done)as[-> ->].
split;[reflexivity|split;[exact W|]].
apply(sponge_block_table_frame s v hdr hdr T(N.le_refl _)).
- rewrite Gv;exact(full_globals_sound (strlit "bs") _ (@preserves_key_sound F _ 6) (discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")]) eq_refl s u None C Hash).
- rewrite(proj1(evaluate_invariants _ _ _ _ Store));exact(proj1(evaluate_invariants _ _ _ _ Hash)).
- intros a S H;rewrite Away by(intro Eq;subst a;lia).
exact(keccak_preserves_low_cell s u (RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h")) _ _ dst len a C St Pad Dst Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Fit Hash).
Qed.
End Qza2f.

Module Qza30.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qz778 Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Definition uncached_root_table_from {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start node_hash_uncached s ->split_path_pool s h hp live kinds ->live node ->has_word s(strlit "node")node ->
memory s(node+n2w 24)%w=Word(n2w 0) ->sponge_block_table s hdr ->evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Theorem nonempty_root_digest_table_from {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->uncached_root_table_from root start h hdr ->reached root start nonempty_root_hash s ->
split_path_pool s h hp live kinds ->live node ->has_word s(strlit "root")node ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Cold At Pool In R Out Low Fit T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(function_body guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:sponge_block_table z hdr).
{ apply(hash_table_via_uncached_from root start en z h hp live kinds hdr node val M Enter Pool In N T);[intros u Hit Cell Nu Pu Tu fin X;exact(Cold u fin hp live kinds node val Hit Pu In Nu Cell Tu X)|exact Run]. }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(returning_sequence copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(encoding_return u last (panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:has_word after(strlit "out")dst)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(path_code _ _(proj1 M)_ _ Site)as C.
pose proof(Qz3fa.copy_call_range after u (Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
apply(sponge_block_table_frame after u hdr hdr Tz(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Copy))|intros a _ B;apply Away;left;lia].
lazymatch type of Copy with evaluate(?call,_)=_=>rewrite(Qz93.globals_check_sound _ copy_globals_env call eq_refl after u None C Copy);reflexivity end.
Qed.
End Qza30.

Module Qza31.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz2f9 Qz162 Qz63 Qza2f Qza12 Qza04 Qz4d.
Definition allocate_root_digest:=match node_hash_uncached with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem allocate_root_digest_table {F}(s t:state 64 F)hdr node hp ptr len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->sponge_block_table s hdr ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Hp Bound Node Pair Low Base T E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z _ _ C A Alloc)as(p & Gp & Room & Limit & -> & Mem & Glob).
change(heap_ptr_at s p)in Gp;unfold heap_ptr_at in Gp,Hp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Bound);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Scratch:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord sponge_state_address));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord sponge_pad_address));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
assert(Tab:sponge_block_table en hdr).
{ apply(sponge_block_table_frame s en hdr hdr T(N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Glob,FLOOKUP_UPDATE;reflexivity|exact Dz|intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity]. }
destruct(publish_root_digest_table en fin hdr node hp len ret (eq_trans Cz C) Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt heap_limit);lia) Tab Tail)as(_ & _ & Fini);exact Fini.
Qed.
End Qza31.

Module Qza32.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz2f9 Qz162 Qz63 Qza2f Qza12 Qza04 Qz4d.
Import Qza30 Qza31 Qz778.
Import Qz1a2 Qz3fb Qz29f Qz3df Qz9b Qz9b4 Qz8c Qz50e.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->
evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->
exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a & ->);destruct(Y _ eq_refl)as(b & ->);intros[= <- <-];exists a,b;auto.
Qed.
Theorem returning_node_rlp_view_from {F} (root:prog 64)(start s t:state 64 F)node ret:
mapped start ->reached root start(function_body guestFn_node_rlp)s ->has_word s(strlit "node")node ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\
((memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s) \/
exists en z rv,reached root start(function_body guestFn__node_rlp_fill)en /\has_word en(strlit "node")node /\
en=set_locals (locals en)(dec_clock s) /\memory en(node+n2w 8)%w=Word(n2w 0) /\
evaluate(function_body guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) /\
memory t=memory z /\globals t=globals z /\memaddrs t=memaddrs z).
Proof.
intros M At Nd E;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 8)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 8 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in *;destruct(guarded_returns entry last g early later ret eq_refl Run)as(w & G & More)end.
assert(K:has_word entry(strlit "cached")cached)by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;destruct(bool_decide(cached=n2w 0))eqn:Eq;injection G as <-.
2:{ destruct(return_pair_words entry last (Var Local(strlit "cached"))(leaf_field 16)ret ltac:(intros v B;cbn[eval]in B;rewrite K in B;injection B as <-;eauto) (scalar_load_word entry _) More)as(a & b & -> & ->);exists a,b;split;[reflexivity|left;auto]. }
apply bool_decide_spec in Eq;subst cached.
lazymatch type of More with context[evaluate(Seq ?test (Seq ?call ?end_),_)]=>
change(evaluate(Seq test(Seq call end_),entry)=(Some(panSem.Return ret),last))in More;
destruct(returning_sequence test _ entry last ret eq_refl More)as(u & Test & More2);
assert(Same:u=entry)by(exact(mpt_fail_guard _ _ entry u C Test));subst u;
destruct(returning_sequence call end_ entry last ret eq_refl More2)as(mid & Fill & End)
end.
destruct(ordinary_call_exit _ _ _ _ _ Fill Logic.I)as(args & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
assert(N:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
cbn[extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(function_body guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Site with reached _ _ (Seq ?test _) _=>assert(Skip:evaluate(test,entry)=(None,entry))by(rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity)end.
assert(Path:reached root start(function_body guestFn__node_rlp_fill)(set_locals ls(dec_clock entry))).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Skip]|apply seq_right_run;exact Test]|apply seq_left_run]|].
apply called_run with(rt:=sh);exists[ValWord node];split;[cbn[extra.OPT_MMAP eval];rewrite N;reflexivity|];split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Fill)]. }
unfold lookup_code in Look;change(code entry)with(code s)in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
destruct(return_pair_words _ last (leaf_field 8)(leaf_field 16)ret (scalar_load_word _ _)(scalar_load_word _ _) End)as(a & b & -> & ->).
exists a,b;split;[reflexivity|right];eexists _,z,rv;split;[exact Path|];repeat first[exact Body|exact Cell|split|reflexivity].
Qed.
End Qza32.

Module Qza33.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz2f9 Qz162 Qz63 Qza2f Qza12 Qza04 Qz4d.
Import Qza30 Qza31 Qz778.
Definition returned_root_encoding_from {F} (root:prog 64)(start:state 64 F)h hdr:=forall s t hp live kinds node ret,
reached root start(function_body guestFn_node_rlp)s ->split_path_pool s h hp live kinds ->
live node ->has_word s(strlit "node")node ->sponge_block_table s hdr ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\heap_ptr_at t next /\
w2n hdr<=w2n next /\w2n next<=w2n heap_limit /\keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier /\sponge_block_table t hdr.
Theorem uncached_table_from_encoding_from {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->returned_root_encoding_from root start h hdr ->uncached_root_table_from root start h hdr.
Proof.
intros M Low Enc s t hp live kinds node ret At Pool In Nd Cell T E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Enc en z hp live kinds node val Enter Pool In N T Run)as(ptr & len & next & -> & Hp & Base & Cap & Scratch & Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite frame_slot_offset;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
exact(allocate_root_digest_table after last hdr node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp Cap Na eq_refl Addr Base Tab Tail).
Qed.
End Qza33.

Module Qza34.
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
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qz436 Qza02.
Import Qz8c6 Qz8c Qz2a0 Qz29e.
Import Qza15 Qz23b Qz8c8 Qz465.
Definition index_root_tail:=match initialized_index with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
End Qza34.

Module Qza35.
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
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz2f4 Qz431 Qz436 Qz435 Qz400 Qz434 Qz432 Qz1d Qz43a Qz22 Qz437.
Import Qz316 Qz317 Qz318.
Import Qz43b Qz31f Qz31c Qz319 Qz31a.
Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz2f5 Qz319.
Import Parameters.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz162 Qz4b Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import alignment.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz40a Qz400 Qz5dc Qz5db.
Import Qz78e Qz43b.
Definition encoding_site(p:prog 64):=match p with Dec k One (panLang.Load One _) _=>bool_decide(k=strlit "cached")|_=>false end.
Lemma encoding_excluded:forallb(excluded_entry encoding_site early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma encoding_outside_writers:forallb(excluded_entry encoding_site Qz43b.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_encoding {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site encoding_site early_calls a=true ->encoding_site p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ encoding_excluded _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem encoding_runtime_layout {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
encoding_site p=true ->reached Qz1d.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u) /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_encoding first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_encoding sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_encoding sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
split;[|exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3)].
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ encoding_site encoding_outside_writers Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qza35.

Module Qza36.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz2f9 Qz162 Qz63 Qza2f Qza12 Qza04 Qz4d.
Import Qza30 Qza31 Qz778.
Import Qz1a2 Qz3fb Qz29f Qz3df Qz9b Qz9b4 Qz8c Qz50e.
Import Qza32 Qza33.
Definition root_encoding_layout {F}(s:state 64 F)hdr:=exists hp,heap_ptr_at s hp /\w2n hdr<=w2n hp /\w2n hp<=w2n heap_limit /\
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier /\sponge_block_table s hdr.
Lemma encoding_layout_frame {F}(s t:state 64 F)hdr:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->root_encoding_layout s hdr ->root_encoding_layout t hdr.
Proof.
intros Mem Gl Dom (hp & Hp & Low & Fit & Scr & Tab);exists hp;split;[unfold heap_ptr_at;rewrite Gl;exact Hp|split;[exact Low|split;[exact Fit|split]]].
- unfold keccak_scratch_layout in *;rewrite Gl;exact Scr.
- apply(sponge_block_table_frame s t hdr hdr Tab(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity].
Qed.
Theorem root_encoding_via_fill_from {F} (root:prog 64)(start:state 64 F)h hdr:
mapped start ->w2n hdr<=w2n h ->
(forall s hp live kinds,reached root start(function_body guestFn_node_rlp)s ->split_path_pool s h hp live kinds ->
w2n hp<=w2n heap_limit /\keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier) ->
(forall en z hp live kinds node rv,reached root start(function_body guestFn__node_rlp_fill)en ->
split_path_pool en h hp live kinds ->live node ->has_word en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
root_encoding_layout en hdr ->evaluate(function_body guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->root_encoding_layout z hdr) ->
returned_root_encoding_from root start h hdr.
Proof.
intros M Low Init Fill s t hp live kinds node ret At Pool In Nd T E.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
assert(Initial:root_encoding_layout s hdr).
{ destruct(Init s hp live kinds At Pool)as(Cap & Scratch);destruct Pool as(o & d & sec & Hp & _ & _ & Floor & _).
exists hp;repeat first[assumption|split|lia]. }
assert(Result:root_encoding_layout t hdr).
{ destruct Arms as[(Mem & Gl & Dom)|(en & z & rv & Ent & N & Same & Miss & Run & Mem & Gl & Dom)].
- exact(encoding_layout_frame s t hdr Mem Gl Dom Initial).
- apply(encoding_layout_frame z t hdr Mem Gl Dom);apply(Fill en z hp live kinds node rv Ent);[rewrite Same;exact Pool|exact In|exact N|exact Miss|rewrite Same;exact Initial|exact Run]. }
destruct Result as(next & Facts);exists ptr,len,next;auto.
Qed.
End Qza36.

Module Qza37.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza30 Qz90e Qz921 Qz82e.
Theorem index_root_table_from {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->uncached_root_table_from origin start h hdr ->reached origin start(function_body guestFn_mpt_root)s ->
indexed_path_graph s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Cold At (hp & out & scratch & root & sec & live & kinds & Hp & Hs & K & Room & Lo & Kl & High & (Cell & Secure) & Blocks & Graph & Valid & Paths & Height) H O Low Fit T E.
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_frame s t h dst ret C H Cell O Fit E)as(G & Before).
apply(sponge_block_table_frame s t hdr hdr T(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros;apply Before;lia].
- destruct Valid as[Z|In];[contradiction|].
assert(Pool:split_path_pool s h hp live kinds)by(exists out,scratch,sec;repeat first[assumption|split]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(setter_root_read s v Read)as(m & old & Key & Stored & ->);unfold has_word in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:has_word en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(take_false _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(nonempty_root_digest_table_from origin start en last h hp live kinds hdr root dst ret M Cold Next Pool In R O Low Fit T Run).
Qed.
End Qza37.

Module Qza38.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz63 Qz1a2 Qza12 Qza11 Qz50f Qz3ad Qz4b Qz8c6 Qz89c Qz9ed Qz162 Qz72 Qz17 Qz7e Qz196 Qz46 Qz7 Qz1ad Qz3ac Qz40a Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import Qza34 Qza24 Qz8c8 Qz23b Qz49 Qz50e Qz8c Qz2a0 Qz4d Qz39b Qz93.
Local Opaque evaluate guest_table.
Theorem empty_index_builder_frame {F}(s t:state 64 F) mark dst ret:
mapped s ->heap_ptr_at s mark ->w2n mark<=w2n heap_limit ->has_word s(strlit "n")(n2w 0) ->
has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t mark /\(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n mark ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M Hp Cap Zero Dest Fit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(av & pc & ls & rt & v & z & last & _ & Look & Get & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s))z (Var Global(strlit "heap_ptr"))mark v Hp Get)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & b & ps & sh & h & fin & end_ & [= <-] & L & New & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ h (proj1 M) Hp Cap R S New)as((-> & Room & Limit & G & Keep) & Handle).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & final & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
assert(I:has_word head(strlit "i")(n2w 0))by reflexivity.
assert(N:has_word head(strlit "n")(n2w 0))by(unfold head,en,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Zero).
assert(Skip:evaluate(index_loop,head)=(None,head)).
{ change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,head)=(None,head)).
rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite I,N;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate,Skip in Phase.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ head final ret eq_refl Phase)as(after & Root & Rest).
assert(Mh:has_word head(strlit "m")mark)by(unfold head,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Dh:has_word head(strlit "out")dst)by(unfold head,en,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Dest).
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(C:code head=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 M)).
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <- <-.
lazymatch type of Call with evaluate(_,?st)=_=>set(root_entry:=st)in * end.
destruct(empty_index_root_frame root_entry mid mark dst value C eq_refl (proj1 Handle) eq_refl Fit Call)as(Gl & Before).
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ final ret eq_refl Rest)as(released & Release & End).
assert(Mark:has_word (set_locals(locals head)mid)(strlit "mark")mark)by(unfold head,en,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(release_mark_effect (set_locals(locals head)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released final (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(FLOOKUP(globals released)(strlit "heap_ptr")=Some(ValWord mark));rewrite Gr,FLOOKUP_UPDATE;reflexivity|split].
- intros k Ne;change(FLOOKUP(globals released)k=FLOOKUP(globals s)k);rewrite Gr,FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=k))eqn:SameKey;[congruence|].
change(FLOOKUP(globals mid)k=FLOOKUP(globals s)k);rewrite Gl;change(FLOOKUP(globals fin)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE,SameKey;reflexivity.
- intros a Old Low;change(memory released a=memory s a);rewrite Mem;change(memory mid a=memory s a);rewrite Before by exact Low;apply Keep;left;lia.
Qed.
End Qza38.

Module Qza39.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza30 Qz90e Qz921 Qz82e.
Import Qza37 Qza38 Qz9b4 Qz50e Qz8c Qza34 Qz1a2 Qz8c8 Qz23b.
Theorem index_root_tail_table_from {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->uncached_root_table_from origin start h hdr ->reached origin start index_root_tail s ->
indexed_path_graph s h ->has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros M Cold At Graph Mh Dh Mark Low Fit T E.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ s t ret eq_refl E)as(after & Root & Rest).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(ordinary_call_exit _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(function_body guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists [ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(returned_discard_has_clock _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(index_root_table_from origin start _ mid h hdr dst value M Cold Entry Graph eq_refl eq_refl Low Fit T Call)as Tmid.
destruct(returning_sequence (panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ _ t ret eq_refl Rest)as(released & Release & End).
destruct(release_mark_effect (set_locals(locals s)mid) released mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Mark Release)as(_ & Mem & Gr).
destruct(encoding_return released t (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
apply(sponge_block_table_frame (set_locals(locals s)mid) released hdr hdr Tmid(N.le_refl _));[rewrite Gr,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Mem;reflexivity].
Qed.
End Qza39.

Module Qza3a.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.
Local Opaque guestAst guest_table evaluate.
Import Qza24 Qza2e Qz921 Qz82e Qz903 Qz8d4.
Import Qz2f9 Qz162 Qz63 Qza2f Qza12 Qza04 Qz4d.
Import Qza30 Qza31 Qz778.
Import Qz1a2 Qz3fb Qz29f Qz3df Qz9b Qz9b4 Qz8c Qz50e.
Import Qza32 Qza33.
Import Qza34 Qz8c8 Qz23b Qza35 Qza36 Qza37 Qza39 Qz90e.
Import Qz63b Qz1a3.
Definition indexed_encoding_fill_at {F}(start:state 64 F)h hdr (en:state 64 F):=forall z hp live kinds node rv,
reached Qz1d.entry_call start(function_body guestFn__node_rlp_fill)en ->
split_path_pool en h hp live kinds ->live node ->has_word en(strlit "node")node ->memory en(node+n2w 8)%w=Word(n2w 0) ->
root_encoding_layout en hdr ->evaluate(function_body guestFn__node_rlp_fill,en)=(Some(panSem.Return rv),z) ->root_encoding_layout z hdr.


Theorem timed_root_tail_via_fills {F}(start s t:state 64 F)h hdr dst mark ret lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
(forall en,lower<=clock en ->indexed_encoding_fill_at start h hdr en) ->
reached Qz1d.entry_call start index_root_tail s ->indexed_path_graph s h ->
has_word s(strlit "m")h ->has_word s(strlit "out")dst ->has_word s(strlit "mark")mark ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->sponge_block_table s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->sponge_block_table t hdr.
Proof.
intros M Base Low Fill At Graph H O Mark D Fit T E Time.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(index_root_tail_table_from index_root_tail s s t h hdr dst mark ret Ms);try assumption;[|apply reached_root].
apply(uncached_table_from_encoding_from index_root_tail s h hdr Ms Low).
apply(root_encoding_via_fill_from index_root_tail s h hdr Ms Low).
- intros u hp live kinds P (o & d & sec & Ptr & Rest).
destruct(encoding_runtime_layout start u (function_body guestFn_node_rlp) M Base eq_refl (reached_trans _ _ _ _ _ _ At P))as((next & Hp & _ & Cap) & Scr).
rewrite Ptr in Hp;injection Hp as <-;auto.
- intros en z hp live kinds node rv Site Pool Member N Miss Layout Run.
pose proof(reached_exit_clock _ _ _ _ Site)as Bound;rewrite E in Bound;cbn[snd]in Bound.
exact(Fill en ltac:(lia) z hp live kinds node rv (reached_trans _ _ _ _ _ _ At Site) Pool Member N Miss Layout Run).
Qed.
End Qza3a.

Module Qza3b.
Import alignment.
Import Qz46.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz8d6.

Import Qz8fc.
Import Qz8fd Qz8fe Qz87c Qz7f.
Import asm.
Import Qz8ff Qz82e Qz899 Qza8 Qz6be Qz6bc.
Import Qz900 Qz40c Qz195.
Import Qz901 Qz4be Qz4bf Qz9b.
Import Qz902.
Import Qz8f7.
Import Qz54c Qz904.
Import Qz905 Qz778.
Import Qz895 Qz39b Qz36c.
Import Qz906 Qz907.
Import Qz8d4 Qz8dc.
Import Qz8db Qz90a Qz909 Qz90b Qz90c Qz90d.
Import Qz8d6 Qz8c9 Qz427.
Import Qz8d5 Qz3ab Qz816 Qz90e Qz8c5 Qz40a Qz3ac.
Theorem index_encoder_preserves_paths {F}(s t:state 64 F) h dst w ret:
code s=guest_table ->indexed_path_graph s h ->allocated_through(w2n dst+16)(globals s) ->
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "w")w ->evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros C (hp & out & d & root & sec & live & kinds & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Blocks & Graph & Valid & Paths & AboveKeys)
(hp2 & P2 & _ & Hi) Dst D W E;rewrite Ptr in P2;injection P2 as <-;rewrite Dst in Key;injection Key as <-.
pose proof(w2n_lt hp) as Limit;destruct(rlp_word_output_range s t dst w ret C D W ltac:(lia) E) as(k & B & _ & G & Outside).
destruct(frame_high_paths s t(w2n h+16)(w2n hp)kinds live word_encoder (Some(panSem.Return ret)) ltac:(lia) Blocks NodeLow Paths AboveKeys E ltac:(intros a La;apply Outside;right;lia)) as(New & AboveNew).
exists hp,out,dst,root,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(trie_handle h root sec));[|exact Handle];intros a [->| ->];apply Outside;right;[lia|rewrite frame_slot_offset by lia;lia]|split;[exact Blocks|split;[|exact(conj Valid(conj New AboveNew))]]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);pose proof(proj1 Blocks n In) as Fit;pose proof(NodeLow n In) as Above.
destruct(structural_word_in_block (kinds n)n a ltac:(lia) Edge) as(Lo & _);apply Outside;right;lia.
Qed.
End Qza3b.

Module Qza3c.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8d6 Qz8cc Qz8cb Qz8ca Qz60.
Import Qz90e Qza3b.
Lemma paths_at_set_call {F}(start row st:state 64 F) h i:mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start trie_row row ->
has_word row(strlit "m")h ->has_word row(strlit "i")i ->indexed_path_graph row h ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->
has_word st(strlit "m")h /\indexed_path_graph st h.
Proof.
intros M B Seen H Ix Own (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(installed_index_workspace start row trie_row M B eq_refl Seen) as(dst & _ & Key & Floor).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(index_encoder_preserves_paths entry z h dst i val C Own Floor Key D W Run)].
Qed.
End Qza3c.

Module Qza3d.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Lemma block_table_storage_frame {F}(s t:state 64 F)(hp next owner:word 64):
sponge_block_table s hp ->w2n hp<=w2n next -> FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->sponge_block_table t next.
Proof.
intros(bs & tab & B & (D & Slot) & Low & Gap & Fit & Empty) Grow Owner G Dom Mem;rewrite B in Owner;injection Owner as <-.
exists bs,tab;split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Mem;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact Low|split;[exact Gap|split;[lia|]]];apply(bounded_empty_read_frame s t hp next bs tab Empty Grow Dom).
intros off Small;unfold gas_cell;rewrite Mem;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Opaque guestAst guest_table evaluate.
Theorem block_table_at_row_setter input ctxt s0 k row st hdr i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start trie_row row ->has_word row(strlit "i")i ->sponge_block_table row hdr ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->sponge_block_table st hdr.
Proof.
intros D start Seen Ix Own (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
assert(M:mapped (set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(indexed_row_key_below_block input ctxt s0 k row D Seen)as(dst & bs & Key & Bs & Low).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D0:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia) Run)as(n & Limit & _ & G & Mem).
apply(block_table_storage_frame row _ hdr hdr bs Own (N.le_refl _) Bs).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals row)(strlit "bs"));rewrite G;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a High _;apply Mem;right;lia.
Qed.
End Qza3d.

Module Qza3e.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz8d6 Qz8d1 Qz8d4 Qz8d5.
Import Qz8d7.
Import Qz90e Qz90f Qz90c.
Import alignment.
Import Qz908 Qz909 Qz895 Qz87e.
Import Qz8c6 Qz23b Qz313 Qz910 Qz8c8 Qz8c7 Qz8bd.
Lemma setter_entry_handle {F}(s:state 64 F) h k a b c d ls rt:
code s=guest_table ->has_word s k h ->
Qz7e.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d] setter_body ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "m")h.
Proof.
intros C H (vs & Args & Look & _);cbn [OPT_MMAP] in Args;change(eval s(Var Local k)) with (FLOOKUP(locals s)k) in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,declmpt_set in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qza3e.

Module Qza3f.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d2.
Import Qz914 Qz8d3.
Import Qz9ed.
Lemma indexed_delete_zero_table {F}(s t:state 64 F) hdr:
mapped s ->has_word s(strlit "root")(n2w 0) ->sponge_block_table s hdr ->
evaluate(setter_delete,s)=(None,t) ->sponge_block_table t hdr /\has_word t(strlit "root")(n2w 0).
Proof.
intros M Old Table E;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(proj1 M),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_delete_wrapper entry z v (proj1 M) N Run) as(-> & Mem & G).
split;[|unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
apply(sponge_block_table_frame s _ hdr hdr Table (N.le_refl _)).
- exact(G (strlit "bs") ltac:(discriminate)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros a _ _;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma indexed_root_store_table {F}(s t:state 64 F) hdr handle newroot ret:
has_word s(strlit "m")handle ->has_word s(strlit "root")newroot ->w2n hdr<=w2n handle ->sponge_block_table s hdr ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->sponge_block_table t hdr.
Proof.
intros H R Low Table E;destruct(setter_store_trace s t handle newroot ret H R E)as(G & _ & Mem).
apply(sponge_block_table_frame s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;rewrite Mem;destruct(decide(a=handle));[subst a;lia|reflexivity].
Qed.
End Qza3f.

Module Qza40.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz9ed Qz40a.
Theorem assign_leaf_block_table {F}(s t:state 64 F) hdr dst args:
code s=guest_table ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")args,s)=(None,t) ->
exists r,has_word t dst r /\sponge_block_table t hdr.
Proof.
intros C (hp & Ptr & Floor & Cap) Table E;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H
| H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
repeat match goal with S:One=shape_of ?val |- _=>let w:=fresh "word" in destruct(shaped_one val(eq_sym S)) as(w & ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Sc:forall k,List.In k(List.map strlit ["nib";"nlen";"vptr";"vlen"]) ->exists w,has_word entry k w).
{ intros k [<-|[<-|[<-|[<-|[]]]]];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
destruct(leaf_fresh entry z hp v C Ptr Cap ltac:(intros k In;destruct(Sc k In)as[w H];exists(Word w);exact H) Leaf)as(-> & _ & _ & G & Mem).
exists hp;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
apply(sponge_block_table_frame s _ hdr hdr Table (N.le_refl _)).
- change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Leaf)).
- intros a _ Bound;apply Mem;left;lia.
Qed.
End Qza40.

Module Qza41.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz919 Qz916 Qz90e Qz911.
Import Qz9ed Qz40a Qza40.
Definition table_null_row_result {F}(t:state 64 F) h:=exists r,has_word t(strlit "result")r /\sponge_block_table t h /\inactive(strlit "go")t.
Lemma table_null_relink {F}(s t:state 64 F) h r:code s=guest_table ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "r")r ->
sponge_block_table s h ->inactive(strlit "go")s ->evaluate(insert_tail,s)=(None,t) ->table_null_row_result t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E) as(u & Write & Rotate).
unfold write_parent_link in Write;pose proof(branch_guard s _ (n2w 0)(n2w 0) Slot) as G.
rewrite(take_true _ _ _ _ G) in Write;rewrite(assign_from_word _ _ _ _ _ R Write) in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry) in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl en t None C Rotate) as Obs.
exists r;split;[unfold has_word;rewrite(framed_sound (strlit "result") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[apply(sponge_block_table_frame en t h h Ready (N.le_refl _));[rewrite (f_equal snd Obs:globals t=globals en);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Rotate))|intros;rewrite(f_equal fst Obs:memory t=memory en);reflexivity]|].
unfold inactive,has_word;rewrite(framed_sound (strlit "go") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition table_null_row_step {F}(start:state 64 F) h p:=forall s t,reached Qz1d.entry_call start p s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->allocated_through(w2n h)(globals s) ->sponge_block_table s h ->
evaluate(p,s)=(None,t) ->table_null_row_result t h.
Lemma table_null_row_decl {F}(start:state 64 F) h k sh e p:
k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->
table_null_row_step start h p ->table_null_row_step start h(Dec k sh e p).
Proof.
intros N S G R Next s t At Node Slot Credit Own E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & z & _ & Site & Run & ->).
destruct(Next _ _ Site ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) Credit Own Run) as(r & Res & Ready & Off).
exists r;split;[now apply leave_word|split;[exact Ready|apply leave_word;assumption]].
Qed.
Theorem table_null_indexed_row {F}(start:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->table_null_row_step start h insert_row.
Proof.
intros M B;unfold insert_row,outer_step;cbn [first_loop function_body guestFn__mpt_insert_node body].
do 4 (apply table_null_row_decl;[discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Credit Own E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);
destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")(n2w 0)) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _ (n2w 0)(n2w 0) Nd) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test)) as Leaf.
destruct(assign_leaf_block_table en last h (strlit "r") _ (path_code _ _ (proj1 M) _ _ Leaf) Credit Own Choice) as(r & R & Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
apply(table_null_relink last t h r);[rewrite Code;exact(path_code _ _ (proj1 M) _ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "slot") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "go") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qza41.

Module Qza42.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz314 Qz465 Qz3af Qz49 Qz3ac.
Import Qz8d6.
Import Qz919 Qz91a Qz911.
Import Qza41 Qz9ed Qz40a.
Lemma one_table_insertion_row {F}(start s t:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
allocated_through(w2n h)(globals s) ->sponge_block_table s h ->evaluate(While descent_guard insert_row,s)=(None,t) ->table_null_row_result t h.
Proof.
intros M B At Nd Slot Go Credit Own E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1d.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(table_null_indexed_row start h M B (dec_clock s) u Site Nd Slot Credit Own Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem empty_root_insert_table {F}(start s t:state 64 F) h ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")(n2w 0) ->allocated_through(w2n h)(globals s) ->sponge_block_table s h ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\sponge_block_table t h.
Proof.
intros M B At Nd Credit Own Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
destruct(one_table_insertion_row start entry u h M B Site N ltac:(reflexivity) ltac:(reflexivity) Credit Own Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qza42.

Module Qza43.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d2.
Import Qz8d3 Qz8d6.
Import Qz915 Qz911 Qz916 Qz910 Qz919 Qz91b.
Import Qza42 Qz9ed Qz40a.
Lemma root_insert_call_table {F}(start s t:state 64 F) hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start insert_set_call s ->
has_word s(strlit "root")(n2w 0) ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(insert_set_call,s)=(None,t) ->exists r,has_word t(strlit "root")r /\sponge_block_table t hdr.
Proof.
intros M B Site Old Credit Table E;destruct(assignment_call _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "root")))with(FLOOKUP(locals s)(strlit "root"))in Args;rewrite Old in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)eqn:?;try discriminate Args end;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ Site),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_root_insert_table start entry z hdr v M B Visit N Credit Table Run)as(r & -> & Kept).
exists r;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Kept].
Qed.
End Qza43.

Module Qza44.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz8d6 Qz8d1 Qz8d4 Qz8d5.
Import Qz8d7.
Import Qz90e Qz90f Qz90c.
Import alignment.
Import Qz908 Qz909 Qz895 Qz87e.
Import Qz8c5 Qz910.
Import Qz9ed Qz40a Qz9e5 Qz2f5 Qz99a.
Local Opaque guestAst guest_table evaluate.
Theorem indexed_key_allocation_floor {F}(start st before:state 64 F) handle (hdr:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body st ->
has_word st(strlit "m")handle ->
allocated_through(w2n hdr)(globals st) ->child_run setter_body st setter_root_site before ->
allocated_through(w2n hdr)(globals before).
Proof.
intros M B Site Hm (hp & Hp & Floor & Bound) Edge.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:has_word entry(strlit "m")handle) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_key_encoding entry z hp n val C Hp Lim En Fit Exec)as(hashed & Room & Ret & _).
destruct Ret as(_ & Next & Cap & _).
eexists;split;[exact Next|split;[|exact Cap]].
change(w2n hdr<=w2n(heap_next hp(n2w(2*key_words hashed n))));lia.
Qed.
End Qza44.

Module Qza45.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d2.
Import Qz8d3.

Import Qz8d6.
Import Qz911 Qz910 Qz915 Qz91c.
Import Qza3f Qza43 Qz9ed Qz40a Qza44 Qz88b Qz8c5 Qz87f Qz8d1 Qz8c9 Qz2ff Qz49 Qz191 Qz2a0 Qz89e.
Lemma empty_root_arm_table {F}(start s t:state 64 F) hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_update_arm s ->
has_word s(strlit "root")(n2w 0) ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(setter_update_arm,s)=(None,t) ->exists r,has_word t(strlit "root")r /\sponge_block_table t hdr.
Proof.
intros M B Site Root Credit Table E.
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g) in * end.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate E.
assert(Parent:reached Qz1d.entry_call start(If guard setter_delete insert_set_call)s) by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard setter_delete insert_set_call s w G)) as At.
destruct(negb _) eqn:Side.
- destruct(indexed_delete_zero_table s t hdr (path_mapped _ _ _ _ M At) Root Table E)as(Keep & Key);exists(n2w 0);auto.
- exact(root_insert_call_table start s t hdr M B At Root Credit Table E).
Qed.
End Qza45.

Module Qza46.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import Qz88f.
Theorem mpt_initializer_hash_before_index {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists out dst,FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n out+40<=w2n dst.
Proof.
intros C H Hi E;rewrite mpt_init_phrases in E.
pose proof(returned_allocation_prefix mpt_first_allocations _ s t hp ret eq_refl C H Hi E) as Prefix.
destruct(allocation_result mpt_first_allocations hp(globals s)) as[out gs].
destruct Prefix as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(returning_sequence mpt_hash_allocation _ u t ret eq_refl Tail) as(b & Alloc & Next).
destruct(allocate_global_layout u b _ 40 out Cu Ptr Upper eq_refl Alloc) as(Room & High & Al & Gb).
set(after_hash:=heap_next out(n2w 40)) in *.
assert(Hb:heap_ptr_at b after_hash) by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu) as Cb.
destruct(returning_sequence mpt_key_allocation _ b t ret eq_refl Next) as(z & Key & End).
destruct(allocate_global_layout b z _ 16 after_hash Cb Hb High eq_refl Key) as(Room2 & High2 & Al2 & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key) Cb) as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->FLOOKUP(globals t)k=FLOOKUP(globals z)k).
{ intros k Q;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Q z t _ Cz End). }
exists out,after_hash;split;[rewrite(G _ eq_refl),Gz,Gb,!FLOOKUP_UPDATE;reflexivity|split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|exact Room]].
Qed.
End Qza46.

Module Qza47.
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
Import alignment.
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza.
Import Qz891 Qz88b Qz436 Qz400.
Import Qz78e Qz89f Qz317 Qz31b.
Import Qz8c3.
Import Qz8c4 Qza46 Qz1a2 Qz23b.
Theorem after_startup_index_hash_order {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->index_workspace_site p=true ->reached Qz1d.entry_call start p u ->
exists out key,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_index_workspace first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_index_workspace sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_index_workspace sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_index_workspace mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_index_workspace mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & rt & v & fin & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn L)as ->.
destruct(mpt_initializer_hash_before_index (set_locals ls(dec_clock d)) fin hp v (proj1 Md) Ptr Hi Run)as(out & key & Hash & Key & Low).
destruct mpt_scratch_checks as(Ch & Sh & _);destruct mpt_index_checks as(Ck & Sk & _).
exists out,key;split;[rewrite(proj2(reached_keeps_key _ _ Ch _ _ _ _ (proj1 Me) Sh T5));exact Hash|split;[rewrite(proj2(reached_keeps_key _ _ Ck _ _ _ _ (proj1 Me) Sk T5));exact Key|exact Low]].
Qed.
End Qza47.

Module Qza48.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qza22 Qza47.
Definition hash_before_block {F}(s:state 64 F):=exists out bs,
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs.
Local Opaque guestAst guest_table evaluate.
Theorem indexed_setter_hash_order input ctxt s0 k row st i:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start trie_row row ->has_word row(strlit "i")i ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->hash_before_block st.
Proof.
intros D start Seen Ix (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
assert(M:mapped (set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(after_startup_index_hash_order (set_clock k s0) row trie_row M (declaration_base _ _ _ D) eq_refl Seen)as(out & scratch & Hash & K0 & Range).
pose proof(path_code _ _ (proj1 M) _ _ Seen) as C.
inversion SeqEdge;subst;destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind) as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
destruct(indexed_row_key_below_block input ctxt s0 k row D Seen)as(dst & bs & Key & Bs & Low).
cbn [OPT_MMAP eval] in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord dst;ValWord i]=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(D0:has_word entry(strlit "dst")dst) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")i) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z dst i val C D0 W ltac:(pose proof(w2n_lt bs);lia) Run)as(n & Limit & _ & G & Mem).
rewrite Key in K0;injection K0 as <-.
exists out,bs;change(FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs) /\w2n out+40<=w2n bs);rewrite G;split;[exact Hash|split;[exact Bs|lia]].
Qed.
End Qza48.

Module Qza49.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz8d6 Qz8d1 Qz8d4 Qz8d5.
Import Qz8d7.
Import Qz90e Qz90f Qz90c.
Import alignment.
Import Qz908 Qz909 Qz895 Qz87e.
Import Qz8c5 Qz910.
Import Qz9ed Qz40a Qz9e5 Qz2f5 Qz99a.
Local Opaque guestAst guest_table evaluate.
Import Qza3d Qza48 Qz892 Qz436 Qz894 Qz3fc Qz3fa.
Theorem indexed_any_key_table {F}(start st before:state 64 F) handle hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body st ->
has_word st(strlit "m")handle ->hash_before_block st ->
allocated_through(w2n hdr)(globals st) ->sponge_block_table st hdr ->child_run setter_body st setter_root_site before ->
sponge_block_table before hdr.
Proof.
intros M B Site Hm (out & bs & Hash & Bs & OutSpan) (hp & Hp & Floor & Bound) Table Edge.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Mh:has_word entry(strlit "m")handle) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site)as(Layout & _).
assert(Base:w2n sponge_frontier<=w2n bs).
{ destruct Table as(b & tab & G & _ & Below & _);rewrite Bs in G;injection G as <-;exact Below. }
apply(block_table_storage_frame st _ hdr hdr bs Table (N.le_refl _) Bs).
- assert(Q:keeps_key(strlit "bs")after_init_name (function_body guestFn_mpt_nibble_key)=true)by(vm_compute;reflexivity).
exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (_,entry) C Q _ _ Exec).
- exact(proj1(evaluate_invariants _ _ _ _ Exec)).
- intros a Above Low;set(frame:=word_points_to a(memory st a)).
refine(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out frame C Hp Lim En Fit Layout Hash _ _ _ eq_refl Exec).
+ pose proof(w2n_lt bs);lia.
+ intros x ->;lia.
+ destruct Layout as(_ & _ & _ & _ & StateEnd & PadEnd);unfold hash_permissions;repeat split;intros x -> (Overlap & _);lia.
Qed.
End Qza49.

Module Qza4a.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.

Import Qz8c9.
Import Qz8cb Qz4ca Qz49 Qz2a0 Qz191 Qz8ce Qz313 Qz8c Qz1a2.
Import Qz8d1.
Import Qz8d6 Qz8d7 Qz8d2 Qz8d5 Qz8d4.
Import Qz90e Qz910 Qz908 Qz909.
Definition path_returned_root {F}(s:state 64 F) h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F) h:=exists r,has_word s(strlit "m")h /\has_word s(strlit "root")r /\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F) h ret:path_replacement s h ->evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros(r & H & R & hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Valid & Paths & Keys) E.
destruct(setter_store_trace s t h r ret H R E) as(G & _ & Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _) as[->|Ne];[lia|reflexivity]. }
destruct(frame_high_paths s t(w2n h+16)(w2n hp) kinds live setter_update_tail (Some(panSem.Return ret)) ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys E Away) as(New & High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _) as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);rewrite Cells;destruct(decide _) as[->|];[|reflexivity].
pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as A.
destruct(structural_word_in_block (kinds n)n h ltac:(pose proof(w2n_lt hp);lia) Edge);exfalso;lia.
Qed.


Import Qza49 Qza48 Qza45 Qza44 Qza3f Qz9ed Qz40a.
End Qza4a.

Module Qza4b.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Definition indexed_set_call:=match trie_row with DecCall _ _ _ _ (Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f [Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark trie_row indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz8c8 Qza3e Qza15 Qza3d Qz9ed Qz2ff Qz22 Qz1d Qz40a Qz437 Qz88b Qz8bd.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qza45 Qz9b4 Qz8c Qz313 Qz1a2.
Import Qza4a Qza48 Qza3c Qz90e Qz911 Qz8cb Qz1b Qz60.
Local Opaque guestAst guest_table evaluate.
End Qza4b.

Module Qza4c.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca Qz60.
Import Qza3d Qz8cb Qz9ed.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz465.
Import Qza4b Qza4a Qz911 Qz90e.
Definition table_and_tree {F}(s:state 64 F) hdr h:=indexed_path_graph s h /\sponge_block_table s hdr /\has_word s(strlit "m")h.
End Qza4c.

Module Qza4d.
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
Import Qza01 Qza09 Qza0a Qza0b Qza14 Qz436 Qza02.
Import Qz8c6 Qz8c Qz2a0 Qz29e.
Import Qza15 Qz23b Qz8c8 Qz465.
Definition index_root_tail:=match initialized_index with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Import Qz91d Qza3c Qza4c Qza4a Qz90e Qz8c5.
End Qza4d.

Module Qza4e.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz91e Qzba Qz3e.
Import Qz921 Qz91a Qz923 Qz911.
Lemma stored_delete_arm {F}(s t:state 64 F) h node:
code s=guest_table ->has_word s(strlit "node")node ->path_returned_root s h node ->evaluate(delete_leaf_arm,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl s t None C E) as Obs.
pose proof(returned_path_frame s t h node delete_leaf_arm None Own E (f_equal fst Obs)(f_equal snd Obs)) as Ready.
destruct(leaf_delete_value s t node C N E) as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply pool_returned_root in Ready as(hp & live & ks & Pool & _);apply pool_returned_root;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Import Qz9ed Qz7 Qz46 Qz8d4.
Lemma framed_invalidate_reachable_block_table (track:bool) {F}(s t:state 64 F) hdr h node:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->has_word s(strlit "node")node ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(invalidate_site,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros C (hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Lo & Idx & Above & Sec & Blocks & Graph & [Z|In] & _) Nz N Low Table E;[contradiction|].
destruct(invalidate_call_words s t node C N E)as(G & W).
destruct(invalidate_footprint s t node C N E)as(Loc & Away).
pose proof(proj1 Blocks node In)as Fit;assert(Span:32<=trie_block_bytes(kinds node))by(destruct(kinds node);cbn;lia).
pose proof(w2n_lt hp)as Limit;specialize(Above node In).
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Definition invalidate_reachable_block_table {F} := @framed_invalidate_reachable_block_table true F.
Theorem framed_leaf_delete_row {F}(s t:state 64 F) h node hdr:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
has_word s(strlit "node")node ->has_word s(strlit "top")(n2w 0) ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(erase_step,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\sponge_block_table t hdr /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top Low Table E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Choice).
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Ne:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node (n2w 0) Ne) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(take_false _ _ _ _ G) in Choice.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) Choice) as(val & z & Read & _ & Run & ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1)) by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite <-Tag;destruct(memory s node);reflexivity).
pose proof(node_field_value entry node 0 (n2w 1) val Ne Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
destruct(seq_done _ _ _ _ Rest) as(u & W & Arm).
assert(Nn:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(invalidate_path_result en u h node C Own Nz Nn W) as(Post & Mem & Loc).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Nn).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Arm.
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm) as(r & R & Ready).
pose proof(invalidate_reachable_block_table en u hdr h node C Own Nz Nn Low Table W)as Tu.
pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl u z None Cu Arm)as Obs.
assert(Tz:sponge_block_table z hdr).
{ apply(sponge_block_table_frame u z hdr hdr Tu (N.le_refl _));[rewrite(f_equal snd Obs:globals z=globals u);reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Arm))|intros;rewrite(f_equal fst Obs:memory z=memory u);reflexivity]. }
exists r;split;[apply leave_word;[discriminate|exact R]|split;[exact Tz|split]].
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "go") delete_leaf_arm eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "top") delete_leaf_arm eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End Qza4e.

Module Qza4f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz886 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz86c Qz86f Qz8a4 Qz8a5 Qz5f Qz61 Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz51 Qzf Qz78 Qz18 Qz29f.
Import Qz8a9 Qz8a0 Qz60 Qz387 Qz870 Qz8ab Qz8aa Qz869.
Import Qz8b3 Qz49 Qz3ac.


Import Qz2a5.
Import Qz6d3.
Import Qz727 Qz307 Qz308 Qz304 Qz95 Qz52.
Import Qz8d2.
Import Qz914 Qz8d3.
Import Qz8d6.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8c Qz1a2.
Import Qz912 Qz913 Qz63 Qz2a0.
Import Qz924 Qz911 Qz921 Qz910 Qz915 Qz92d Qz90e Qz916 Qz54c Qz6bc Qz6be Qz909.
Import Qza4e Qz9ed.
Lemma framed_leaf_descent_end {F}(s mid:state 64 F) h node hdr:
code s=guest_table ->w2n hdr<=w2n h ->sponge_block_table s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
exists r,has_word mid(strlit "res")r /\sponge_block_table mid hdr /\eval mid stack_guard=Some(ValWord(n2w 0)).
Proof.
intros C Low Table Own Nz Tag N Run;set(entry:=delete_start s) in *.
assert(Top:has_word entry top_key(n2w 0)) by reflexivity.
assert(Node:has_word(dec_clock entry)(strlit "node")node) by(unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry descent_guard=Some(ValWord(n2w 1))) by reflexivity;rewrite Go in Run;cbn [bool_decide] in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(erase_step,dec_clock entry)) as[[v|]u] eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row) as Ord;destruct v;try contradiction;discriminate Run.
- destruct(framed_leaf_delete_row (dec_clock entry) u h node hdr C Own Nz Tag Node Top Low Table Row) as(r & R & Ready & Off & Stack).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;exists r;split;[exact R|split;[exact Ready|cbn [stack_guard run_guard eval];rewrite Stack;reflexivity]].
Qed.
Theorem framed_leaf_delete_body {F}(s t:state 64 F) h node hdr ret:
code s=guest_table ->w2n hdr<=w2n h ->sponge_block_table s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\sponge_block_table t hdr.
Proof.
intros C Low Table Own Nz Tag Nd E;do 3 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Next & ->);injection Read as <-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s)) as[[o|]u] eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(framed_leaf_descent_end s u h node hdr C Low Table Own Nz Tag Nd D) as(r & Res & Ready & Off).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p)) in E end;cbn [evaluate_body] in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin)) in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res E) as(-> & ->);exists r;auto.
Qed.

Theorem framed_leaf_delete_wrapper {F}(s t:state 64 F) h node hdr ret:code s=guest_table ->w2n hdr<=w2n h ->sponge_block_table s hdr ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\sponge_block_table t hdr.
Proof.
intros C Low Table Own Nz Tag Node E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look) as ->.
apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn [OPT_MMAP eval] in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(framed_leaf_delete_body entry finish h node hdr rv C Low Table Own Nz Tag N Inner) as(r & -> & Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")r) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res Return) as(-> & ->).
exists r;split;[reflexivity|change(sponge_block_table u hdr)].
apply(sponge_block_table_frame done_ u hdr hdr Ready (N.le_refl _));[exact(Globals (strlit "bs") ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
Theorem delete_leaf_table_update {F}(start s t:state 64 F) h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->sponge_block_table t hdr.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;assert(Own:path_returned_root s h node).
{ destruct(encoded_index_buffer s h Forest) as(k & len & _ & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _);rewrite Cell in R;injection R as <-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(framed_leaf_delete_wrapper entry z h node hdr v (path_code _ _ (proj1 M) _ _ Visit) Low Table Own Nz Tag N Run) as(r & -> & Ready).
exact Ready.
Qed.
End Qza4f.

Module Qza50.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.

Import Qz8c9.
Import Qz8cb Qz4ca Qz49 Qz2a0 Qz191 Qz8ce Qz313 Qz8c Qz1a2.
Import Qz8d1.
Import Qz8d6 Qz8d7 Qz8d2 Qz8d5 Qz8d4.
Import Qz90e Qz910 Qz908 Qz909.
Definition path_returned_root {F}(s:state 64 F) h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F) h:=exists r,has_word s(strlit "m")h /\has_word s(strlit "root")r /\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F) h ret:path_replacement s h ->evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros(r & H & R & hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Valid & Paths & Keys) E.
destruct(setter_store_trace s t h r ret H R E) as(G & _ & Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _) as[->|Ne];[lia|reflexivity]. }
destruct(frame_high_paths s t(w2n h+16)(w2n hp) kinds live setter_update_tail (Some(panSem.Return ret)) ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys E Away) as(New & High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _) as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);rewrite Cells;destruct(decide _) as[->|];[|reflexivity].
pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as A.
destruct(structural_word_in_block (kinds n)n h ltac:(pose proof(w2n_lt hp);lia) Edge);exfalso;lia.
Qed.


Import Qza49 Qza48 Qza45 Qza44 Qza3f Qz9ed Qz40a.
Import Qz91d.
Import Qz886 Qz8d3 Qz92e Qz8d4 Qz916 Qz938 Qz910 Qz911 Qz8d2.
Import Qza4f Qza4a Qz931.
End Qza50.

Module Qza51.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz922 Qz4c Qz40c Qz91f.
Import Qz9ed Qz926.
Import Qz8d5.
Theorem split_pool_scratch_frame {F}(s t:state 64 F) h hp live kinds hdr p res:
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(p,s)=(res,t) ->
(forall k,List.In k(List.map strlit ["heap_ptr";"mpt_hash_scratch";"mpt_key_scratch";"bs"]) ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
writes_within(fun a=>w2n hp<=w2n a)(memory s)(memory t) ->
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall key len,split_buffer s h hp live kinds key len ->split_buffer t h hp live kinds key len.
Proof.
intros(out & dst & sec & Ptr & Hash & Idx & Room & Low & KLow & Above & Secure & Blocks & Graph & Paths & High) Table Order E G W.
pose proof(w2n_lt hp)as Lim.
assert(Keep:forall key len,nibble_slice s key len(w2n hp) ->nibble_slice t key len(w2n hp)).
{ intros key len S;apply(frame_key_slice s t p res key len(w2n hp)_ E S W).
intros a Byte Touch;pose proof(nibble_cells_below key len (w2n hp)a (proj1 S) Lim Byte);lia. }
assert(Header:forall n,live n ->path_block(kinds n) ->~(w2n hp<=w2n(n+n2w 32)%w) /\~(w2n hp<=w2n(n+n2w 40)%w)).
{ intros n In Kind;pose proof(proj1 Blocks n In)as Fit;destruct Kind as[K|K];rewrite K in Fit;cbn[trie_block_bytes]in Fit;split;rewrite frame_slot_offset by lia;lia. }
split.
- exists out,dst,sec;rewrite (G(strlit "heap_ptr") ltac:(cbn;tauto)),(G(strlit "mpt_hash_scratch") ltac:(cbn;tauto)),(G(strlit "mpt_key_scratch") ltac:(cbn;tauto)).
split;[exact Ptr|split;[exact Hash|split;[exact Idx|split;[exact Room|split;[exact Low|split;[exact KLow|split;[exact Above|]]]]]]].
split;[rewrite W;[exact Secure|rewrite frame_slot_offset by lia;lia]|split;[exact Blocks|split]].
+ apply(heap_frame (trie_graph_assertion kinds live) _ _ _ W);[|exact Graph].
intros a(n & In & Edge);pose proof(proj1 Blocks n In)as Fit.
destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);lia.
+ split;[|exact(stored_height_frame s t(w2n h+16)live kinds _ W Header High)].
intros n In K;destruct(Paths n In K)as(key & len & P & L & S & Away).
destruct(Header n In K)as(A & B);exists key,len;rewrite(W _ A),(W _ B);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
- split.
+ apply(sponge_block_table_frame s t hdr hdr Table (N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Bound;apply W;lia].
+ intros key len ((S & Away) & Floor);split;[split;[|exact Away]|exact Floor];destruct S as[Z|S];[left;exact Z|right;exact(Keep _ _ S)].
Qed.
End Qza51.

Module Qza52.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz922 Qz4c Qz40c Qz91f.
Import Qz9ed Qz926.
Import Qz8d5.
Import Qz2a5 Qza51 Qz896.
Theorem framed_delete_push {F} ext(s t:state 64 F) h hp live kinds hdr fp sp parent:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n hp<=w2n fp ->w2n fp<=w2n sp ->
has_word s top_key parent ->push_locals s ext ->split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
evaluate(allocating_push ext,s)=(None,t) ->
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
forall key len,split_buffer s h hp live kinds key len ->split_buffer t h hp live kinds key len.
Proof.
intros C Sp Fp Low Order Top Fields Pool Table H E.
pose proof(delete_push_scratch_writes ext s t fp sp parent C Sp Fp Order Top Fields E)as W.
apply(split_pool_scratch_frame s t h hp live kinds hdr _ None Pool Table H E).
- intros k Member;refine(full_globals_sound k _ (preserves_key_sound k 6) _ _ s t _ C E).
destruct Member as[<-|[<-|[<-|[<-|[]]]]];destruct ext;vm_compute;reflexivity.
- intros a Away;apply W;lia.
Qed.
End Qza52.

Module Qza53.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz60f Qza2d Qz8b9 Qz8ba Qza52.
Example ext_arm_push_route:unique_route [declaration_tail;declaration_tail;binding_tail;conditional_no] extension_push_mark ext_delete_arm(allocating_push true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_ext_push_fields {F}(start u:state 64 F) node:code start=guest_table ->
reached Qz1d.entry_call start(allocating_push true)u ->has_word u(strlit "node")node ->push_locals u true.
Proof.
intros C At N;split;[exists node;exact N|].
destruct(recover_route _ _ _ _ _ _ ext_arm_push_route C At)as(s & Site & Path).
destruct Path as(p & a & [= <-] & First & q & b & [= <-] & Second & r & mid & [= <-] & Bind & v & last & [= <-] & Cond & _ & <-).
assert(Cb:code b=guest_table)by(exact(child_code _ _ _ _ (child_code _ _ _ _ (path_code _ _ C _ _ Site) First) Second)).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_extension_route Cb Bind)as(pc & ls & rt & val & z & _ & _ & ->).
apply else_edge in Cond;[|discriminate];destruct Cond as(-> & _).
inversion First;subst;inversion Second;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in destruct(shaped_one v(eq_sym Sh))as(w & ->);clear Sh end.
do 2 eexists;unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
Theorem extension_push_arena_frame {F}(start u z:state 64 F) h hp live kinds hdr node:
mapped start ->guest_arenas u ->
reached Qz1d.entry_call start(allocating_push true)u ->has_word u(strlit "node")node ->
split_path_pool u h hp live kinds ->sponge_block_table u hdr ->w2n hdr<=w2n h ->
evaluate(allocating_push true,u)=(None,z) ->
split_path_pool z h hp live kinds /\sponge_block_table z hdr /\
forall key len,split_buffer u h hp live kinds key len ->split_buffer z h hp live kinds key len.
Proof.
intros M Arenas At N Pool Table Low Run.
destruct Arenas as(base & fp & sp & (Heap & Fp & Sp) & _ & Bound & Floor & Order & _).
pose proof Pool as(out & dst & sec & Hp & _);rewrite Hp in Heap;injection Heap as <-.
destruct(reached_push_top start u true M At)as(parent & Top).
exact(framed_delete_push true u z h hp live kinds hdr fp sp parent (path_code _ _ (proj1 M) _ _ At) Sp Fp ltac:(lia) Order Top (reached_ext_push_fields start u node (proj1 M) At N) Pool Table Low Run).
Qed.
End Qza53.

Module Qza54.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4 Qz8ac Qz30c Qz625.
Import Qz91e Qzba Qz3e.
Import Qz91a Qz923 Qz911.
Import Qza4e Qz935 Qz921 Qz9ed.
Theorem delete_dispatch_pool_table {F}(s t:state 64 F) h hp live kinds hdr node:
code s=guest_table ->has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->follows_route dispatch_path erase_step s kind_dispatch t ->
let tag:=theWord(memory s node) in
has_word t(strlit "k")tag /\has_word t(strlit "go")(n2w 0) /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\
(forall key len,split_buffer s h hp live kinds key len ->split_buffer t h hp live kinds key len) /\
(forall k w,k<>strlit "go" ->k<>strlit "k" ->has_word s k w ->has_word t k w).
Proof.
intros C N Pool In Low Table Path tag.
destruct(dispatch_trace s t node C N Path)as(Nz & _ & Run).
set(pre:=dispatch_locals s tag)in *.
assert(Np:has_word pre(strlit "node")node)by exact N.
assert(Own:path_returned_root pre h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
destruct(invalidate_split_pool pre t h hp live kinds node C Pool In Np Run)as(P & Loc & Key).
pose proof(invalidate_reachable_block_table pre t hdr h node C Own Nz Np Low Table Run)as T.
split;[unfold has_word;rewrite Loc;reflexivity|split;[unfold has_word;rewrite Loc;reflexivity|]].
split;[exact P|split;[exact T|split;[exact Key|]]].
intros k w Ng Nk W;unfold has_word;rewrite Loc;exact(dispatch_word_local s tag k w Nk Ng W).
Qed.
End Qza54.

Module Qza55.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qza54 Qza2d.
Import Qz60.
Theorem normal_delete_row_dispatch {F}{origin:prog 64}(start s t:state 64 F) node:
code start=guest_table ->reached origin start erase_step s ->
has_word s(strlit "node")node ->node<>n2w 0 ->evaluate(erase_step,s)=(None,t) ->
exists u z,reached origin start kind_dispatch u /\
follows_route dispatch_path erase_step s kind_dispatch u /\evaluate(kind_dispatch,u)=(None,z) /\
t=leave_local(set_var(strlit "go")(ValWord(n2w 0))s)z(strlit "k").
Proof.
intros C Site N Nz E;pose proof(path_code _ _ C _ _ Site)as Cs.
destruct(seq_done _ _ _ _ E)as(mid & Reset & Choice).
lazymatch type of Choice with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reset)as Edge1 end.
destruct(assignment_state _ _ _ _ Reset)as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Nd:has_word entry(strlit "node")node)by exact N.
pose proof(branch_guard entry _ node (n2w 0) Nd)as G;destruct(bool_decide(node=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
lazymatch type of Edge1 with child_run _ _ ?q _=>let p:=eval hnf in q in lazymatch p with If ?g ?y ?n=>
pose proof(branch_run g y n entry _ G)as Edge2 end end.
rewrite(take_false _ _ _ _ G)in Choice.
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Site Edge1) Edge2)as Next.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ Next Choice)as(val & fin & Read & Inner & Body & ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory entry(node+n2w 0)%w=Word tag)by(rewrite(proj1 WORD_ADD_0);unfold tag;change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity).
pose proof(node_field_value entry node 0 tag val Nd Cell Read)as ->.
lazymatch type of Body with evaluate(?p,?x)=_=>set(pre:=x)in *;pose proof(dec_run (strlit "k") One _ p entry (ValWord tag) Read eq_refl)as Edge3 end.
destruct(seq_done _ _ _ _ Body)as(x & Reject & Rest);lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ Reject)as Edge4 end.
destruct(reject_hash_normal pre x tag Cs ltac:(reflexivity) Reject)as(_ & ->).
destruct(seq_done _ _ _ _ Rest)as(u & W & Arm);lazymatch type of Arm with evaluate(?q,_)=_=>pose proof(seq_right_run _ q _ _ W)as Edge5 end.
exists u,fin;split;[eapply reached_child;[eapply reached_child;[exact Inner|exact Edge4]|exact Edge5]|].
split;[|split;reflexivity || exact Arm].
unfold dispatch_path;cbn [follows_route].
do 5 (eexists;eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
End Qza55.

Module Qza56.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qza54 Qza2d.
Theorem reached_extension_delete_dispatch {F}{origin:prog 64}(start row s t:state 64 F) h hp live kinds hdr node key level len top:
code start=guest_table ->reached origin start kind_dispatch s ->
follows_route dispatch_path erase_step row kind_dispatch s ->code row=guest_table ->
has_word row(strlit "node")node ->theWord(memory row node)=n2w 2 ->
has_word row(strlit "key")key ->has_word row(strlit "level")level ->has_word row(strlit "klen")len ->has_word row(strlit "top")top ->
split_path_pool row h hp live kinds ->live node ->w2n hdr<=w2n h ->sponge_block_table row hdr ->
evaluate(kind_dispatch,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")top) \/
(exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\push_cursor u top key level len /\evaluate(allocating_push true,u)=(None,z)).
Proof.
intros C At Path Cr Nd Tag K Lv Len Top Pool In Low Table E.
destruct(delete_dispatch_pool_table row s h hp live kinds hdr node Cr Nd Pool In Low Table Path)as(Kind & Off & P & T & _ & Keep).
rewrite Tag in Kind.
pose proof(branch_guard s _ (n2w 2)(n2w 1) Kind)as G1.
pose proof(branch_guard s _ (n2w 2)(n2w 2) Kind)as G2.
let q:=eval hnf in kind_dispatch in lazymatch q with If ?g ?p ?n=>change(evaluate(If g p n,s)=(None,t))in E;
pose proof(reached_child _ _ _ _ _ _ At(branch_run g p n s _ G1))as Next end.
rewrite(take_false _ _ _ _ G1)in E.
lazymatch type of E with evaluate(If ?g ?yes ?no,_)=_=>pose proof(reached_child _ _ _ _ _ _ Next(branch_run g yes no s _ G2))as Arm end.
rewrite(take_true _ _ _ _ G2)in E.
destruct(memory s(node+n2w 32)%w)as[seg]eqn:Seg;destruct(memory s(node+n2w 40)%w)as[sl]eqn:Sl.
change(reached origin start ext_delete_arm s)in Arm.
change(evaluate(ext_delete_arm,s)=(None,t))in E.
destruct(extension_delete_arm_cases start s t h hp live kinds hdr node seg sl key level len top C Arm P T
(Keep (strlit "node") _ ltac:(discriminate) ltac:(discriminate) Nd) Seg Sl
(Keep (strlit "key") _ ltac:(discriminate) ltac:(discriminate) K)(Keep (strlit "level") _ ltac:(discriminate) ltac:(discriminate) Lv)
(Keep (strlit "klen") _ ltac:(discriminate) ltac:(discriminate) Len) (Keep (strlit "top") _ ltac:(discriminate) ltac:(discriminate) Top) E)as[(R & Post & Tab & Loc)|(Fit & u & z & A & Post & Tab & N & Cursor & Run)].
- left;split;[exact R|split;[exact Post|split;[exact Tab|split;apply Loc;[left;reflexivity|exact Off|right;left;reflexivity|exact(Keep (strlit "top") _ ltac:(discriminate) ltac:(discriminate) Top)]]]].
- right;exists u,z;auto 10.
Qed.
End Qza56.

Module Qza57.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qza54 Qza2d.
Import Qza55 Qza56.
Theorem extension_delete_row_cases {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds hdr node key level len top:
code start=guest_table ->reached origin start erase_step s ->
has_word s(strlit "node")node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->has_word s(strlit "top")top ->
split_path_pool s h hp live kinds ->live node ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
evaluate(erase_step,s)=(None,t) ->
(has_word t(strlit "res")node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")top) \/
(exists u z,reached origin start(allocating_push true)u /\
split_path_pool u h hp live kinds /\sponge_block_table u hdr /\has_word u(strlit "node")node /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\push_cursor u top key level len /\evaluate(allocating_push true,u)=(None,z)).
Proof.
intros C At N Nz Tag K Lv Len Top Pool In Low Table E.
pose proof(path_code _ _ C _ _ At)as Cs.
destruct(normal_delete_row_dispatch start s t node C At N Nz E)as(u & z & Site & Path & Run & ->).
destruct(reached_extension_delete_dispatch start s u z h hp live kinds hdr node key level len top C Site Path Cs N Tag K Lv Len Top Pool In Low Table Run)as[(R & P & T & Off & End)|(x & y & Next & P & T & Nx & Fit & Cursor & Push)].
- left;set(pre:=set_var(strlit "go")(ValWord(n2w 0))s).
split;[exact(leave_word pre z (strlit "k")(strlit "res") node ltac:(discriminate) R)|].
split;[exact P|split;[exact T|split;[exact(leave_word pre z (strlit "k")(strlit "go")(n2w 0) ltac:(discriminate) Off)|exact(leave_word pre z (strlit "k")(strlit "top")top ltac:(discriminate) End)]]].
- destruct(dispatch_trace s u node Cs N Path)as(_ & _ & W).
destruct(invalidate_footprint (dispatch_locals s (theWord(memory s node))) u node Cs (dispatch_word_local s _ (strlit "node") node ltac:(discriminate) ltac:(discriminate) N) W)as(_ & Away).
assert(Same:memory u(node+n2w 40)%w=memory s(node+n2w 40)%w).
{ apply Away;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
rewrite Same in Fit;right;exists x,y;auto 10.
Qed.
End Qza57.

Module Qza58.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz886 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz86c Qz86f Qz8a4 Qz8a5 Qz5f Qz61 Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz51 Qzf Qz78 Qz18 Qz29f.
Import Qz8a9 Qz8a0 Qz60 Qz387 Qz870 Qz8ab Qz8aa Qz869.
Import Qz8b3 Qz49 Qz3ac.


Import Qz2a5.
Import Qz6d3.
Import Qz727 Qz307 Qz308 Qz304 Qz95 Qz52.
Import Qz8d2.
Import Qz914 Qz8d3.
Import Qz8d6.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8c Qz1a2.
Import Qz912 Qz913 Qz63 Qz2a0.
Import Qz924 Qz911 Qz921 Qz910 Qz915 Qz92d Qz90e Qz916 Qz54c Qz6bc Qz6be Qz909.
Import Qza4e Qz9ed.
Import Qza2c Qza57.
Definition matched_extension_push {F}{origin:prog 64}(start:state 64 F) h hp live kinds hdr node key level len:=
exists u z,reached origin start(allocating_push true)u /\split_path_pool u h hp live kinds /\
sponge_block_table u hdr /\has_word u(strlit "node")node /\push_cursor u (n2w 0) key level len /\evaluate(allocating_push true,u)=(None,z).
Theorem extension_root_descent {F}{origin:prog 64}(start s mid:state 64 F) h hp live kinds node hdr key level len:
code start=guest_table ->reached origin start(While descent_guard erase_step)(delete_start s) ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
(has_word mid(strlit "res")node /\split_path_pool mid h hp live kinds /\sponge_block_table mid hdr /\eval mid stack_guard=Some(ValWord(n2w 0))) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\matched_extension_push (origin:=origin) start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag N K Lv Len Run;set(entry:=delete_start s)in *.
assert(Top:has_word entry top_key(n2w 0))by reflexivity.
assert(Args:has_word(dec_clock entry)(strlit "node")node /\has_word(dec_clock entry)(strlit "key")key /\has_word(dec_clock entry)(strlit "level")level /\has_word(dec_clock entry)(strlit "klen")len).
{ unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Nd & Ky & Lvl & Ln).
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry descent_guard=Some(ValWord(n2w 1)))by reflexivity;rewrite Go in Run;cbn [bool_decide]in Run.
destruct(clock entry=?0)eqn:B;[discriminate Run|apply N.eqb_neq in B].
destruct(evaluate(erase_step,dec_clock entry))as[[v|]u]eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row)as Ord;destruct v;try contradiction;discriminate Run.
- pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ Go ltac:(discriminate) B))as Site.
destruct(extension_delete_row_cases start (dec_clock entry) u h hp live kinds hdr node key level len (n2w 0) C Site Nd Nz Tag Ky Lvl Ln Top Pool In Low Table Row)as[(R & P & T & Off & Stack)|(x & y & Next & P & T & Nx & Fit & Cursor & Push)].
+ rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;left;split;[exact R|split;[exact P|split;[exact T|cbn[stack_guard run_guard eval];rewrite Stack;reflexivity]]].
+ right;split;[exact Fit|exists x,y;auto 8].
Qed.
End Qza58.

Module Qza59.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz886 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz86c Qz86f Qz8a4 Qz8a5 Qz5f Qz61 Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz51 Qzf Qz78 Qz18 Qz29f.
Import Qz8a9 Qz8a0 Qz60 Qz387 Qz870 Qz8ab Qz8aa Qz869.
Import Qz8b3 Qz49 Qz3ac.


Import Qz2a5.
Import Qz6d3.
Import Qz727 Qz307 Qz308 Qz304 Qz95 Qz52.
Import Qz8d2.
Import Qz914 Qz8d3.
Import Qz8d6.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8c Qz1a2.
Import Qz912 Qz913 Qz63 Qz2a0.
Import Qz924 Qz911 Qz921 Qz910 Qz915 Qz92d Qz90e Qz916 Qz54c Qz6bc Qz6be Qz909.
Import Qza4e Qz9ed.
Import Qza57.
Import Qz82e Qza58.
Theorem extension_root_delete_body {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds node hdr key level len ret:
code start=guest_table ->reached origin start(function_body guestFn__mpt_delete_node_body)s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\split_path_pool t h hp live kinds /\sponge_block_table t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\matched_extension_push (origin:=origin) start h hp live kinds hdr node key level len).
Proof.
intros C At Low Table Pool In Nz Tag Nd K Lv Len E.
do 3 (let val:=fresh "v" in let fin:=fresh "after" in let Inner:=fresh "Inner" in let Tail:=fresh "Tail" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(val & fin & Read & _ & Inner & Tail & ->);injection Read as <-;clear At E;rename Inner into At;rename Tail into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin))in E end.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Visit.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s))as[[o|]u]eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(extension_root_descent start s u h hp live kinds node hdr key level len C Visit Low Table Pool In Nz Tag Nd K Lv Len D)as[(Res & P & T & Off)|Push];[|right;exact Push].
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p))in E end;cbn [evaluate_body]in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin))in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))node ret Res E)as(-> & ->);left;auto.
Qed.
End Qza59.

Module Qza5a.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz886 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz86c Qz86f Qz8a4 Qz8a5 Qz5f Qz61 Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz51 Qzf Qz78 Qz18 Qz29f.
Import Qz8a9 Qz8a0 Qz60 Qz387 Qz870 Qz8ab Qz8aa Qz869.
Import Qz8b3 Qz49 Qz3ac.


Import Qz2a5.
Import Qz6d3.
Import Qz727 Qz307 Qz308 Qz304 Qz95 Qz52.
Import Qz8d2.
Import Qz914 Qz8d3.
Import Qz8d6.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8c Qz1a2.
Import Qz912 Qz913 Qz63 Qz2a0.
Import Qz924 Qz911 Qz921 Qz910 Qz915 Qz92d Qz90e Qz916 Qz54c Qz6bc Qz6be Qz909.
Import Qza4e Qz9ed.
Import Qz778 Qz82e Qza59 Qza58.
Lemma handled_call_clock {F} kind f args (s t:state 64 F):
evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[p [ls sh]]|];[rewrite Z in E|];discriminate.
Qed.
Theorem extension_root_delete_wrapper {F}{origin:prog 64}(start s t:state 64 F) h hp live kinds node hdr key level len ret:
code start=guest_table ->reached origin start delete_wrapper s ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->
theWord(memory s node)=n2w 2 ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord node /\path_returned_root t h node /\sponge_block_table t hdr) \/
(w2n(theWord(memory s(node+n2w 40)%w))<=w2n(len-level)%w /\matched_extension_push (origin:=origin) start h hp live kinds hdr node key level len).
Proof.
intros Cstart At Low Table Pool In Nz Tag Node K Lv Len E;pose proof(path_code _ _ Cstart _ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & _ & Mark & _ & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look)as ->;apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Tail)as(v & fin & Read & _ & Next & Body & ->);injection Read as <-;clear Tail Site;rename Body into Tail;rename Next into Site).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run a b caller))as BodySite;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Visit:reached origin start body(set_locals pars(dec_clock caller))).
{ eapply reached_child;[exact BodySite|apply called_run with(rt:=sh);exists values;split;[exact A|split;[exact L|exact(handled_call_clock _ _ _ caller _ Try)]]]. }
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:has_word caller(strlit "key")key /\has_word caller(strlit "klen")len /\has_word caller(strlit "level")level).
{ unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Kc & Lc & Vc).
cbn[OPT_MMAP eval]in A;rewrite Nd,Kc,Lc,Vc in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:has_word entry(strlit "key")key /\has_word entry(strlit "level")level /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Key as(Ky & Lvl & Ln).
destruct(extension_root_delete_body start entry finish h hp live kinds node hdr key level len rv Cstart Visit Low Table Pool In Nz Tag N Ky Lvl Ln Inner)as[(-> & P & Ready)|Push];[|right;exact Push].
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")node) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))node ret Res Return) as(-> & ->).
left;split;[reflexivity|split].
- change(path_returned_root u h node);pose proof(evaluate_invariants _ _ _ _ Release)as(Dom & _ & Endian & _).
assert(Own:path_returned_root done_ h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj P(or_intror In))).
unfold path_returned_root,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Dom,Endian,Memory,(Globals (strlit "heap_ptr") ltac:(discriminate)),(Globals (strlit "mpt_hash_scratch") ltac:(discriminate)),(Globals (strlit "mpt_key_scratch") ltac:(discriminate));exact Own.
- change(sponge_block_table u hdr).
apply(sponge_block_table_frame done_ u hdr hdr Ready (N.le_refl _));[exact(Globals (strlit "bs") ltac:(discriminate))|exact(proj1(evaluate_invariants _ _ _ _ Release))|intros;rewrite Memory;reflexivity].
Qed.
End Qza5a.

Module Qza5b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz886 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz86c Qz86f Qz8a4 Qz8a5 Qz5f Qz61 Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8a7 Qz4d Qz51 Qzf Qz78 Qz18 Qz29f.
Import Qz8a9 Qz8a0 Qz60 Qz387 Qz870 Qz8ab Qz8aa Qz869.
Import Qz8b3 Qz49 Qz3ac.


Import Qz2a5.
Import Qz6d3.
Import Qz727 Qz307 Qz308 Qz304 Qz95 Qz52.
Import Qz8d2.
Import Qz914 Qz8d3.
Import Qz8d6.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8c Qz1a2.
Import Qz912 Qz913 Qz63 Qz2a0.
Import Qz924 Qz911 Qz921 Qz910 Qz915 Qz92d Qz90e Qz916 Qz54c Qz6bc Qz6be Qz909.
Import Qza4e Qz9ed.
Import Qz8d4 Qza5a Qza58 Qz92e.
Definition indexed_extension_push {F}(s:state 64 F) h hdr node:=
exists key len hp live kinds,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len /\live node /\kinds node=extension_block /\matched_extension_push (origin:=setter_delete) s h hp live kinds hdr node key (n2w 0) len.
Theorem delete_extension_setter_cases {F}(start s t:state 64 F) h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->(path_replacement t h /\sponge_block_table t hdr) \/indexed_extension_push s h hdr node.
Proof.
intros M B At H Old Forest Cell Nz Tag Low Table E;
destruct(encoded_index_buffer s h Forest)as(key & len & Pair & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & GLo & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _).
rewrite Cell in R;injection R as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Pool:split_path_pool s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached setter_delete s pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact(reached_root _ _)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
cbn [OPT_MMAP eval]in Args;rewrite Old,Pair in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:has_word entry(strlit "key")key /\has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "klen")len).
{ unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Keys as(Ky & Lv & Ln).
destruct(extension_root_delete_wrapper s entry z h hp live kinds node hdr key (n2w 0) len v (path_code _ _ (proj1 M) _ _ At) Visit Low Table Pool In Nz Tag N Ky Lv Ln Run)as[(-> & Ready & T)|(Fit & Push)].
- left;split;[|exact T];eapply(path_result_at_writeback _ h node);[| |exact Ready];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
- assert(Kind:kinds node=extension_block)by(pose proof(proj1(Graph node In))as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
right;exists key,len,hp,live,kinds;replace(len-n2w 0)%w with len in Fit by word_ring;auto 8.
Qed.
End Qza5b.

Module Qza5c.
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
Import Qz62d.
Import Qz858 Qz628.
Import Qz39b Qz9a.
Import extra.

Import Qz86a Qz37d.
Import Qz86b Qz4a.
Import Qz895 Qz87c.
Import Qz896 Qz64.
Definition extension_record_words (q parent node seg len:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(delete_ext_writes parent node seg len) /\a=(q+n2w i)%w;
holds:=fun m=>forall i w,List.In(i,w)(delete_ext_writes parent node seg len) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem allocated_extension_record_words {F}(s t:state 64 F) fp sp parent node seg len:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")len ->
evaluate(allocating_push true,s)=(None,t) ->exists q,
has_word t top_key q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\w2n q+40<=w2n sp /\holds(extension_record_words q parent node seg len)(memory t).
Proof.
intros C Sp Fp Range Top N S L E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 40)sp) in *;specialize(Room Range);change(w2n q+40<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(strlit "fr")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr"=k)in Eq;congruence|exact W]. }
destruct(ext_push_effect entry u q parent node seg len Q (Other top_key parent ltac:(discriminate) Top) (Other (strlit "node") node ltac:(discriminate) N) (Other (strlit "seg") seg ltac:(discriminate) S) (Other (strlit "sl") len ltac:(discriminate) L) Fill)as(G & New & Par & Stores).
exists q;split;[apply leave_word;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;rewrite read_written_offset;try reflexivity;repeat constructor.
Qed.
End Qza5c.

Module Qza5d.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Definition installed_extension_record {F}(u z:state 64 F) (hp node:word 64):=exists parent q sp seg sl,
has_word u top_key parent /\has_word u(strlit "seg")seg /\has_word u(strlit "sl")sl /\
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\has_word z top_key q /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q) /\w2n hp<=w2n q /\w2n q+40<=w2n sp /\
holds(extension_record_words q parent node seg sl)(memory z) /\
(forall lvl,has_word u(strlit "level")lvl ->has_word z(strlit "level")(lvl+sl)%w).
Definition indexed_extension_child {F}(s:state 64 F) h hdr node:=
exists key len hp live kinds u z child,
FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n(theWord(memory s(node+n2w 40)%w))<=w2n len /\
reached setter_delete s(allocating_push true)u /\evaluate(allocating_push true,u)=(None,z) /\
has_word u(strlit "node")node /\live node /\kinds node=extension_block /\
child=theWord(memory u(node+n2w 48)%w) /\has_word z(strlit "node")child /\live_child live child /\
split_path_pool z h hp live kinds /\sponge_block_table z hdr /\
(forall k l,split_buffer u h hp live kinds k l ->split_buffer z h hp live kinds k l) /\installed_extension_record u z hp node /\push_cursor u (n2w 0) key (n2w 0) len.
Theorem timed_indexed_extension_child {F}(start s t:state 64 F) h hdr node lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start setter_delete s ->w2n hdr<=w2n h ->
evaluate(setter_delete,s)=(None,t) ->lower<=clock t ->indexed_extension_push s h hdr node ->indexed_extension_child s h hdr node.
Proof.
intros M B Prior Saved Site Low E End (k & l & hp & live & kinds & Pair & Fit & In & Kind & u & z & At & Pool & Table & N & Cursor & Run).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Reach.
pose proof(reached_exit_clock _ _ _ _ At)as Bound;rewrite E in Bound;cbn [snd]in Bound.
pose proof(delete_push_arena_observer start u (allocating_push true) lower M B Prior Saved eq_refl Reach ltac:(lia))as Arenas.
destruct(extension_push_arena_frame start u z h hp live kinds hdr node M Arenas Reach N Pool Table Low Run)as(Post & T & Keep).
destruct Arenas as(base & fp & sp & (Heap & Fp & Sp) & _ & BoundHP & Floor & Order & _).
destruct Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _);rewrite Hp in Heap;injection Heap as <-.
destruct(reached_push_top start u true M Reach)as(parent & Top).
destruct(reached_ext_push_fields start u node (proj1 M) Reach N)as(_ & seg & sl & S & L).
pose proof(proj1 Blocks node In)as Room;rewrite Kind in Room;cbn [trie_block_bytes]in Room.
pose proof(allocated_ext_selects_child u z node seg sl parent sp fp (path_code _ _ (proj1 M) _ _ Reach) Sp Fp Order Top N S L ltac:(lia) Run)as Child.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge.
destruct(allocated_extension_record_words u z fp sp parent node seg sl (path_code _ _ (proj1 M) _ _ Reach) Sp Fp Order Top N S L Run)as(q & TopZ & Gz & Lo & Hi & Words).
assert(Rec:installed_extension_record u z hp node).
{ exists parent,q,sp,seg,sl;split;[exact Top|split;[exact S|split;[exact L|split;[exact Sp|split;[exact TopZ|]]]]].
split;[rewrite Gz,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Hi|split;[exact Words|]]]].
intros lvl Lev;exact(ext_push_level u z lvl sl Lev L Run). }
exists k,l,hp,live,kinds,u,z,(theWord(memory u(node+n2w 48)%w)).
repeat first[assumption|reflexivity|split].
Qed.
Theorem timed_extension_delete_setter {F}(start s t:state 64 F) h hdr node lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start setter_delete s ->has_word s(strlit "m")h ->has_word s(strlit "root")node ->
encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 2 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(setter_delete,s)=(None,t) ->lower<=clock t ->
(path_replacement t h /\sponge_block_table t hdr) \/indexed_extension_child s h hdr node.
Proof.
intros M B Prior Saved At H R Forest Cell Nz Tag Low Table E Time.
destruct(delete_extension_setter_cases start s t h node hdr M B At H R Forest Cell Nz Tag Low Table E)as[Done|Push];[left;exact Done|].
right;exact(timed_indexed_extension_child start s t h hdr node lower M B Prior Saved At Low E Time Push).
Qed.
End Qza5d.

Module Qza5e.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz8d4 Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qz8d5 Qz96 Qz63 Qz3c.
Import Qz8da Qz8d9.
Import Qz911 Qz922.
Import Qz9ed Qz932.
Theorem framed_matched_leaf_table (track:bool) {F}(s t:state 64 F) hdr h n ptr len ret:
code s=guest_table ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\path_returned_root t h n /\(index_table_frame track) t hdr.
Proof.
intros C Own Nz Tag Nd P L Low Table E.
destruct(matched_leaf_path_root s t h n ptr len ret C Own Nz Tag Nd P L E)as(R & After).
split;[exact R|split;[exact After|]].
destruct Own as(hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Lo & Idx & Above & Sec & Blocks & Graph & [Z|In] & _);[contradiction|].
pose proof(proj1(Graph n In))as T;rewrite Tag in T.
assert(K:kinds n=leaf_block)by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
specialize(Above n In);pose proof(w2n_lt hp)as Limit.
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E)as(_ & G & Away).
apply((transport_index_table_frame track) s t hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|].
intros a _ Bound;apply Away;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
End Qza5e.

Module Qza5f.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Theorem framed_leaf_path_prefix_table (track:bool) {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start leaf_split_prefix s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL Low Table E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(path_code _ _ (proj1 M) _ _ At) as C;rewrite C in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Run) as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Qz30a.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
destruct(split_read_frame s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE) as(P & K).
assert(Tz:(index_table_frame track) after hdr).
{ apply((transport_index_table_frame track) s after hdr hdr Table (N.le_refl _));[change(FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite(f_equal snd Obs:globals z=globals s);reflexivity|exact D|intros a _ _;change(memory z a=memory s a);rewrite(f_equal fst Obs:memory z=memory s);reflexivity]. }
apply((framed_leaf_split_binding_table track) start after u h hp live kinds ek el rk rl pl ptr size ret hdr M B Site (P Pool)(K _ _ Old)(K _ _ Incoming));try assumption.
all:unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qza5f.

Module Qza60.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9 Qz40c.
Import Qza5e Qza5f Qz9ed.
Theorem framed_insert_stored_leaf_table (track:bool) {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn__insert_into_leaf)s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds rk rl ->has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL Low Table E.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & Paths & High).
pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w) as[ek] eqn:K;destruct(memory s(node+n2w 40)%w) as[el] eqn:L.
assert(Path:path_block(kinds node)) by(left;exact Kind).
assert(Old:split_buffer s h hp live kinds ek el) by(split;[eapply stored_graph_key;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v & u & A & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 ek v N K A) as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v & z & A2 & _ & Site & Run & ->).
pose proof(node_field_value a node 40 el v Na L A2) as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ls:has_word en(strlit "node")node /\has_word en(strlit "ek")ek /\has_word en(strlit "el")el /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & P & Ln).
change(evaluate(Seq leaf_probe leaf_split_prefix,en)=(Some(panSem.Return ret),z)) in Run.
change(reached Qz1d.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(leaf_probe,en)) as[[r|]mid] eqn:Probe.
- injection Run as -> <-;assert(Own:path_returned_root en h node) by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
exact(proj2(proj2((framed_matched_leaf_table track) en mid hdr h node ptr size ret C Own Nz Tag Nd P Ln Low Table Probe))).
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
destruct(split_read_frame en mid h hp live kinds Mem G D BE) as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
assert(Tm:(index_table_frame track) mid hdr).
{ apply((transport_index_table_frame track) en mid hdr hdr Table (N.le_refl _));[rewrite G;reflexivity|exact D|intros addr _ _;rewrite Mem;reflexivity]. }
apply((framed_leaf_path_prefix_table track) start mid z h hp live kinds ek el rk rl ptr size ret hdr M B Next (PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming));try assumption.
all:unfold has_word;rewrite Loc;assumption.
Qed.
End Qza60.

Module Qza61.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9 Qz40c.
Import Qz934 Qz923 Qz6d3 Qzca Qz307 Qz8ac Qz30c Qz922.
Import Qza60 Qza4e Qz9ed Qz935.
Lemma framed_assign_stored_leaf_table (track:bool) {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size hdr:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(call,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL Low Table E.
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & L & Run & ->).
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply assigned_call_clock;exact E]]]. }
unfold args in Args;cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "node"))) with(FLOOKUP(locals s)(strlit "node")) in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(function_body guestFn__insert_into_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Params:has_word en(strlit "node")node /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd & K & Ln & P & Sz).
exact((framed_insert_stored_leaf_table track) start en z h hp live kinds node rk rl ptr size v hdr M B Site Pool In Kind Nz Buf Nd K Ln P Sz Low Table Run).
Qed.


Theorem framed_stored_leaf_dispatch_table (track:bool) {F}(start s t:state 64 F) h hp live kinds node key len level ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->evaluate(insert_choice,s)=(None,t) ->(index_table_frame track) t hdr.
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Low Table E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 1) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((framed_invalidate_reachable_block_table track) en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test)) as Call.
assert(Args:leaf_row_keys u key len level ptr size).
{ unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk & Ul & Ue & Uv & Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
exact((framed_assign_stored_leaf_table track) start u z h hp live kinds node (strlit "r") _ _ _ _ _ _ ptr size hdr M B Call Post In Kind Nz Nu (KeepBuf _ _ Buf) X Y Uv Uvl Low Tu Choice).
Qed.
Definition stored_leaf_dispatch_table {F} := @framed_stored_leaf_dispatch_table true F.
End Qza61.

Module Qza62.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9 Qz40c.
Import Qz934 Qz923 Qz6d3 Qzca Qz8ac Qz30c Qz922.
Import Qz935 Qz91a Qz314 Qz465 Qz3af Qz49 Qz3ac.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d6.
Import Qz8f4.
Import Qza61 Qz9ed Qza41.
Theorem stored_leaf_root_row_table {F}(start s t:state 64 F) h hp live kinds node key len level ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start insert_row s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->table_null_row_result t hdr.
Proof.
intros M B At N Sl Pool In Kind Nz Buf (K & L & Lv & V & VL) Low Table E.
unfold insert_row,outer_step in At,E;cbn [first_loop function_body guestFn__mpt_insert_node body] in At,E.
do 4 (let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & u & _ & Next & Body & ->);clear At E;rename Next into At;rename Body into E).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(vr & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Params:has_word en(strlit "node")node /\has_word en(strlit "slot")(n2w 0) /\leaf_row_keys en key len level ptr size).
{ unfold en,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd & Slot & Keys).
pose proof(stored_leaf_dispatch_table start en last h hp live kinds node key len level ptr size hdr M B ChoSite Pool In Kind Nz Nd Buf Keys Low Table Choice)as Tab.
destruct(stored_leaf_dispatch start en last h hp live kinds node key len level ptr size M B ChoSite Pool In Kind Nz Nd Buf Keys Choice) as(r & R & Ready & Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
destruct(table_null_relink last _ hdr r ltac:(rewrite Code;exact(path_code _ _ (proj1 M) _ _ ChoSite)) (Keep (strlit "slot") (n2w 0) ltac:(discriminate) ltac:(discriminate) Slot) R Tab (Keep (strlit "go") (n2w 0) ltac:(discriminate) ltac:(discriminate) eq_refl) Tail) as(root & Res & Post & Off).
exists root;split;[repeat apply leave_word;try discriminate;exact Res|split;[exact Post|unfold inactive in *;repeat apply leave_word;try discriminate;exact Off]].
Qed.
End Qza62.

Module Qza63.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4.
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9 Qz40c.
Import Qz934 Qz923 Qz6d3 Qzca Qz8ac Qz30c Qz922.
Import Qz935 Qz91a.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz314 Qz465 Qz3af Qz49 Qz3ac.
Import Qz8d6.
Import Qz8f4.
Import Qz936.
Import Qza62 Qza41 Qz9ed.
Lemma one_stored_leaf_table_row {F}(start s t:state 64 F) h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(While descent_guard insert_row,s)=(None,t) ->table_null_row_result t hdr.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys Low Table E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz1d.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(stored_leaf_root_row_table start (dec_clock s) u h hp live kinds node key len level ptr size hdr M B Site Nd Slot Pool In Kind Nz Buf Keys Low Table Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem stored_leaf_root_insertion_table {F}(start s t:state 64 F) h hp live kinds node key len level ptr size ret hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
sponge_block_table t hdr.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Low Table Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:leaf_row_keys entry key len level ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(one_stored_leaf_table_row start entry u h hp live kinds node key len level ptr size hdr M B Site N ltac:(reflexivity) ltac:(reflexivity) Pool In Kind Nz Buf Args Low Table Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exact Ready.
Qed.
End Qza63.

Module Qza64.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4.
Import Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c.
Import Qz92d Qz8da Qz932 Qz82e Qz933 Qz8d9 Qz40c.
Import Qz934 Qz923 Qz8ac Qz30c Qz922.
Import Qz935 Qz91a Qz314 Qz465 Qz3af Qz49 Qz3ac.
Import Qz2a5 Qz8a1.
Import Qz6d3 Qzca.
Import Qz727 Qz307 Qz308 Qz61 Qz304 Qz78 Qz18 Qz95 Qz60 Qz51 Qz52.
Import Qz8d2.
Import Qz8d3 Qz8d6.
Import Qz916 Qz910 Qz919 Qz91b.
Import Qz937 Qz91c Qz915 Qz911.
Import Qza63 Qz9ed.
Theorem insert_leaf_table_update {F}(start s t:state 64 F) h node hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->
evaluate(insert_set_call,s)=(None,t) ->sponge_block_table t hdr.
Proof.
intros M B At H Old Own Cell Nz Tag Floor Table E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & hp & out & dst & root & sec & live & kinds & Layout & Data & Upper).
destruct Layout as(Ptr & Hash & Idx & Room & Low & KLow & Above & (Root & Secure) & Blocks & Graph & Valid & Paths & High).
rewrite Cell in Root;injection Root as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=leaf_block) by(pose proof(proj1(Graph node In)) as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
assert(Pool:split_path_pool s h hp live kinds) by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:split_buffer s h hp live kinds key len) by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[p|],(FLOOKUP(locals s)(strlit "vlen")) as[l|];try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn [List.map] in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H | H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
destruct(shaped_one p ltac:(congruence)) as(ptr & ->);destruct(shaped_one l ltac:(congruence)) as(size & ->).
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:leaf_row_keys entry key len (n2w 0) ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:split_buffer entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w) by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
exact(stored_leaf_root_insertion_table start entry z h hp live kinds node key len (n2w 0) ptr size v hdr M B Visit N Pool In Kind Nz Buf0 Keys Floor Table Run).
Qed.
End Qza64.

Module Qza65.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.

Import Qz8c9.
Import Qz8cb Qz4ca Qz49 Qz2a0 Qz191 Qz8ce Qz313 Qz8c Qz1a2.
Import Qz8d1.
Import Qz8d6 Qz8d7 Qz8d5.
Import Qz90e Qz908 Qz909.
Import Qza49 Qza48 Qza45 Qza44 Qza3f Qz9ed Qz40a.
Import Qz91d.
Import Qz886 Qz8d3 Qz92e Qz8d4 Qz916 Qz938 Qz910 Qz911 Qz8d2.
Import Qza4f Qza4a Qz931.
Import Qza50 Qza5d Qza64 Qz60f.
Definition timed_internal_updates {F}(start:state 64 F) h hdr lower:=forall del s t old,
let p:=if del:bool then setter_delete else insert_set_call in
reached Qz1d.entry_call start p s ->has_word s(strlit "m")h ->has_word s(strlit "root")old ->
old<>n2w 0 ->memory s h=Word old ->encoded_index_paths s h ->
((theWord(memory s old)=n2w 2 /\(del=false \/indexed_extension_child s h hdr old)) \/theWord(memory s old)=n2w 3) ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->evaluate(p,s)=(None,t) ->lower<=clock t ->
path_replacement t h /\sponge_block_table t hdr.
Theorem timed_indexed_update_arm {F}(start s t:state 64 F) h hdr old lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
timed_internal_updates start h hdr lower ->
reached Qz1d.entry_call start setter_update_arm s ->has_word s(strlit "m")h ->has_word s(strlit "root")old ->
memory s h=Word old ->encoded_index_paths s h ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
evaluate(setter_update_arm,s)=(None,t) ->lower<=clock t ->path_replacement t h /\sponge_block_table t hdr.
Proof.
intros M B Low Prior Saved Remaining Site H Root Cell Forest Floor Table E Time.
destruct(decide(old=n2w 0))as[->|Nz].
{ split;[exact(empty_path_arm start s t h M B Site H Root Forest E)|].
destruct(empty_root_arm_table start s t hdr M B Site Root Floor Table E)as(r & R & T);exact T. }
assert(Cases:forall del,reached Qz1d.entry_call start(if del:bool then setter_delete else insert_set_call)s ->
evaluate((if del then setter_delete else insert_set_call),s)=(None,t) ->path_replacement t h /\sponge_block_table t hdr).
{ intros del At Run;destruct(decide(theWord(memory s old)=n2w 1))as[Leaf|Other].
- destruct del;split.
+ exact(path_delete_leaf_update start s t h old M B At H Root Forest Cell Nz Leaf Run).
+ exact(delete_leaf_table_update start s t h old hdr M B At H Root Forest Cell Nz Leaf Low Table Run).
+ exact(path_insert_leaf_update start s t h old M B At H Root Forest Cell Nz Leaf Run).
+ exact(insert_leaf_table_update start s t h old hdr M B At H Root Forest Cell Nz Leaf Low Table Run).
- assert(Internal:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ assert(NH:theWord(memory s old)<>n2w 0)by(destruct del;[exact(normal_delete_setter_tag start s t old M B At Root Nz Run)|exact(normal_insert_setter_tag start s t old M B At Root Nz Run)]).
destruct(encoded_index_buffer s h Forest)as(key & len & _ & hp & out & dst & root & sec & live & kinds & (_ & _ & _ & _ & _ & _ & _ & (R & _) & _ & Tags & Valid & _) & _).
rewrite Cell in R;injection R as <-;destruct Valid as[Zero|In];[contradiction|].
pose proof(proj1(Tags old In))as K;destruct(kinds old);[exfalso;apply NH|exfalso;apply Other|left|right];exact K. }
destruct Internal as[Ext|Br].
+ destruct del.
* destruct(timed_extension_delete_setter start s t h hdr old lower M B Prior Saved At H Root Forest Cell Nz Ext Low Table Run Time)as[Done|Push];[exact Done|].
exact(Remaining true s t old At H Root Nz Cell Forest (or_introl(conj Ext(or_intror Push))) Floor Table Run Time).
* exact(Remaining false s t old At H Root Nz Cell Forest (or_introl(conj Ext(or_introl eq_refl))) Floor Table Run Time).
+ exact(Remaining del s t old At H Root Nz Cell Forest (or_intror Br) Floor Table Run Time). }
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g)in * end.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate E.
assert(Parent:reached Qz1d.entry_call start(If guard setter_delete insert_set_call)s)by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard setter_delete insert_set_call s w G))as At.
destruct(negb _)eqn:Side;[exact(Cases true At E)|exact(Cases false At E)].
Qed.
End Qza65.

Module Qza66.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.

Import Qz8c9.
Import Qz8cb Qz4ca Qz49 Qz2a0 Qz191 Qz8ce Qz313 Qz8c Qz1a2.
Import Qz8d1.
Import Qz8d6 Qz8d7 Qz8d2 Qz8d5 Qz8d4.
Import Qz90e Qz910 Qz908 Qz909.

Import Qza49 Qza48 Qza45 Qza44 Qza3f Qz9ed Qz40a.
Import Qza4a Qza65 Qz60f.
Theorem timed_published_setter {F}(start s t:state 64 F) h hdr ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start setter_body s ->
has_word s(strlit "m")h ->indexed_path_graph s h ->w2n hdr<=w2n h ->hash_before_block s ->
sponge_block_table s hdr ->timed_internal_updates start h hdr lower ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->sponge_block_table t hdr /\indexed_path_graph t h.
Proof.
intros M B Prior Saved At H Own Below Order Table Writes E Time;destruct(returning_binding_route _ _ _ _ _ _ _ _ E) as(en & last & Edge & Tail & ->).
pose proof(indexed_path_key_binding start s en h M B At H Own Edge) as(Hm & Data).
destruct(reached_setter_conversion start s M B At)as(hp & n & P & Cap & _).
assert(Credit:allocated_through(w2n hdr)(globals s)).
{ destruct Own as(p & out & dst & root & sec & live & kinds & Ptr & _ & _ & Room & _);rewrite P in Ptr;injection Ptr as <-;exists hp;split;[exact P|lia]. }
pose proof(indexed_any_key_table start s en h hdr M B At H Order Credit Table Edge)as T.
pose proof(indexed_key_allocation_floor start s en h hdr M B At H Credit Edge)as Floor.
pose proof(reached_child _ _ _ _ _ _ At Edge) as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & end_ & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail) as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read) as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(returning_sequence p q st end_ ret eq_refl Rest) as(before & Step & Store) end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _)) as Site.
assert(Data':encoded_index_paths(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv & out & dst & root & sec & live & kinds & key & len & Graph & Pair & More).
exists hpv,out,dst,root,sec,live,kinds,key,len;split;[exact Graph|split;[|exact More]].
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:has_word (set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:has_word (set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
assert(Bound:lower<=clock before).
{ pose proof(evaluate_clock _ _ _ _ Store)as After;change(lower<=clock end_)in Time;lia. }
destruct(timed_indexed_update_arm start _ before h hdr old lower M B Below Prior Saved Writes Site HH RR Cell Data' Floor T Step Bound)as(Ready & Keep).
split;[|exact(path_store_result before end_ h ret Ready Store)].
destruct Ready as(r & Hafter & Rafter & _);exact(indexed_root_store_table before end_ hdr h r ret Hafter Rafter Below Keep Store).
Qed.
End Qza66.

Module Qza67.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qza3e Qza15 Qza3d Qz9ed Qz2ff Qz22 Qz1d Qz40a Qz437 Qz88b Qz8bd.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qza45 Qz9b4 Qz8c Qz313 Qz1a2.
Import Qza4a Qza48 Qza3c Qz90e Qz911 Qz8cb Qz1b Qz60.
Local Opaque guestAst guest_table evaluate.
Import Qza66 Qza65 Qz60f Qza4b.
Theorem timed_index_row_return input ctxt s0 k row t hdr h i lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->timed_internal_updates start h hdr lower ->reached Qz1d.entry_call start trie_row row ->
has_word row(strlit "m")h ->has_word row(strlit "i")i ->w2n hdr<=w2n h ->indexed_path_graph row h ->
sponge_block_table row hdr ->evaluate(trie_row,row)=(None,t) ->lower<=clock t ->indexed_path_graph t h /\sponge_block_table t hdr /\has_word t(strlit "m")h.
Proof.
intros D start Prior Saved Writes Seen Hr Ix Low Graph Tr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
assert(EndH:has_word t(strlit "m")h)by(unfold has_word;rewrite(framed_sound (strlit "m")trie_row eq_refl _ _ _ Run Logic.I);exact Hr).
destruct(normal_binding_route _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(seq_done _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]trie_row row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path)as At.
pose proof(block_table_at_row_setter input ctxt s0 k row st hdr i D Seen Ix Tr Path)as T.
pose proof(indexed_setter_hash_order input ctxt s0 k row st i D Seen Ix Path)as Order.
destruct(paths_at_set_call start row st h i M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(ordinary_call_exit _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C declmpt_set Look)as ->.
assert(Enter:Qz7e.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply returned_discard_has_clock;exact Step]]).
assert(Visit:reached Qz1d.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
pose proof(setter_entry_handle st h (strlit "m") _ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(assignment_state _ _ _ _ Inc)as(val & _ & ->).
destruct(timed_published_setter start _ mid h hdr v lower M Base Prior Saved Visit Hin Owned Low Order T Writes Call Time)as(Keep & Next).
exact(conj Next(conj Keep EndH)).
Qed.
End Qza67.

Module Qza68.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca Qz60.
Import Qza3d Qz8cb Qz9ed.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qz465.
Import Qza4b Qza4a Qz911 Qz90e.
Import Qza4c Qza67 Qza65 Qz60f.
Theorem timed_index_loop input ctxt s0 k head t hdr h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->timed_internal_updates start h hdr lower ->w2n hdr<=w2n h ->
reached Qz1d.entry_call start index_loop head ->table_and_tree head hdr h ->
evaluate(index_loop,head)=(None,t) ->lower<=clock t ->table_and_tree t hdr h.
Proof.
intros D start Prior Saved Writes Low Site Initial Run Time.
assert(All:forall n s,clock s=n ->reached index_loop head index_loop s ->table_and_tree s hdr h ->
evaluate(index_loop,s)=(None,t) ->table_and_tree t hdr h).
{ induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Inv E.
change(evaluate(While (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))trie_row,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s (Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Inv].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached index_loop head trie_row(dec_clock s))by(eapply reached_child;[exact Path|eapply while_body_run;[exact G|exact Nz|exact Tick]]).
rewrite fix_clock_evaluate in E;destruct(evaluate(trie_row,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(byte_flow_sound trie_row eq_refl _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- assert(Ix:exists i,has_word s(strlit "i")i).
{ cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:I;try discriminate G;exists i;exact I. }
destruct Ix as(i & Iv).
destruct Inv as(Graph & T & Hm).
pose proof(evaluate_clock _ _ _ _ E)as RowEnd.
pose proof(timed_index_row_return input ctxt s0 k (dec_clock s) u hdr h i lower D Prior Saved Writes (reached_trans _ _ _ _ _ _ Site Row) Hm Iv Low Graph T B ltac:(lia))as Kept.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
refine(IH(clock u) ltac:(lia) u eq_refl _ Kept E).
exact(reached_child _ _ _ _ _ _ Path (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))). }
exact(All _ head eq_refl (reached_root _ _) Initial Run).
Qed.
End Qza68.

Module Qza69.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import lemmas.
Import Qz1b Qz37e Qz37d Qz3c Qz3e Qz60 Qz4d Qz31 Qz1 Qz881.
Lemma finished_push_active {F} ext(s t:state 64 F):
evaluate(allocating_push ext,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intros E;destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & u & _ & _ & _ & Run & ->).
apply leave_word;[destruct ext;discriminate|].
destruct ext;cbv [deletion_push_body push_key]in Run;
repeat (let mid:=fresh "mid" in let Tail:=fresh "Tail" in destruct(seq_done _ _ _ _ Run)as(mid & _ & Tail);clear Run;rename Tail into Run).
all:destruct(assignment_state _ _ _ _ Run)as(value & [= <-] & ->);unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qza69.

Module Qza6a.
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
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz46c.
Import Qz4be Qz3e.
Import Qz4bf.
Import Qz37e Qz1a3 Qzba Qz8a5 Qz7a Qz8ae Qz8ac Qz881 Qz8b1 Qz8b9 Qz37d Qz3c Qz886.
Lemma scoped_sole_parent {F} origin mark parent(start initial s:state 64 F) q:
sole_parent mark parent ->code start=guest_table ->reached Qz1d.entry_call start origin initial ->
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)origin=true ->mark origin=false ->
reached origin initial q s ->mark q=true ->
exists x,reached origin initial parent x /\child_run parent x q s.
Proof.
intros((D & P) & Only & _ & _) C Begin Good Off At M.
destruct(reached_incoming mark _ _ D P origin initial s q (path_code _ _ C _ _ Begin) Good Off At M)
as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Begin R) Matched)as Member.
rewrite Only in Member;destruct Member as[<-|[]];exists x;auto.
Qed.
Fixpoint scoped_route_check origin ds mark:=match ds with []=>true|_::tail=>
let m:=path_mark tail mark in negb(m origin) &&excludes_site(disallowed_parent m(immediate_mark m))(fun _=>true)origin &&scoped_route_check origin tail mark end.
End Qza6a.

Module Qza6b.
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
Import Qz34f Qz469 Qz7f Qz19d Qz1.
Import Qz46a Qz46b Qz2c9 Qz196 Qz195 Qz191 Qz51.
Import Qz46c.
Import Qz4be Qz3e.
Import Qz4bf.
Import Qzba Qz37e Qz8ac Qz881 Qz8b1 Qz8b9 Qz37d Qz3c.
Definition extension_temporaries:=List.map strlit ["k";"seg";"sl";"pl"].
Definition after_extension_push {F}(z t:state 64 F):=t=set_locals(locals t)z /\
forall k,~List.In k extension_temporaries ->FLOOKUP(locals t)k=FLOOKUP(locals z)k.
Lemma after_push_self {F}(z:state 64 F):after_extension_push z z.
Proof. split;[destruct z;reflexivity|reflexivity]. Qed.
Lemma after_push_leave {F}(s z t:state 64 F) k:List.In k extension_temporaries ->after_extension_push z t ->after_extension_push z(leave_local s t k).
Proof.
intros Member (State & Loc);split.
- rewrite State at 1;reflexivity.
- intros key Away;rewrite <-Loc by exact Away;unfold leave_local;cbn[set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)k);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _)as[Eq|];[subst;contradiction|reflexivity|subst;contradiction|reflexivity].
Qed.
End Qza6b.

Module Qza6c.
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
Import Qz3c7 ProtectedGlobal Qz3c8 Qz2a5.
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
Import Qz62f Qz887 Qz865 Qz869.
Import Qz37e.
Import Qz8a5.
Definition delete_concat_observer(p:prog 64):bool:=erase_loop_marker p ||
match p with DecCall k _ f _ (Seq (panLang.Call _ g _) _) =>
bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(g=strlit "memcpy")|_=>false end.
Example delete_concat_sites:delete_concat_observer erase_loop=true /\delete_concat_observer(function_body guestFn_nibbles_concat)=true.
Proof. split;reflexivity. Qed.
Example delete_concat_excludes_writers:forallb(excluded_entry delete_concat_observer arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_concat_excludes_initializers:forallb(excluded_entry delete_concat_observer init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delete_concat_arenas {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call s lower ->saved_pair_words Qz1d.entry_call s lower ->
delete_concat_observer p=true ->reached Qz1d.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena delete_concat_observer s u p lower delete_concat_excludes_writers delete_concat_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
End Qza6c.

Module Qza6d.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qz553 Qz6bc Qz6be Qz54c Qz46.
Open Scope N_scope.
Lemma copy_keeps_nibble {F}(s t:state 64 F) dst src n a:
copy_prefix s t dst src n ->(forall i,i<n ->a<>byte_offset dst i) ->
small_byte_at s a ->small_byte_at t a.
Proof. intros(_ & Keep) Away (v & Read & Bound);exists v;rewrite(Keep a Away);auto. Qed.
Lemma copied_nibble_prefix {F}(s t:state 64 F) dst src n:
copy_prefix s t dst src n ->nibble_prefix s src n ->nibble_prefix t dst n.
Proof.
intros(Reads & _) Source i B;destruct(Source i B)as(v & R & Small);exists v;split;[exact(eq_trans(Reads i B)R)|exact Small].
Qed.
Theorem concatenated_nibble_copies {F}(s u t:state 64 F) dst a b al bl:
w2n dst+al+bl<=dimword 64 ->(bl=0 \/w2n b+bl<=w2n dst) ->
nibble_prefix s a al ->nibble_prefix s b bl ->
copy_prefix s u dst a al ->copy_prefix u t(byte_offset dst al)b bl ->
nibble_prefix t dst(al+bl).
Proof.
intros Cap Below Left Right First Second.
pose proof(copied_nibble_prefix s u dst a al First Left)as Prefix.
assert(Suffix:nibble_prefix u b bl).
{ intros j B;apply(copy_keeps_nibble s u dst a al _ First);[|exact(Right j B)].
intros i I Eq;apply(f_equal w2n)in Eq;change(w2n(byte_offset b j)=w2n(byte_offset dst i))in Eq.
destruct Below as[->|L];[lia|];rewrite !byte_offset_value in Eq by(pose proof(w2n_lt dst);lia);lia. }
pose proof(copied_nibble_prefix u t(byte_offset dst al)b bl Second Suffix)as Copied.
intros j J;destruct(N.lt_ge_cases j al)as[Prior|Later].
- apply(copy_keeps_nibble u t(byte_offset dst al)b bl _ Second);[|exact(Prefix j Prior)].
intros i I Eq;assert(A:w2n dst+al<dimword 64)by lia.
apply(f_equal w2n)in Eq;change(w2n(byte_offset dst j)=w2n(byte_offset(byte_offset dst al)i))in Eq.
rewrite (byte_offset_value dst j) in Eq by lia.
rewrite byte_offset_value in Eq by(rewrite byte_offset_value by lia;lia).
rewrite byte_offset_value in Eq by lia;lia.
- specialize(Copied(j-al)ltac:(lia)).
replace(dst+n2w j)%w with(byte_offset dst al+n2w(j-al))%w;[exact Copied|].
unfold byte_offset;rewrite <-WORD_ADD_ASSOC,word_add_n2w;replace(al+(j-al))with j by lia;reflexivity.
Qed.
End Qza6d.

Module Qza6e.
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
Import Qz15f Qz63 Qza6 Qz5f Qz4b Qz131 Qz37b Qz93 Qz17e Qz17 Qz37e.
Import Qz37f Qz598 Qza6d Qz553 Qz54c Qz6be Qz6bc Qz87c.
Lemma followed_nibble_copy {F} dst src len tail(s t:state 64 F) v out ptr n:
code s=guest_table ->eval s dst=Some(ValWord out) ->eval s src=Some(ValWord ptr) ->eval s len=Some(ValWord(n2w n)) ->
n+32<dimword 64 ->w2n out+n<=dimword 64 ->w2n ptr+n<=dimword 64 ->(w2n out+n<=w2n ptr \/w2n ptr+n<=w2n out) ->
evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->
exists u,locals u=locals s /\code u=guest_table /\copy_prefix s u out ptr n /\evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D S N Fit DR SR Sep E;destruct(seq_return_after _ _ _ _ _ ltac:(intros a b w R;exact(falls_through_sound(copy_call dst src len)eq_refl _ _ _ R)) E)as(u & Copy & Run).
exists u;split;[exact(proj1(copy_call_range s u dst src len out n C D N Fit DR Copy))|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy) C)|split;[exact(copy_call_contents s u dst src len out ptr n C D S N Fit DR SR Sep Copy)|exact Run]]].
Qed.
Theorem concat_nibble_contents {F}(s t:state 64 F) hp fp sp a b al bl v:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")(n2w al) ->has_word s(strlit "bl")(n2w bl) ->
(al=0 \/w2n a+al<=w2n hp) ->(bl=0 \/w2n b+bl<=w2n hp) ->
nibble_prefix s a al ->nibble_prefix s b bl ->al+bl+32<dimword 64 ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
v=ValWord hp /\nibble_slice t hp(n2w(al+bl))(w2n(heap_next hp(n2w(al+bl)))).
Proof.
intros C P O PA PB A B Left Right NA NB Fit E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & ptr & allocated & last & Args & L & Run & Copies & ->).
change(extra.OPT_MMAP (eval s) [add_locals "al" "bl"]=Some args) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite(add_locals_eval _ _ _ _ _ A B),word_add_n2w in Args;injection Args as <-.
rewrite C in L;destruct(alloc_array_call _ _ _ _ (dec_clock s) allocated hp fp sp ptr C P O L Run)
as (-> & Room & Pt & Ot & Mem).
rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var (strlit "out") (ValWord hp) (set_locals (locals s) allocated)) in *.
assert(H:has_word entry (strlit "out") hp /\ has_word entry (strlit "al") (n2w al) /\ has_word entry (strlit "bl") (n2w bl))
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as (HP & Al & Bl).
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C).
pose proof(w2n_lt (heap_next hp (n2w(al+bl)))) as Max.

assert(Ap:has_word entry(strlit "a")a /\has_word entry(strlit "b")b)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ap as(Aptr & Bptr).
assert(SeparatedRanges:forall(ptr:word 64)(n:N)(base:word 64),w2n hp<=w2n base ->(n=0 \/w2n ptr+n<=w2n hp) ->
w2n ptr+n<=dimword 64 /\(w2n base+n<=w2n ptr \/w2n ptr+n<=w2n base)).
{ intros ptr n base OrderBase [->|Earlier];pose proof(w2n_lt ptr);pose proof(w2n_lt hp);split;lia. }
destruct(SeparatedRanges a al hp(N.le_refl _)Left)as(Ra & Sa).
destruct(followed_nibble_copy(named "out")(named "a")(named "al")_ entry last v hp a al Ce HP Aptr Al ltac:(lia) ltac:(lia) Ra Sa Copies)as(mid & L1 & C1 & First & Tail).
assert(Hm:has_word mid(strlit "out")hp /\has_word mid(strlit "al")(n2w al) /\has_word mid(strlit "bl")(n2w bl) /\has_word mid(strlit "b")b)by(unfold has_word;rewrite L1;auto).
destruct Hm as(Hp1 & Al1 & Bl1 & Bp).
assert(Base:w2n(hp+n2w al)%w=w2n hp+al)by(apply frame_slot_offset;lia).
destruct(SeparatedRanges b bl (hp+n2w al)%w ltac:(lia) Right)as(Rb & Sb).
destruct(followed_nibble_copy(add_locals "out" "al")(named "b")(named "bl")_ mid last v _ b bl C1 (add_locals_eval _ _ _ _ _ Hp1 Al1) Bp Bl1 ltac:(lia) ltac:(lia) Rb Sb Tail)as(done0 & L2 & C2 & Second & Ret).
assert(Hd:has_word done0(strlit "out")hp)by(unfold has_word;rewrite L2;exact Hp1).
destruct(returned_cached_local done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
assert(Carry:forall ptr n,nibble_prefix s ptr n ->nibble_prefix entry ptr n).
{ unfold entry,nibble_prefix,small_byte_at,loaded_byte;cbn[set_var set_locals memory memaddrs be];rewrite Mem,Dom,End;auto. }
split;[reflexivity|unfold nibble_slice;rewrite w2n_n2w,N.mod_small by lia;split;[exact Room|]].
exact(concatenated_nibble_copies entry mid done0 hp a b al bl ltac:(lia)Right(Carry _ _ NA)(Carry _ _ NB)First Second).
Qed.
End Qza6e.

Module Qza6f.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import byte alignment.
Import Qz90f Qz8d7 Qza6e Qz37f Qza4 Qz87c.
Lemma split_pool_fresh_bytes {F}(s t:state 64 F) h hp next live kinds p res:
split_path_pool s h hp live kinds ->aligned 3 hp ->w2n hp<=w2n next ->
evaluate(p,s)=(res,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) ->
(forall k,List.In k [strlit "mpt_hash_scratch";strlit "mpt_key_scratch"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->split_path_pool t h next live kinds.
Proof.
intros(out & dst & sec & Hp & O & D & Room & Low & Idx & Above & Cell & Blocks & Graph & Paths & Keys) Al Grow Run H G Mem.
destruct(frame_existing_path_region s t(w2n h+16)hp(w2n next)kinds live p res Al Grow Blocks Above Paths Keys Run ltac:(auto))as(New & High).
destruct(indexed_graph_key_footprint hp kinds live out Blocks ltac:(intros n In;specialize(Above n In);lia))as(Foot & _).
exists out,dst,sec;split;[exact H|split;[rewrite G by(cbn;tauto);exact O|split;[rewrite G by(cbn;tauto);exact D|split;[lia|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[rewrite Mem;[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
destruct Blocks as(Fit & Apart);split;[split;[intros n In;specialize(Fit n In);lia|exact Apart]|].
split;[exact(frame_below _ hp _ _ Mem Foot Graph)|exact(conj New High)].
Qed.
Lemma newly_allocated_split_buffer {F}(t:state 64 F)h hp next live kinds len:
w2n h+16<=w2n hp ->aligned 3 hp ->trie_blocks(w2n hp)live kinds ->
nibble_slice t hp len(w2n next) ->split_buffer t h next live kinds hp len.
Proof.
intros Low Al Blocks Slice;split.
- apply(allocated_graph_key t(w2n hp)(w2n next)live kinds hp len (N.le_refl _)Al(w2n_lt next)Blocks Slice).
- intros a(j & B & ->);unfold byte_align;rewrite w2n_align.
change(w2n h+16<=w2n(hp+n2w j)%w/8*8).
destruct Slice as(Fit & _);rewrite frame_slot_offset by(pose proof(w2n_lt next);lia).
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;lia.
Qed.
End Qza6f.

Module Qza70.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz2a5 Qza6f Qza6e Qz37f Qza4 ProtectedGlobal.
Lemma separated_nibble_data {F}(s:state 64 F) h hp live kinds k l:
split_buffer s h hp live kinds k l ->
(w2n l=0 \/w2n k+w2n l<=w2n hp) /\nibble_prefix s k(w2n l).
Proof. intros(([->|(Fit & Bytes)] & _) & _);[split;[left;reflexivity|intros j J;change(j<0)in J;lia]|auto]. Qed.
Theorem concat_separated_paths {F}(s t:state 64 F) h hp fp sp live kinds hdr a b al bl v:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
split_buffer s h hp live kinds a al ->split_buffer s h hp live kinds b bl ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")al ->has_word s(strlit "bl")bl ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->
let len:=n2w(w2n al+w2n bl) in let next:=heap_next hp len in
v=ValWord hp /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
split_path_pool t h next live kinds /\sponge_block_table t hdr /\split_buffer t h next live kinds hp len /\
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros C P O Pool Table Low A B Ap Bp Al Bl Run.
destruct(separated_nibble_data s h hp live kinds a al A)as(LA & NA).
destruct(separated_nibble_data s h hp live kinds b bl B)as(LB & NB).
assert(Fit:w2n al+w2n bl+32<dimword 64).
{ destruct O as(_ & Cap & _);unfold scratchStart in Cap;
change(dimword 64)with 18446744073709551616;destruct LA,LB;lia. }
assert(Aw:has_word s(strlit "al")(n2w(w2n al)))by(rewrite n2w_w2n;exact Al).
assert(Bw:has_word s(strlit "bl")(n2w(w2n bl)))by(rewrite n2w_w2n;exact Bl).
destruct(concat_nibble_contents s t hp fp sp a b(w2n al)(w2n bl)v C P O Ap Bp Aw Bw LA LB NA NB Fit Run)as(Val & Slice).
destruct(concat_frame s t hp fp sp (w2n al)(w2n bl)v C P O Aw Bw Fit Run)as(_ & Pt & Ot & Room & Changed).
pose proof Pool as(out & dst & sec & _ & _ & _ & Hroom & _ & _ & _ & _ & Blocks & _).
destruct O as(_ & _ & _ & _ & _ & Align & _).
assert(G:forall k,List.In k [strlit "mpt_hash_scratch";strlit "mpt_key_scratch";strlit "bs"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Member;refine(full_globals_sound k _ (preserves_key_sound k 6) _ _ s t _ C Run).
destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
split;[exact Val|split;[exact Pt|split;[exact Ot|split]]].
- apply(split_pool_fresh_bytes s t h hp (heap_next hp(n2w(w2n al+w2n bl))) live kinds _ _ Pool Align ltac:(lia)Run (proj1 Pt));[intros k [<-|[<-|[]]];apply G;cbn;tauto|intros;apply Changed;left;assumption].
- split;[apply(sponge_block_table_frame s t hdr hdr Table(N.le_refl _));[apply G;cbn;tauto|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Changed;left;lia]|split].
+ exact(newly_allocated_split_buffer t h hp _ live kinds _ Hroom Align Blocks Slice).
+ split;[|intros;apply Changed;left;assumption]. intros addr Above;apply Changed;right;destruct Ot as(_ & Limit & Fp & _);lia.
Qed.
End Qza70.

Module Qza71.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qza6c Qza70.
Theorem installed_concat_paths {F}(start s t:state 64 F) h hp live kinds hdr a b al bl v lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->reached Qz1d.entry_call start(function_body guestFn_nibbles_concat)s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
split_buffer s h hp live kinds a al ->split_buffer s h hp live kinds b bl ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "al")al ->has_word s(strlit "bl")bl ->
evaluate(function_body guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->lower<=clock t ->
let len:=n2w(w2n al+w2n bl) in let next:=heap_next hp len in
v=ValWord hp /\split_path_pool t h next live kinds /\sponge_block_table t hdr /\split_buffer t h next live kinds hp len /\
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
cbv zeta;intros M B Prior Saved At P T Low A D Pa Pb La Lb Run Time.
pose proof(evaluate_clock _ _ _ _ Run)as Bound.
destruct(delete_concat_arenas start s _ lower M B Prior Saved (proj2 delete_concat_sites)At ltac:(lia))as(base & fp & sp & Pointers & Order).
pose proof P as(out & dst & sec & H & _);pose proof(proj1 Pointers)as H0;rewrite H in H0;injection H0 as <-.
destruct(concat_separated_paths s t h hp fp sp live kinds hdr a b al bl v(path_code _ _(proj1 M)_ _ At)Pointers Order P T Low A D Pa Pb La Lb Run)
as(V & _ & _ & Pool & Table & Buf & Keep).
exact(conj V(conj Pool(conj Table(conj Buf Keep)))).
Qed.
End Qza71.

Module Qza72.
Import Qza25.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz8f3 Qz36c Qz8f2 Qz383 Qz3ac.
Import Qz925 Qza40.
Theorem framed_returning_leaf_constructor (track:bool) {F}(start s t:state 64 F) h hp live kinds hdr nib len ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_leaf)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->(index_table_frame track) s hdr ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\(index_table_frame track) t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table K L V S Run.
destruct(split_allocated_leaf start s t h hp live kinds nib len ptr size ret M B Site Pool Buf K L V S Run)as(R & P & _).
pose proof Pool as(out & dst & sec & Hp & _ & _ & Room & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl Site)as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s)by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
destruct(leaf_fresh s t hp ret(path_code _ _(proj1 M)_ _ Site)Hp Cap Sc Run)as(_ & Size & Limit & G & Mem).
split;[exact R|split].
- apply pool_returned_root;do 3 eexists;split;[exact P|right;right;reflexivity].
- split;[apply((transport_index_table_frame track) s t hdr hdr Table(N.le_refl _));[rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros;apply Mem;left;lia]|].
intros addr Bound;apply Mem;right;change(w2n(heap_next hp(n2w 64))<=scratchStart)in Limit;lia.
Qed.
Definition returning_leaf_constructor {F} := @framed_returning_leaf_constructor true F.
End Qza72.

Module Qza73.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz8f2 Qza72 Qz383.
Theorem tail_returning_leaf {F}(start s t:state 64 F) h hp live kinds hdr x y payload size nib len ret:
let args:=[x;y;payload;size] in let p:=panLang.Call None(strlit "node_new_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start p s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros args p M B At Pool Buf Low Table X Y E.
destruct(returning_tail_data s t _ args ret E)as(vs & pc & ls & rt & u & A & L & Run & _).
assert(Tick:clock s<>0)by(intro Z;unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,Z in E;discriminate).
assert(Site:reached Qz1d.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]).
assert(End:t=set_locals(locals t)u).
{ unfold p in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,L,(proj2(N.eqb_neq _ _)Tick),fix_clock_evaluate,Run in E.
destruct(negb _)in E;[discriminate|];injection E as <-;reflexivity. }
unfold args in A;cbn[extra.OPT_MMAP]in A;rewrite X,Y in A;destruct(eval s payload)as[v|],(eval s size)as[n|];try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _(proj1 M)_ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? _ R2];subst.
inversion R2 as[|? ? ? ? Sv R3];subst;inversion R3 as[|? ? ? ? Sn _];subst.
destruct v as[[ptr]| |],n as[[sizew]| |];try discriminate Sv;try discriminate Sn.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Args:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")sizew).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Args as(N & Len & Ptr & Size).
destruct(returning_leaf_constructor start entry u h hp live kinds hdr nib len ptr sizew ret M B Site Pool Buf Low Table N Len Ptr Size Run)as(R & P & T & Mem).
rewrite End;exact(conj R(conj P(conj T Mem))).
Qed.
End Qza73.

Module Qza74.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz37f Qz382 Qza73 Qz82e Qz345.
Definition after_concat:=match concat_finish with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Lemma concat_child_length {F}(s:state 64 F) child len:has_word s(strlit "nc")child ->
memaddrs s(child+n2w 40)%w ->memory s(child+n2w 40)%w=panSem.Word len ->eval s child_len=Some(ValWord len).
Proof.
intros N Domain Cell;unfold child_len;cbn[eval];rewrite(increment_eval s _ _ _ N);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[change(Some(Val(memory s(child+n2w 40)%w))=Some(ValWord len));rewrite Cell;reflexivity|contradiction].
Qed.
Theorem leaf_after_concat {F}(start s t:state 64 F) h hp live kinds hdr cat al bl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_concat s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds cat(al+bl)%w ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "cat")cat ->has_word s(strlit "ck")(n2w 1) ->has_word s(strlit "sl")al ->eval s child_len=Some(ValWord bl) ->
evaluate(after_concat,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\path_returned_root t h hp /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Site Pool Buf Low Table Cat Ck Sl Read E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v & last & Sum & _ & At & Choose & ->).
change(eval s(Op asm.Add[named "sl";child_len])=Some v)in Sum.
cbn[eval]in Sum;fold child_len in Sum;cbn[extra.OPT_MMAP]in Sum;rewrite Sl,Read in Sum;change(Some(ValWord(al+(bl+n2w 0))%w)=Some v)in Sum;rewrite(proj1 WORD_ADD_0)in Sum;injection Sum as <-.
set(en:=set_var(strlit "cl")(ValWord(al+bl)%w)s)in *.
assert(K:has_word en(strlit "ck")(n2w 1))by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ck).
assert(G:eval en(Cmp asm.Equal(named "ck")(Const(n2w 2)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite K;reflexivity).
lazymatch type of Choose with evaluate(Seq ?cond ?leaf,_)=_=>assert(Skip:evaluate(cond,en)=(None,en))by(rewrite(take_false _ _ _ _ G),evaluate_eqn;reflexivity);
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run cond leaf en en Skip))as Called;
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,Skip in Choose end.
assert(Ptr:has_word en(strlit "cat")cat)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cat).
assert(Ln:has_word en(strlit "cl")(al+bl)%w)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
lazymatch type of Choose with evaluate(panLang.Call None _ [?x;?y;?p;?n],_)=_=>exact(tail_returning_leaf start en last h hp live kinds hdr x y p n cat(al+bl)%w ret M B Called Pool Buf Low Table Ptr Ln Choose)end.
Qed.
End Qza74.

Module Qza75.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.


Lemma pool_stored_buffer {F}(s:state 64 F) h hp live kinds node key len:
split_path_pool s h hp live kinds ->live node ->path_block(kinds node) ->
memory s(node+n2w 32)%w=panSem.Word key ->memory s(node+n2w 40)%w=panSem.Word len ->
split_buffer s h hp live kinds key len.
Proof.
intros(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Paths & Above) In Kind Ptr Len.
destruct(Paths node In Kind)as(p & l & P & L & Slice & Disjoint).
rewrite Ptr in P;injection P as <-;rewrite Len in L;injection L as <-.
split;[exact(conj Slice Disjoint)|exact(Above node In Kind key len Ptr Len)].
Qed.
End Qza75.

Module Qza76.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qza71 Qza74 Qz37f Qz382 Qz172 Qz345 Qza75.
Theorem leaf_concat_arm {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start concat_finish s ->split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->
live child ->kinds child=leaf_block ->w2n hdr<=w2n h ->sponge_block_table s hdr ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->has_word s(strlit "ck")(n2w 1) ->
evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Segment In Kind Low Table S L N K Run Time.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Site & Cat & _ & Next & Tail & ->).
change(extra.OPT_MMAP(eval s)[named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "seg")=Some(ValWord seg))in S;change(eval s(named "sl")=Some(ValWord sl))in L;rewrite S,L in Args.
destruct(eval s(panLang.Load One _))as[rv|]eqn:Ptr;try discriminate Args;destruct(eval s child_len)as[sz|]eqn:Len;try discriminate Args;injection Args as <-.
destruct(memory s(child+n2w 32)%w)as[key]eqn:Key;destruct(memory s(child+n2w 40)%w)as[bl]eqn:Bl.
pose proof(list_field_value s(strlit "nc")child 32 key rv N Key Ptr)as ->.
pose proof(list_field_value s(strlit "nc")child 40 bl sz N Bl Len)as ->.
assert(D:FLOOKUP guest_table(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cat with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Inputs:has_word entry(strlit "a")seg /\has_word entry(strlit "al")sl /\has_word entry(strlit "b")key /\has_word entry(strlit "bl")bl).
{ unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct Inputs as(A & Al & Bp & Bw).
pose proof(pool_stored_buffer s h hp live kinds child key bl Pool In (or_introl Kind) Key Bl)as Buf.
pose proof(evaluate_clock _ _ _ _ Tail)as End;change(clock last<=clock z)in End;cbn[leave_local set_locals clock]in Time.
destruct(installed_concat_paths start entry z h hp live kinds hdr seg key sl bl v lower M B Prior Saved Site Pool Table Low Segment Buf A Bp Al Bw Cat ltac:(lia))as(-> & Pz & Tz & New & High & Below).
lazymatch type of Tail with evaluate(_,?after)=_=>set(en:=after)in * end.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks child In)as Room;rewrite Kind in Room;cbn[trie_block_bytes]in Room.
assert(Sum:n2w(w2n sl+w2n bl)=(sl+bl)%w)by(rewrite <-word_add_n2w,!n2w_w2n;reflexivity).
rewrite Sum in New,Pz.
assert(Loc:has_word en(strlit "cat")hp /\has_word en(strlit "ck")(n2w 1) /\has_word en(strlit "sl")sl /\has_word en(strlit "nc")child).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6. }
destruct Loc as(Out & Ck & Sc & Nc).
pose proof(evaluate_invariants _ _ _ _ Cat)as(Dom & _).
assert(Domain:memaddrs en(child+n2w 40)%w)by(change(memaddrs z(child+n2w 40)%w);rewrite Dom;exact(loaded_address s _ _ _ (increment_eval s _ _ _ N)Len)).
assert(Cell:memory en(child+n2w 40)%w=panSem.Word bl).
{ change(memory z(child+n2w 40)%w=panSem.Word bl);rewrite Below;[exact Bl|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(concat_child_length en child bl Nc Domain Cell)as Read.
destruct(leaf_after_concat start en last h(heap_next hp(sl+bl)%w)live kinds hdr hp sl bl ret M B Next Pz New Low Tz Out Ck Sc Read Tail)as(V & Own & T & Final).
exists(heap_next hp(sl+bl)%w);split;[exact V|split;[exact Own|split;[exact T|]]].
intros addr Up;change(memory last addr=memory s addr);rewrite Final by exact Up;exact(High addr Up).
Qed.
End Qza76.

Module Qza77.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qzdb Qza76 Qz37f Qz382 Qz380 Qz82e Qz172.
Lemma reached_skipped_guard {F}root(start s:state 64 F)g yes tail:
reached root start(Seq(If g yes panLang.Skip)tail)s ->eval s g=Some(ValWord(n2w 0)) ->reached root start tail s.
Proof. intros At G;eapply reached_child;[exact At|apply seq_right_run;rewrite(take_false _ _ _ _ G),evaluate_eqn;reflexivity]. Qed.
Theorem surviving_leaf_finish_body {F}(start s t:state 64 F) h hp live kinds hdr seg sl child ret lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn__delete_ext_finish)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds seg sl ->live child ->kinds child=leaf_block ->child<>n2w 0 ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->has_word s(strlit "nc")child ->
evaluate(function_body guestFn__delete_ext_finish,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists r,ret=ValWord r /\path_returned_root t h r /\sponge_block_table t hdr /\(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M B Prior Saved At Pool Buf In Kind Nz Low Table S L N E Time.
assert(G:eval s(Cmp asm.Equal(Var Local(strlit "nc"))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ N);destruct(bool_decide _)eqn:Eq;[apply bool_decide_spec in Eq;contradiction|reflexivity]. }
unfold function_body in E,At;cbn[guestFn__delete_ext_finish body]in E,At.
pose proof(reached_skipped_guard _ _ _ _ _ _ At G)as At1;rewrite(skip_guard _ _ _ _ G)in E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E)as(v & u & Read & _ & Site & Run & ->).
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _).
pose proof(proj1(Graph child In))as Tag;rewrite Kind in Tag.
assert(Cell:gas_cell s child 0=panSem.Word(n2w 1)).
{ unfold gas_cell;rewrite(proj1 WORD_ADD_0);destruct(memory s child)as[w];cbn[theWord]in Tag;subst w;reflexivity. }
pose proof(list_field_value s(strlit "nc")child 0(n2w 1)v N Cell Read)as ->.
set(en:=set_var(strlit "ck")(ValWord(n2w 1))s)in *.
assert(Fields:has_word en(strlit "ck")(n2w 1) /\has_word en(strlit "nc")child /\has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(K & Ch & Sg & Sl).
assert(G3:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 3)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
assert(G0:eval en(Cmp asm.Equal(Var Local(strlit "ck"))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(exact(branch_guard _ _ _ _ K)).
pose proof(reached_skipped_guard _ _ _ _ _ _ Site G3)as Skip3;pose proof(reached_skipped_guard _ _ _ _ _ _ Skip3 G0)as Arm.
rewrite(skip_guard _ _ _ _ G3),(skip_guard _ _ _ _ G0)in Run.
exact(leaf_concat_arm start en u h hp live kinds hdr seg sl child ret lower M B Prior Saved Arm Pool Buf In Kind Low Table Sg Sl Ch K Run Time).
Qed.
End Qza77.

Module Qza78.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qz92d Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz3ac Qz388 Qza1 Qz49.
Lemma scoped_optional_exit {F}root(start s t:state 64 F)g p q v:
reached root start(Seq(If g p panLang.Skip)q)s ->exits_or_tail p=true ->
evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return v),t) ->
(reached root start p s /\evaluate(p,s)=(Some(panSem.Return v),t)) \/
(reached root start q s /\evaluate(q,s)=(Some(panSem.Return v),t)).
Proof.
intros At End E;pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Test.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ Test(branch_run _ _ _ _ _ G))as Arm.
destruct(negb _)eqn:On.
- destruct(evaluate(p,s))as[[r|]last]eqn:R;[injection E as -> ->;left;auto|exfalso;exact(exits_or_tail_sound p End s last R)].
- rewrite(evaluate_eqn panLang.Skip)in E;right;split;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;cbn[ValWord];rewrite On,evaluate_eqn;reflexivity]|exact E].
Qed.
Theorem cleared_collapse_cases {F}root(start s t:state 64 F) node v:
code s=guest_table ->reached root start collapse_cases s ->has_word s(strlit "vl")(n2w 0) ->has_word s(strlit "node")node ->
evaluate(collapse_cases,s)=(Some(panSem.Return v),t) ->
(v=ValWord node /\t=empty_locals s) \/ (reached root start collapse_one s /\evaluate(collapse_one,s)=(Some(panSem.Return v),t)).
Proof.
intros C At Vl N E;let p:=eval hnf in collapse_cases in change(reached root start p s)in At;change(evaluate(p,s)=(Some(panSem.Return v),t))in E.
destruct(scoped_optional_exit _ _ _ _ _ _ _ _ At eq_refl E)as[(_ & Zero)|(Next & Rest)].
- assert(G:eval s(Cmp asm.Equal(Var Local(strlit "vl"))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(exact(branch_guard _ _ _ _ Vl)).
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero;rewrite fix_clock_evaluate,(take_true _ _ _ _ G)in Zero.
lazymatch type of Zero with context[evaluate(?call,s)]=>destruct(evaluate(call,s))as[[r|]u]eqn:R;[injection Zero as -> ->|];exfalso;exact(mpt_fail_cannot_finish s _ _ _ C R I)end.
- destruct(scoped_optional_exit _ _ _ _ _ _ _ _ Next eq_refl Rest)as[Child|(_ & Last)];[right;exact Child|left].
destruct(encoding_return s t (Var Local(strlit "node"))node v N Last)as(-> & ->);split;reflexivity.
Qed.
End Qza78.

Module Qza79.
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
Import Qz62d.
Import Qz858 Qz628.
Import Qz39b Qz9a.
Import extra.

Import Qz86a Qz37d.
Import Qz86b Qz4a.
Import Qz895 Qz87c.
Import Qz896 Qz64.
Definition branch_record_words (q parent node idx:word 64):heap_assertion.
Proof.
refine {|cells:=fun a=>exists i w,List.In(i,w)(delete_branch_writes parent node idx) /\a=(q+n2w i)%w;
holds:=fun m=>forall i w,List.In(i,w)(delete_branch_writes parent node idx) ->m(q+n2w i)%w=panSem.Word w|}.
intros m m' Same Old i w Member;rewrite Same;[apply Old;exact Member|exists i,w;auto].
Defined.
Theorem allocated_branch_record_words {F}(s t:state 64 F) fp sp parent node idx:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "idx")idx ->
evaluate(allocating_push false,s)=(None,t) ->exists q,
has_word t top_key q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\w2n q+40<=w2n sp /\holds(branch_record_words q parent node idx)(memory t).
Proof.
intros C Sp Fp Range Top N I E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 40)sp) in *;specialize(Room Range);change(w2n q+40<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(strlit "fr2")q)by reflexivity.
assert(Other:forall k w,k<>strlit "fr2" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[change(strlit "fr2"=k)in Eq;congruence|exact W]. }
destruct(branch_push_effect entry u q parent node idx Q (Other top_key parent ltac:(discriminate) Top) (Other (strlit "node") node ltac:(discriminate) N) (Other (strlit "idx") idx ltac:(discriminate) I) Fill)as(G & New & Par & Stores).
exists q;split;[apply leave_word;[discriminate|exact New]|split;[exact(eq_trans G Gl)|split;[exact Above|split;[exact Room|]]]].
intros i w Member;change(memory u(q+n2w i)%w=panSem.Word w);rewrite Stores.
destruct Member as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-;rewrite read_written_offset;try reflexivity;repeat constructor.
Qed.
End Qza79.

Module Qza7a.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Definition retained_path_root {F}(s t:state 64 F)h hp live kinds r kind:=
exists next more ks,split_path_pool t h next more ks /\more r /\ks r=kind /\
(forall n,live n ->more n /\ks n=kinds n) /\
(forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len).
Lemma retained_fresh_root {F}(s t:state 64 F)h hp live kinds next kind:
split_path_pool s h hp live kinds ->
split_path_pool t h next(fun n=>live n \/n=hp)(extended_kind kinds hp kind) ->
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next(fun n=>live n \/n=hp)(extended_kind kinds hp kind) k l) ->
retained_path_root s t h hp live kinds hp kind.
Proof.
intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _) P Buf.
exists next,(fun n=>live n \/n=hp),(extended_kind kinds hp kind).
split;[exact P|split;[right;reflexivity|split;[unfold extended_kind;destruct(decide _);congruence|split;[|exact Buf]]]].
intros n In;split;[left;exact In|unfold extended_kind;destruct(decide _)as[->|];[|reflexivity]].
exfalso;pose proof(proj1 Blocks hp In)as Fit;destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia.
Qed.
Lemma retained_root_prefix {F}(s mid t:state 64 F)h hp newhp live kinds r kind:
(forall k l,split_buffer s h hp live kinds k l ->split_buffer mid h newhp live kinds k l) ->
retained_path_root mid t h newhp live kinds r kind ->retained_path_root s t h hp live kinds r kind.
Proof.
intros Keep(next & more & ks & Pool & In & K & Old & Buf);exists next,more,ks;split;[exact Pool|split;[exact In|split;[exact K|split;[exact Old|intros;apply Buf,Keep;assumption]]]].
Qed.
End Qza7a.

Module Qza7b.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza79 Qza7a.
Inductive saved_trie_frame:Type:=
|saved_extension (q node seg len:word 64)
|saved_branch (q node idx:word 64).
Definition saved_address f:=match f with saved_extension q _ _ _|saved_branch q _ _=>q end.
Definition saved_top (fs:list saved_trie_frame):word 64:=match fs with []=>n2w 0|f::_=>saved_address f end.
Definition saved_words f parent:=match f with
|saved_extension q n k l=>extension_record_words q parent n k l
|saved_branch q n i=>branch_record_words q parent n i end.
Definition no_saved_words:heap_assertion.
Proof. refine {|cells:=fun _=>False;holds:=fun _=>True|};auto. Defined.
Fixpoint saved_stack_words fs:heap_assertion:=match fs with
|[]=>no_saved_words
|f::rest=>separating_conjunction(saved_words f(saved_top rest))(saved_stack_words rest)end.
Definition saved_frame_data {F}(s:state 64 F) h hp live kinds f:=match f with
|saved_extension _ n k l=>live n /\kinds n=extension_block /\split_buffer s h hp live kinds k l
|saved_branch _ n i=>live n /\kinds n=branch_block /\w2n i<16 end.
Lemma retained_stack_data {F}(s t:state 64 F)h hp live kinds r kind fs:
retained_path_root s t h hp live kinds r kind ->List.Forall(saved_frame_data s h hp live kinds)fs ->
exists hp2 more ks,split_path_pool t h hp2 more ks /\more r /\ks r=kind /\List.Forall(saved_frame_data t h hp2 more ks)fs.
Proof.
intros(hp2 & more & ks & P & In & K & Old & Buf)Frames;exists hp2,more,ks;split;[exact P|split;[exact In|split;[exact K|]]].
induction Frames as[|f fs D Tail IH];constructor;[|exact IH].
destruct f as[q n k l|q n i];cbn[saved_frame_data]in *;destruct D as(L & Tag & B);destruct(Old n L)as(L2 & Same);rewrite Same;auto.
Qed.
Lemma saved_words_range f parent a:
w2n(saved_address f)+40<=dimword 64 ->cells(saved_words f parent)a ->
w2n(saved_address f)<=w2n a /\w2n a<w2n(saved_address f)+40.
Proof.
destruct f as[q n k l|q n i];intros Cap (off & w & Entry & ->);change(w2n q+40<=dimword 64)in Cap;
assert(Small:off<=32)by(repeat destruct Entry as[Eq|Entry];try contradiction;injection Eq as <- <-;lia);
cbn[saved_address];rewrite frame_slot_offset by lia;lia.
Qed.
Lemma saved_stack_above fs low a:
List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs ->
cells(saved_stack_words fs)a ->low<=w2n a.
Proof.
intros Frames;induction Frames as[|f tail [B Cap] F IH];[intros []|intros [Here|Later];[pose proof(saved_words_range _ _ _ Cap Here);lia|exact(IH Later)]].
Qed.
Lemma preserve_saved_stack fs low (m m':word_heap):
List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs ->
(forall a,low<=w2n a ->m' a=m a) ->holds(saved_stack_words fs)m ->holds(saved_stack_words fs)m'.
Proof.
intros F Keep;apply holds_local;intros a Cell;apply Keep;exact(saved_stack_above _ _ _ F Cell).
Qed.
Lemma push_saved_stack f fs floor (m m':word_heap):
w2n(saved_address f)+40<=floor ->floor<=dimword 64 ->
List.Forall(fun g=>floor<=w2n(saved_address g) /\w2n(saved_address g)+40<=dimword 64)fs ->
(forall a,floor<=w2n a ->m' a=m a) ->holds(saved_stack_words fs)m ->
holds(saved_words f(saved_top fs))m' ->holds(saved_stack_words(f::fs))m'.
Proof.
intros Room Cap F Keep Old New;split;[|split;[exact New|exact(preserve_saved_stack _ _ _ _ F Keep Old)]].
intros a Here Later;pose proof(saved_words_range f (saved_top fs) a ltac:(lia) Here);pose proof(saved_stack_above _ _ _ F Later);lia.
Qed.
End Qza7b.

Module Qza7c.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza79 Qza7b.
Definition saved_stack_at {F}(s:state 64 F)low fs:=
deletion_stack(memory s)low(List.map saved_address fs) /\
List.Forall(fun f=>low<=w2n(saved_address f) /\w2n(saved_address f)+40<=dimword 64)fs /\
holds(saved_stack_words fs)(memory s).
Inductive pending_trie_push:=push_extension_data (node key len:word 64)|push_branch_data (node idx:word 64).
Definition pending_is_extension p:=match p with push_extension_data _ _ _=>true|_=>false end.
Definition pending_frame p q:=match p with push_extension_data n k l=>saved_extension q n k l|push_branch_data n i=>saved_branch q n i end.
Definition pending_inputs {F}(s:state 64 F)p:=match p with
|push_extension_data n k l=>has_word s(strlit "node")n /\has_word s(strlit "seg")k /\has_word s(strlit "sl")l
|push_branch_data n i=>has_word s(strlit "node")n /\has_word s(strlit "idx")i end.
Lemma pending_record {F}(s t:state 64 F)p fp sp parent:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->pending_inputs s p ->evaluate(allocating_push(pending_is_extension p),s)=(None,t) ->
exists q,has_word t top_key q /\holds(saved_words(pending_frame p q)parent)(memory t).
Proof.
intros C Sp Fp B Top Fields Run;destruct p as[n k l|n i].
- destruct Fields as(N & K & L);destruct(allocated_extension_record_words s t fp sp parent n k l C Sp Fp B Top N K L Run)as(q & T & _ & _ & _ & W);exists q;auto.
- destruct Fields as(N & I);destruct(allocated_branch_record_words s t fp sp parent n i C Sp Fp B Top N I Run)as(q & T & _ & _ & _ & W);exists q;auto.
Qed.
Theorem install_saved_trie_frame {F}(s t:state 64 F)p fp sp fs:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->
has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->pending_inputs s p ->
evaluate(allocating_push(pending_is_extension p),s)=(None,t) ->
exists q,has_word t top_key q /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\w2n q+40<=w2n sp /\saved_stack_at t(w2n q)(pending_frame p q::fs) /\
(forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros C Sp Fp Bound Top (Stack & Ranges & Old) Inputs Run.
assert(PTop:saved_top fs=parent_of(List.map saved_address fs))by(destruct fs;reflexivity).
assert(Loc:Qz37e.push_locals s(pending_is_extension p))by(destruct p;cbn[pending_is_extension Qz37e.push_locals];unfold pending_inputs in Inputs;destruct Inputs;split;eauto).
destruct(allocated_deletion_stack _ s t sp fp(List.map saved_address fs)C Sp Fp Bound (eq_rect _ (has_word s top_key)Top _ PTop)Stack Loc Run)as(q & Tf & G & Floor & Cap & Next & Keep).
destruct(pending_record s t p fp sp(saved_top fs)C Sp Fp ltac:(lia)Top Inputs Run)as(q' & Tf' & Words).
unfold has_word in Tf';rewrite Tf in Tf';injection Tf' as <-.
assert(Addr:saved_address(pending_frame p q)=q)by(destruct p;reflexivity).
exists q;split;[exact Tf|split;[exact G|split;[exact Floor|split;[exact Cap|split;[|exact Keep]]]]].
split;[cbn[List.map];rewrite Addr;exact Next|split].
- constructor;[rewrite Addr;pose proof(w2n_lt sp);lia|].
eapply List.Forall_impl;[|exact Ranges];cbv beta;intros f [Lo Room];split;lia.
- apply(push_saved_stack (pending_frame p q)fs(w2n sp)(memory s)(memory t));[rewrite Addr;exact Cap|pose proof(w2n_lt sp);lia|exact Ranges|exact Keep|exact Old|exact Words].
Qed.
End Qza7c.

Module Qza7d.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c.
Theorem reached_saved_trie_push {F}(start s t:state 64 F)p h hp live kinds hdr sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(allocating_push(pending_is_extension p))s ->
split_path_pool s h hp live kinds ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->
List.Forall(saved_frame_data s h hp live kinds)fs ->pending_inputs s p ->saved_frame_data s h hp live kinds(pending_frame p sp) ->
evaluate(allocating_push(pending_is_extension p),s)=(None,t) ->lower<=clock t ->
exists q,has_word t top_key q /\has_word t(strlit "go")(n2w 1) /\globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n hp<=w2n q /\w2n q+40<=w2n sp /\saved_stack_at t(w2n q)(pending_frame p q::fs) /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\List.Forall(saved_frame_data t h hp live kinds)(pending_frame p q::fs) /\
(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l).
Proof.
intros M B Prior Saved At Pool T Low Sp Top Stack Frames Inputs New Run Time.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
assert(Obs:delete_allocation_site(allocating_push(pending_is_extension p))=true)by(destruct p;reflexivity).
destruct(delete_push_arena_observer start s _ lower M B Prior Saved Obs At ltac:(lia))as(hp0 & fp & sp0 & (Heap & Fp & S) & Ord).
pose proof Pool as(_ & _ & _ & Hp & _);rewrite Hp in Heap;injection Heap as <-;rewrite Sp in S;injection S as <-.
destruct Ord as(L & Cap & FrameLow & High & _).
pose proof(path_code _ _(proj1 M)_ _ At)as C.
assert(Pos:0<w2n fp)by(unfold scratchStart in FrameLow;lia).
destruct(install_saved_trie_frame s t p fp sp fs C Sp Fp ltac:(lia)Top Stack Inputs Run)as(q & R & G & Floor & Room & StackT & Keep).
assert(Loc:Qz37e.push_locals s(pending_is_extension p))by(destruct p;cbn[pending_is_extension Qz37e.push_locals];unfold pending_inputs in Inputs;destruct Inputs;split;eauto).
destruct(framed_delete_push _ s t h hp live kinds hdr fp sp(saved_top fs)C Sp Fp ltac:(lia) ltac:(lia) Top Loc Pool T Low Run)as(P & T2 & Buf).
assert(Move:forall f,saved_frame_data s h hp live kinds f ->saved_frame_data t h hp live kinds f)by(intros f;destruct f;cbn[saved_frame_data];intuition).
exists q;split;[exact R|split;[exact(finished_push_active _ _ _ Run)|split;[exact G|split;[lia|split;[exact Room|split;[exact StackT|split;[exact P|split;[exact T2|split;[|exact Buf]]]]]]]]].
constructor;[apply Move;destruct p;exact New|eapply List.Forall_impl;[exact Move|exact Frames]].
Qed.
End Qza7d.

Module Qza7e.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qz389 Qz6d3 Qza77 Qz37f.

Import Qz388 Qz386 Qza78 Qz82e Qz387 Qz131 Qz8c Qz172 Qz92d.
Import Qza7b Qza7c Qza7d Qz897 Qz427 Qza70.
Definition branch_descent_state {F}(t:state 64 F)h hp live kinds hdr node key len level fs j q child:=
let frames:=saved_branch q node(n2w j)::fs in
j<16 /\live_child live child /\has_word t(strlit "node")child /\has_word t(strlit "level")(level+n2w 1)%w /\
has_word t(strlit "go")(n2w 1) /\has_word t top_key q /\has_word t(strlit "key")key /\has_word t(strlit "klen")len /\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\saved_stack_at t(w2n q)frames /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\List.Forall(saved_frame_data t h hp live kinds)frames /\split_buffer t h hp live kinds key len.
Theorem indexed_branch_descent {F}(start s t:state 64 F)h hp live kinds hdr node key len level sp fs lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start delete_index_binding s ->split_path_pool s h hp live kinds ->live node ->kinds node=branch_block ->
split_buffer s h hp live kinds key len ->sponge_block_table s hdr ->w2n hdr<=w2n h ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<w2n len ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->has_word s top_key(saved_top fs) ->saved_stack_at s(w2n sp)fs ->List.Forall(saved_frame_data s h hp live kinds)fs ->
evaluate(delete_index_binding,s)=(None,t) ->lower<=clock t ->
exists j q,branch_descent_state t h hp live kinds hdr node key len level fs j q(slot_at(memory s)node j).
Proof.
intros M B Prior Saved At Pool In Kind Buf Table Low N K Len Lv Less Sp Top Stack Frames E Time.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E)as(v & u & Read & Hit & Run & ->).
destruct(small_nibble_index s _ (proj2(separated_nibble_data s h hp live kinds key len Buf) _ Less))as(j & Small & Scalar).
rewrite n2w_w2n in Scalar;change(eval s delete_key_index=Some v)in Read;unfold delete_key_index in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite K,Lv in Read.
change(eval s(LoadByte(Const(key+(level+n2w 0))%w))=Some v)in Read;rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as <-.
set(entry:=set_var(strlit "idx")(ValWord(n2w j))s)in *.
assert(Old:forall k w,k<>strlit "idx" ->has_word s k w ->has_word entry k w)by(intros k w Ne V;unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Id:has_word entry(strlit "idx")(n2w j))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Old (strlit "node") node ltac:(discriminate) N)as En.
assert(J:w2n(n2w j:word 64)<16)by(rewrite w2n_n2w,N.mod_small;[exact Small|change(j<18446744073709551616);lia]).
destruct(reached_saved_trie_push start entry u(push_branch_data node(n2w j))h hp live kinds hdr sp fs lower M B Prior Saved Hit Pool Table Low Sp (Old top_key (saved_top fs) ltac:(discriminate) Top)Stack Frames(conj En Id)(conj In(conj Kind J))Run Time)as(q & T & Go & G & Floor & Room & StackU & P & Tab & Data & Keep).
pose proof Pool as(_ & _ & _ & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(delete_push_arena_observer start entry (allocating_push false) lower M B Prior Saved eq_refl Hit ltac:(change(lower<=clock u)in Time;lia))as(base & fp & sp0 & (Heap & Fp & S) & O).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Heap;rewrite Hp in Heap;injection Heap as <-.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp0))in S;rewrite Sp in S;injection S as <-.
destruct O as(_ & Hcap & Fcap & Space & _);pose proof(proj1 Blocks node In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit.
pose proof(allocated_branch_selects_child entry u node(n2w j)(saved_top fs)sp fp(path_code _ _(proj1 M)_ _ Hit)Sp Fp Space (Old top_key (saved_top fs) ltac:(discriminate)Top)En Id J ltac:(lia) Run)as Child.
rewrite w2n_n2w,N.mod_small in Child by(change(j<18446744073709551616);lia).
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;specialize(Edge j Small).
pose proof(branch_push_level entry u level (Old (strlit "level") level ltac:(discriminate)Lv)Run)as Level.
assert(Stay:forall k w,k<>strlit "idx" ->framed k(allocating_push false)=true ->has_word s k w ->has_word u k w).
{ intros k w Ne Frame V;unfold has_word;rewrite(framed_sound k _ Frame _ _ _ Run Logic.I);apply Old;assumption. }
exists j,q;cbv zeta;unfold branch_descent_state;cbv zeta.
split;[exact Small|split;[exact Edge|split;[apply leave_word;[discriminate|exact Child]|split;[apply leave_word;[discriminate|exact Level]|split;[apply leave_word;[discriminate|exact Go]|split;[apply leave_word;[discriminate|exact T]|split;[apply leave_word;[discriminate|exact(Stay (strlit "key") key ltac:(discriminate)eq_refl K)]|split;[apply leave_word;[discriminate|exact(Stay (strlit "klen") len ltac:(discriminate)eq_refl Len)]|]]]]]]]].
split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(conj StackU(conj P(conj Tab(conj Data(Keep _ _ Buf)))))].
Qed.
End Qza7e.

Module Qza7f.
Import Qz869.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4be Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz62c Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz888 Qz88c Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz89a Qz40c Qz46 Qz40a Qz89e Qz891.
Import Parameters.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c9 Qz8ce.
Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db Qz8d4 Qz8d6.
Import Qz916 Qz90e Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import Qz929 Qz8f4 Qz8f3 Qz29f.
Import Qz92b Qz92a Qz92c Qz30a Qz309 Qz54c Qz51.
Import Qza2b Qz9ed.
Import Qza2c Qz8ad Qz903.
Import Qz910 Qz911 Qz60f Qza53 Qza5b Qza58 Qz8b9 Qz8ba Qza52 Qz8a2 Qz8d3 Qz63b.
Import Qza5c Qz883.
Import Qza5d Qza69.
Import Qza6a Qza6b.

Import Qza55 Qza54 Qz92d Qza2d.
Definition delete_branch_arm:=match kind_dispatch with If _ _ (If _ _ arm)=>arm|_=>panLang.Skip end.
Lemma terminal_empty_branch_arm {F}(s t:state 64 F) node keylen:
has_word s(strlit "level")keylen ->has_word s(strlit "klen")keylen ->has_word s(strlit "node")node ->
memory s(node+n2w 168)%w=panSem.Word(n2w 0) ->evaluate(delete_branch_arm,s)=(None,t) ->
t=set_var(strlit "res")(ValWord node)s.
Proof.
intros Level Len N Cell Run.
let g:=eval hnf in delete_branch_arm in change(evaluate(g,s)=(None,t))in Run.
lazymatch type of Run with evaluate(If ?g _ _,_)=_=>assert(G:eval s g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Level,Len;cbn[ValWord asm.word_cmp];rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity);rewrite(take_true _ _ _ _ G)in Run end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s(Cmp _ ?x _)]=>set(field:=x)in * end.
cbn[eval]in Run;fold field in Run;destruct(eval s field)as[v|]eqn:Read;[|discriminate Run].
pose proof(node_field_value s node 168(n2w 0)v N Cell Read)as ->.
change(evaluate(Assign Local(strlit "res")(Var Local(strlit "node")),s)=(None,t))in Run.
exact(assign_from_word _ _ _ _ _ N Run).
Qed.
End Qza7f.
