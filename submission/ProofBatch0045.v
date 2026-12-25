From Candidate Require Import ProofBatch0000 ProofBatch0040 ProofBatch0001 ProofBatch0038 ProofBatch0002 ProofBatch0010 ProofBatch0029 ProofBatch0003 ProofBatch0025 ProofBatch0021 ProofBatch0007 ProofBatch0014 ProofBatch0011 ProofBatch0027 ProofBatch0004 ProofBatch0042 ProofBatch0006 ProofBatch0044 ProofBatch0032 ProofBatch0034 ProofBatch0028 ProofBatch0013 ProofBatch0009 ProofBatch0031 ProofBatch0023 ProofBatch0041 ProofBatch0012 ProofBatch0036 ProofBatch0008 ProofBatch0022 ProofBatch0016 ProofBatch0026 ProofBatch0024 ProofBatch0033 ProofBatch0039 ProofBatch0005 ProofBatch0037 ProofBatch0043 ProofBatch0015 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend Require wordLang.

Module Qz900.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qze3 Qz8c Qz42 Qzd4 Qz7d1 Qzf7.
Import Qz8f6 Qz698 Qz9d Qz7 Qz41a Qz1c4.
Import Qz8f8 Qz8f9 Qz1c5 Qz159 Qz4f Qz3ab.
Import Qz8fa Qz8fb Qz8fc Qz8f3 Qz44f Qz6ad Qz8eb Qz17c Qz2ac.


Import Qz3bc Qz51 Qz170 Qze7 Qz8f7 Qz150.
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
unfold limit_store_tail,Qz362.copy_tail;cbn[marked_tail prefix_target payload_header_body function_body guestFn_payload_header body].
repeat first[exact header_length_done|eapply header_length_store;[reflexivity|vm_compute;reflexivity|]|apply header_length_decl;[discriminate|]|
apply header_length_zero_alloc;[discriminate|vm_compute;reflexivity|]|apply header_length_alloc;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qz900.

Module Qz901.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz38b Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz1c2 Qze6 Qz5cf.
Import Qz38d Qz3f5 Qz1c5 Qz5d0.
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
End Qz901.

Module Qz902.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz38b Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz1c2 Qze6 Qz5cf.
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
End Qz902.

Module Qz903.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz38b Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz1c2 Qze6 Qz5cf.
Import Qz38d Qz3f5 Qz1c5 Qz5d0.
Import Qz901 Qz902.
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
End Qz903.

Module Qz904.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz38b Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz1c2 Qze6 Qz5cf.
Import Qz38d Qz3f5 Qz1c5 Qz5d0.
Import Qz901 Qz903 Qz371 Qz159 Qz9f Qz2ef.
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
End Qz904.

Module Qz905.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz38b Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz1c2 Qze6 Qz5cf.
Import Qz38d Qz3f5 Qz1c5 Qz5d0.
Import Qz901 Qz903 Qz371 Qz159 Qz9f Qz2ef.
Import alignment.
Import Qz173 Qz904 Qz698 Qz41a Qz416 Qz77b Qz378 Qz197 Qz4f6 Qz4f7 Qz7.
Definition encoded_part(i:N):exp 64:=RField i(loc "e").
Definition digest_header_call:=discard "keccak256"[encoded_part 0;encoded_part 1;loc "out"].

Import Qz4f5 Qz82 Qz55.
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
End Qz905.

Module Qz906.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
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
End Qz906.

Module Qz907.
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
Import Qz5 Qz3 Qz1 Qze7 Qz18 Qz389 Qz392 Qz38e Qz9d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz36a Qz5c8 Qz5c6 Qz5c9 Qz391 Qz38a Qz37e Qz81 Qz1c7 Qzf7 Qz4a Qzf0 Qz1c.
Import Qz5ca Qz390 Qz5cb Qz4f Qz42.
Import Qz5cc Qz5c5 Qz5c4 Qz1b5 Qz38b Qz40 Qz64 Qz19 Qz13c Qz67.
Import Qz5cd.
Import Qz5ce Qz393 Qz386 Qz9e Qz8f Qz4d Qz373 Qz1c6 Qzfd Qz1a Qz55.
Import Qz1c2 Qze6 Qz5cf.
Import Qz38d Qz3f5 Qz1c5 Qz5d0.
Import Qz901 Qz903 Qz371 Qz159 Qz9f Qz2ef.
Import alignment.
Import Qz173 Qz904 Qz698 Qz41a Qz416 Qz77b Qz378 Qz197 Qz4f6 Qz4f7 Qz7.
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
End Qz907.

Module Qz908.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz6a1 Qz5ba Qz76 Qz334 Qz2b5 Qzf0 Qz1c6 Qz74 Qz4a Qz67.
Import Qz6a2.
Import Qz362 Qz81 Qz7ce Qze0 Qz18 Qze3 Qz8c Qz42 Qzd4 Qz7d1 Qzf7.
Import Qz8f6 Qz698 Qz9d Qz7 Qz41a Qz1c4.
Import Qz8f8 Qz8f9 Qz1c5 Qz159 Qz4f Qz3ab.
Import Qz8fa Qz8fb Qz8fc Qz8f3 Qz44f Qz6ad Qz8eb Qz17c Qz2ac.


Import Qz3bc Qz51 Qz170 Qze7 Qz8f7 Qz150.

Import asm.
Import Qz900 Qz905 Qz8fe Qz906 Qzef Qz173 Qz3b5 Qz8cc Qz907.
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
End Qz908.

Module Qz909.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.


Lemma invalidation_record_field {F} (s t:state 64 F) killed p size off:
code s=guest_table ->has_word s(strlit "node")killed ->evaluate(invalidate_site,s)=(None,t) ->
w2n killed+32<dimword 64 ->w2n p+size<dimword 64 ->off+8<=size ->
(killed=p \/disjoint_intervals killed 32 p size) -> (off=0 \/32<=off) ->
memory t(p+n2w off)%w=memory s(p+n2w off)%w.
Proof.
intros C Node Run K P O Sep Fld;rewrite(proj2(invalidate_call_words s t killed C Node Run)).
destruct(decide _) as [Inside|];[|reflexivity]. exfalso;unfold disjoint_intervals in Sep.
destruct Inside as [Eq|[Eq|[Eq|[]]]];apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;destruct Sep as [->|Apart];lia.
Qed.


Import Qz3f7 Qz411.
End Qz909.

Module Qz90a.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Definition branch_pool {F} (s:state 64 F) (live:word64->Prop) (node hp st pad:word64):=
let value:=theWord(memory s(node+n2w 160)%w) in let vlen:=theWord(memory s(node+n2w 168)%w) in let ptr:=byte_align value in
sourceBase<=w2n node /\aligned 3 node /\w2n node+176<=w2n hp /\w2n hp<=w2n heap_limit /\
aligned 3 st /\aligned 3 pad /\after_workspace st pad node /\memory s node=panSem.Word(n2w 3) /\
w2n vlen<=heapEnd /\
((n2w 0<+vlen)%w=true ->memaddrs s ptr /\w2n ptr+8<=w2n hp /\after_workspace st pad ptr /\disjoint_intervals ptr 8 node 176) /\
(forall i,i<16 ->slot_at(memory s)node i<>n2w 0 ->live(slot_at(memory s)node i)) /\
(forall c,live c ->w2n c+32<=w2n hp /\after_workspace st pad c /\disjoint_intervals c 32 node 176 /\
ordinaryDomain(c+n2w 16)%w /\w2n(theWord(memory s(c+n2w 16)%w))<=heapEnd /\
((n2w 0<+vlen)%w=true ->disjoint_intervals ptr 8 c 32)) /\
(forall c d,live c ->live d ->c=d \/disjoint_intervals c 32 d 32).
Theorem branch_pool_input {F} (s:state 64 F) live node hp st pad:mapped s ->
branch_pool s live node hp st pad ->branch_input s node hp st pad.
Proof.
intros M (Base & Al & Size & Lim & As & Ap & WS & Tag & VL & Value & Members & Obj & Apart).
apply(populated_branch_input s node hp st pad M Base Al Size Lim As Ap WS Tag VL Value).
- intros i I Non;destruct(Obj _ (Members i I Non)) as (CS & CW & CA & _);auto.
- intros i I Need;pose proof(Members i I(proj1 Need)) as Live.
destruct(Obj _ Live) as (_ & _ & _ & Dom & SizeC & ValueC).
split;[exact Dom|split;[exact SizeC|split;[intros j J N;apply Apart;[exact Live|apply Members;assumption]|exact ValueC]]].
Qed.
End Qz90a.

Module Qz90b.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Definition leaf_fields:list(word64*field_source):=
[(n2w 0,field_literal(n2w 1));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0));
(n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "vptr"));(n2w 56,field_local(strlit "vlen"))].
Lemma leaf_tail_exact {F} (s t:state 64 F) base nib nlen ptr len ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(node_tail guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 1) /\ memory t(base+n2w 48)%w=panSem.Word ptr /\memory t(base+n2w 56)%w=panSem.Word len.
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") leaf_fields s t base ret Base V Run) as W.
unfold has_word in *.
split;[rewrite <-(proj1 WORD_ADD_0 base) at 1|split];
match goal with |-memory t ?a=_=>specialize(W a);cbn [leaf_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Import alignment.
Theorem fresh_leaf_layout {F} (s t:state 64 F) hp nib nlen ptr len ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
w2n len<=heapEnd ->
((n2w 0<+len)%w=true ->memaddrs s(byte_align ptr) /\ w2n(byte_align ptr)+8<=w2n hp) ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\leaf_input t(heap_next hp(n2w 64))hp.
Proof.
intros Map H Lim Nib Nlen Ptr Len Size Data Run.
assert(Sc:scalar_bindings (List.map strlit ["nib";"nlen";"vptr";"vlen"]) s).
{ intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(leaf_fresh s t hp ret (proj1 Map) H Lim Sc Run) as (Ret & End & _);split;[exact Ret|].
pose proof(evaluate_invariants _ _ _ _ Run) as (Domain & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite(proj1 Map),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact(proj1 Map)|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Ni & Nl & P & L);destruct(leaf_tail_exact entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail) as (Kind & Field & Length).
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as [Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(stored_fields_in_domain (strlit "nd") leaf_fields entry u hp ret Nd V Tail) as Valid.
assert(A48:memaddrs entry(hp+n2w 48)%w) by(apply(Valid _ (field_local(strlit "vptr")));cbn;tauto).
assert(A56:memaddrs entry(hp+n2w 56)%w) by(apply(Valid _ (field_local(strlit "vlen")));cbn;tauto).
pose proof(evaluate_invariants _ _ _ _ Tail) as (EntryDomain & _).
destruct(first_at_from_domain u ptr len) as (vf & First).
{ intros Pos;change(memaddrs u=memaddrs s) in Domain;rewrite Domain;exact(proj1(Data Pos)). }
exists ptr,len,vf;cbn [leave_local set_locals];change(memaddrs u=memaddrs s) in Domain;repeat split;try assumption;try (rewrite Domain;assumption).
- change(memaddrs u(hp+n2w 48)%w);now rewrite EntryDomain.
- change(memaddrs u(hp+n2w 56)%w);now rewrite EntryDomain.
- intro Pos;pose proof(proj2(Data Pos));lia.
Qed.
End Qz90b.

Module Qz90c.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz90b.
Lemma leaf_tail_cache {F} (s t:state 64 F) base nib nlen ptr len ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(node_tail guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") leaf_fields s t base ret Base V Run) as W.
unfold has_word in *.

match goal with |-memory t ?a=_=>specialize(W a);cbn [leaf_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Theorem allocated_leaf_cache {F} (s t:state 64 F) hp nib nlen ptr len ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(hp+n2w 16)%w=panSem.Word(n2w 0) /\memaddrs t(hp+n2w 16)%w.
Proof.
intros Map H Lim Nib Nlen Ptr Len Run.
pose proof(evaluate_invariants _ _ _ _ Run) as (Domain & _).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite(proj1 Map),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact(proj1 Map)|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Ni & Nl & P & L);pose proof(leaf_tail_cache entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail) as Cache.
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value entry f=Some(Val v)).
{ intros off f Member;repeat destruct Member as [Member|Member];try contradiction;injection Member as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(stored_fields_in_domain (strlit "nd") leaf_fields entry u hp ret Nd V Tail) as Valid.
assert(D16:memaddrs entry(hp+n2w 16)%w) by(apply(Valid _ (field_literal(n2w 0)));cbn;tauto).
pose proof(proj1(evaluate_invariants _ _ _ _ Tail)) as D;split;[exact Cache|change(memaddrs u(hp+n2w 16)%w);now rewrite D].
Qed.
End Qz90c.

Module Qz90d.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.



Definition split_slot_expr br key:exp 64:=Op Add[Var Local br;panLang.Const(n2w 32);Panop Mul[LoadByte(Var Local key);panLang.Const(n2w 8)]].
Lemma split_slot_address {F} (s:state 64 F) br key node (src:word64) i:
has_word s br node ->has_word s key src ->eval s(LoadByte(panLang.Const src))=Some(ValWord(n2w i)) ->
eval s(split_slot_expr br key)=Some(ValWord(slot_address node i)).
Proof.
intros B K Byte;assert(R:eval s(LoadByte(Var Local key))=Some(ValWord(n2w i))) by(cbn [eval] in Byte|-*;rewrite K;exact Byte).
unfold split_slot_expr;cbn [eval extra.OPT_MMAP] in R|-*;rewrite B,R.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma keep_split_byte {F} (s t:state 64 F) (k:word64):
memaddrs t=memaddrs s ->be t=be s ->memory t(byte_align k)=memory s(byte_align k) ->
eval t(LoadByte(panLang.Const k))=eval s(LoadByte(panLang.Const k)).
Proof. intros D BE W;cbn [eval ValWord];unfold mem_load_byte;rewrite D,BE,W;reflexivity. Qed.
End Qz90d.

Module Qz90e.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.

Import Qz90d Qz4bb.
Definition split_leaf_args k l v vl:list(exp 64):=[Op Add[Var Local k;panLang.Const(n2w 1)];Op Sub[Var Local l;panLang.Const(n2w 1)];Var Local v;Var Local vl].
Definition split_attach lf k l v vl:=DecCall lf One(strlit "node_new_leaf")(split_leaf_args k l v vl)
(panLang.Store(split_slot_expr(strlit "br")k)(Var Local lf)).
End Qz90e.

Module Qz90f.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.
Definition terminal_stores key ptr len:prog 64:=Seq(panLang.Store(increment key(n2w 160))(Var Local ptr))(panLang.Store(increment key(n2w 168))(Var Local len)).
End Qz90f.

Module Qz910.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.

Import Qz90d Qz4bb.
Import Qz90e Qz90f Qz44f Qz608.


Definition split_step lf k l v vl:=If(Cmp Equal(Var Local l)(panLang.Const(n2w 0)))
(terminal_stores(strlit "br") v vl)(split_attach lf k l v vl).




Definition fresh_split_pool {F} (s:state 64 F) node hp:=exists live,
branch_pool s live node hp sponge_state_address sponge_pad_address /\forall c,live c ->w2n node+176<=w2n c.
End Qz910.

Module Qz911.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz532 Qz181.
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Import Qz539 Qz54 Qz534 Qz53a.
Import byte alignment.
Import Qz53b Qz9d.
Lemma scalar_byte_store {F} (s t:state 64 F) dst rhs a w:
eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
loaded_byte t a=Some(w2w w) /\forall other,other<>a ->loaded_byte t other=loaded_byte s other.
Proof.
intros D V Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite D,V in Run.
cbn [ValWord] in Run;unfold mem_store_byte in Run;destruct(memory s(byte_align a)) as [old] eqn:Old.
destruct(classical_dec(pred_set.IN (byte_align a)(memaddrs s))) as [Dom|];[|discriminate Run].
injection Run as <-;unfold loaded_byte,mem_load_byte;cbn [memory set_memory be memaddrs];split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [|Bad];[|contradiction];destruct(classical_dec _) as [|Bad];[rewrite get_byte_set_byte by(change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [Same|];[|reflexivity];rewrite <-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply distinct_lane;congruence]]|reflexivity].
Qed.
Definition small_byte_at {F} (s:state 64 F)(addr:word64):=exists w,loaded_byte s addr=Some w /\w2n w<16.
Lemma small_store {F} (s t:state 64 F) dst rhs a w:
eval s dst=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n w<16 ->evaluate(StoreByte dst rhs,s)=(None,t) ->
small_byte_at t a /\forall b,b<>a ->small_byte_at s b ->small_byte_at t b.
Proof.
intros D V Size W;destruct(scalar_byte_store s t dst rhs a w D V W) as (Here & Keep);split.
- exists(w2w w);split;[exact Here|unfold w2w;rewrite w2n_n2w,N.mod_small;[exact Size|change(w2n w<256);lia]].
- intros b Diff (u & B & Small);exists u;rewrite Keep by exact Diff;auto.
Qed.
Lemma small_nibble_index {F} (s:state 64 F) addr:small_byte_at s addr ->
exists i,i<16 /\eval s(LoadByte(panLang.Const addr))=Some(ValWord(n2w i)).
Proof.
intros(w & Read & Small);exists(w2n w);split;[exact Small|cbn [eval ValWord];fold(loaded_byte s addr);rewrite Read;reflexivity].
Qed.
End Qz911.

Module Qz912.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz532 Qz181.
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Import Qz539 Qz54 Qz534 Qz53a.
Import byte alignment.
Import wordLang.
Import Qz911 Qz9d.
Definition nibble_op hi (w:word 64):=if hi:bool then wordLang.word_sh ast.Lsr w 4 else wordLang.word_op asm.And[w;n2w 15].
Definition nibble_test hi i:=match nibble_op hi(n2w(N.of_nat i)) with Some w=>w2n w<?16|None=>false end.
Example nibble_values_checked:forallb(nibble_test true)(List.seq 0 256) && forallb(nibble_test false)(List.seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma nibble_op_small hi w:w2n w<256 ->exists n,nibble_op hi w=Some n /\w2n n<16.
Proof.
intro Small;destruct(proj1(andb_true_iff _ _)nibble_values_checked) as [H L].
assert(Table:forallb(nibble_test hi)(List.seq 0 256)=true) by(destruct hi;assumption).
rewrite forallb_forall in Table;specialize(Table (N.to_nat(w2n w)) ltac:(apply in_seq;lia)).
unfold nibble_test in Table;rewrite N2Nat.id,n2w_w2n in Table;destruct(nibble_op hi w) as [v|];[exists v;split;[reflexivity|apply N.ltb_lt,Table]|discriminate].
Qed.
Definition nibble_expr hi k:panLang.exp 64:=if hi:bool then panLang.Shift ast.Lsr(panLang.Var Local k)(panLang.Const(n2w 4)) else panLang.Op asm.And[panLang.Var Local k;panLang.Const(n2w 15)].
Lemma byte_yields_nibble {F} (s:state 64 F) k w hi:has_word s k w ->w2n w<256 ->
exists n,eval s(nibble_expr hi k)=Some(ValWord n) /\w2n n<16.
Proof.
intros K Small;destruct(nibble_op_small hi w Small) as(n & Calc & B);exists n;split;[|exact B].
destruct hi;cbn [nibble_expr eval extra.OPT_MMAP];rewrite K;
[change(option_map ValWord (nibble_op true w)=Some(ValWord n))|change(option_map ValWord (nibble_op false w)=Some(ValWord n))];rewrite Calc;reflexivity.
Qed.
Lemma loaded_value_small {F} (s:state 64 F) e v:eval s(panLang.LoadByte e)=Some v ->exists w,v=ValWord w /\w2n w<256.
Proof.
cbn [eval];destruct(eval s e) as [[[a]| | ]|];try discriminate;lazymatch goal with |-context[match ?opt with Some _=>_ | None=>_ end]=>destruct opt as [b|] end;try discriminate.
intros [= <-];exists(w2w b);split;[reflexivity|unfold w2w;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt b) as Bound;change(w2n b<256) in Bound;[exact Bound|change(w2n b<18446744073709551616);lia]].
Qed.
End Qz912.

Module Qz913.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz532 Qz181.
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Import Qz539 Qz54 Qz534 Qz53a.
Import byte alignment.
Import Qz64 Qz9c Qz912 Qz911 Qz9d Qz362 Qz4a Qz1c.
Definition nibble_prefix {F} (s:state 64 F) dst count:=forall j,j<count ->small_byte_at s(dst+n2w j)%w.
Lemma append_nibble {F} (s t:state 64 F) dst j a rhs w:
nibble_prefix s dst j ->j<dimword 64 ->eval s a=Some(ValWord(dst+n2w j)%w) ->eval s rhs=Some(ValWord w) ->
w2n w<16 ->evaluate(StoreByte a rhs,s)=(None,t) ->nibble_prefix t dst (j+1).
Proof.
intros Old Room A V B W;destruct(small_store s t a rhs _ w A V B W) as (New & Keep).
intros i I;destruct(N.eq_dec i j) as [->|Diff];[exact New|apply Keep].
- intro E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n) in E;rewrite !w2n_n2w,!N.mod_small in E by lia;lia.
- apply Old;lia.
Qed.
Inductive nibble_pairs d:N->prog 64->Prop:=
|pairs_end:nibble_pairs d(2*d)(Assign Local(strlit "i")(increment(strlit "i")(n2w d)))
|pairs_next off key src p:key<>strlit "out" ->key<>strlit "i" ->off+2<=2*d ->nibble_pairs d(off+2)p ->
nibble_pairs d off(Dec key One(LoadByte src)(Seq(StoreByte(nibble_address off)(nibble_expr true key))
(Seq(StoreByte(nibble_address(off+1))(nibble_expr false key))p))).
Lemma guest_nibble_pairs:nibble_pairs 4 0 nibble_four_body /\nibble_pairs 1 0 nibble_one_body.
Proof. split;repeat first[apply pairs_end|eapply pairs_next;[discriminate|discriminate|lia|]]. Qed.
Lemma nibble_pairs_sound {F} d off p:nibble_pairs d off p ->forall (s t:state 64 F) dst x,
has_word s(strlit "out")dst ->has_word s(strlit "i")(n2w x) ->
2*(x+d)<=dimword 64 ->nibble_prefix s dst(2*x+off) ->evaluate(p,s)=(None,t) ->nibble_prefix t dst(2*(x+d)).
Proof.
induction 1 as [|off key src p Dk Ik Limit Pair IH];intros s t dst x D X Room Prefix Run.
- destruct(assignment_state _ _ _ _ Run) as (w & _ & ->);replace (2*(x+d)) with (2*x+2*d) by lia;exact Prefix.
- destruct(normal_decl _ _ _ _ _ _ Run) as (v & z & Read & Steps & ->).
destruct(loaded_value_small s src v Read) as (w & -> & Small).
set(entry:=set_var key(ValWord w)s) in Steps.
assert(Keys:has_word entry key w /\has_word entry(strlit "out")dst /\has_word entry(strlit "i")(n2w x)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as (K & O & I);destruct(seq_done _ _ _ _ Steps) as (u & A & Tail).
destruct(seq_done _ _ _ _ Tail) as (y & B & End).
destruct(byte_yields_nibble entry key w true K Small) as (hi & Hi & HSmall).
pose proof(append_nibble entry u dst (2*x+off) _ _ hi Prefix ltac:(lia) (nibble_address_eval entry dst x off O I) Hi HSmall A) as P1.
pose proof(store_byte_locals _ _ _ _ A) as L1;pose proof(store_byte_locals _ _ _ _ B) as L2.
assert(Keys:has_word u key w /\has_word u(strlit "out")dst /\has_word u(strlit "i")(n2w x)) by(unfold has_word;rewrite L1;auto).
destruct Keys as (Ku & Ou & Iu);destruct(byte_yields_nibble u key w false Ku Small) as (lo & Lo & LSmall).
replace (2*x+off+1) with (2*x+(off+1)) in P1 by lia.
pose proof(append_nibble u y dst (2*x+(off+1)) _ _ lo P1 ltac:(lia) (nibble_address_eval u dst x (off+1) Ou Iu) Lo LSmall B) as P2.
replace(2*x+(off+1)+1) with (2*x+(off+2)) in P2 by lia.
apply(IH y z dst x);[unfold has_word;rewrite L2;exact Ou|unfold has_word;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
End Qz913.

Module Qz914.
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
Import Qz7 Qz25 Qz7f Qzc7 Qz18 Qz20 Qzc Qz10 Qz3 Qz1 Qzb5 Qz107 Qz40 Qz5 Qz24 Qz51 Qzcb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz19 Qz17f Qz6 Qzf Qz4d Qz2.
Import Qz532 Qz181.
Import Qz533 Qz535.
Import Qz537 Qz538 Qz150 Qz42.
Import Qz539 Qz54 Qz534 Qz53a.
Import byte alignment.
Import Qz64 Qz9c Qz912 Qz911 Qz9d Qz362 Qz4a Qz1c.
Import Qz913 Qz26 Qz7 Qz8f Qz65 Qza1.
Lemma loop_nibble_prefix {F} full d p size dst:
nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->2*size<=dimword 64 ->
forall x (s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->has_word s(strlit "out")dst ->
nibble_prefix s dst(2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists y,y<=size<y+d /\cursor t(strlit "i")(strlit "n")y size /\has_word t(strlit "out")dst /\nibble_prefix t dst(2*y).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap x;remember (size-x) as rem;revert x Heqrem.
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D Prefix E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(chunk_guard_eval _ _ _ _ full x size Cur Bound Fits Unit) in E.
destruct(N.leb_spec(x+d)size) as [Go|Done];[|injection E as <-;exists x;auto].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:B.
{ pose proof(byte_assign_exit p Ordinary _ _ _ B);destruct r;contradiction || discriminate E. }
destruct Cur as (I & Narg).
assert(P:nibble_prefix u dst(2*(x+d))) by(apply(nibble_pairs_sound d 0 p Shape (dec_clock s) u dst x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(nested_stride_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B,word_add_n2w in I'.
pose proof(nested_stride_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B,(proj1 WORD_ADD_0) in D'.
pose proof(nested_stride_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B,(proj1 WORD_ADD_0) in N'.
exact(IH (size-(x+d)) ltac:(lia)(x+d) eq_refl u t Go (conj I' N') D' P E).
Qed.
Theorem key_to_nibbles_modular {F} (s t:state 64 F) dst n ret:
has_word s(strlit "out")dst ->has_word s(strlit "n")n ->w2n n+4<dimword 64 ->2*w2n n<=dimword 64 ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->nibble_prefix t dst(2*w2n n).
Proof.
intros D Narg Fits Cap E;destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & final & [= <-] & Run & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s) in Run.
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_four_body a b w eq_refl) Run) as (u & Wide & Tail).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_one_body a b w eq_refl) Tail) as (z & Narrow & Ret).
assert(DS:has_word start(strlit "out")dst) by(unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n)) by(unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(loop_nibble_prefix true 4 nibble_four_body (w2n n)dst(proj1 guest_nibble_pairs) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits Cap 0 start u ltac:(lia) Cur DS ltac:(intros j J;lia) Wide) as (x & Bound & C & Du & Data).
destruct(loop_nibble_prefix false 1 nibble_one_body (w2n n)dst(proj2 guest_nibble_pairs) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(auto) ltac:(lia) Cap x u z (proj1 Bound) C Du Data Narrow) as (y & Stop & _ & _ & Full).
assert(Eq:y=w2n n) by lia;subst y;pose proof(return_zero_state _ _ _ Ret) as ->;exact Full.
Qed.
Theorem key_to_nibbles_contents {F} (s t:state 64 F) dst n ret:
has_word s(strlit "out")dst ->has_word s(strlit "n")n ->w2n n+4<dimword 64 ->w2n dst+2*w2n n<=dimword 64 ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->nibble_prefix t dst(2*w2n n).
Proof. intros D N Fit Bound Run;exact(key_to_nibbles_modular s t dst n ret D N Fit ltac:(lia) Run). Qed.
End Qz914.

Module Qz915.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.

Import Qz8e1 Qz2f5 Qz90d Qz1c6 Qz910 Qz90e Qz44f Qza1.
Import Qz2ac Qze3 ProtectedGlobal Qz2b5 Qz1e Qz608 Qz41a.
Definition split_body:=function_body guestFn__create_branch_from_two_leaves.
End Qz915.

Module Qz916.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.

Import Qz90d Qz4bb.
Import Qz90e Qz90f Qz44f Qz608.
Import Qz910 Qz913 Qz914 Qz911 Qz915.
Definition nibble_slice {F} (s:state 64 F) (key len:word64)(floor:N):=
w2n key+w2n len<=floor /\nibble_prefix s key(w2n len).


Lemma nibble_slice_suffix {F} (s:state 64 F) key len floor off:
floor<dimword 64 ->nibble_slice s key len floor ->off<=w2n len ->
nibble_slice s (key+n2w off)%w (n2w(w2n len-off)) floor.
Proof.
intros Bound (Fit & Bytes) Off;unfold nibble_slice;rewrite w2n_n2w,N.mod_small by lia;rewrite frame_slot_offset by lia.
split;[lia|intros i I;replace ((key+n2w off)+n2w i)%w with (key+n2w(off+i))%w;[apply Bytes;lia|rewrite <-word_add_n2w;word_ring]].
Qed.
Theorem converted_key_slice {F} (s t:state 64 F) dst n floor ret:
has_word s(strlit "out")dst ->has_word s(strlit "n")n ->w2n n+4<dimword 64 ->
w2n dst+2*w2n n<=floor ->floor<dimword 64 ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->
nibble_slice t dst(n2w(2*w2n n))floor.
Proof.
intros D N Fit Cap Lim Run;unfold nibble_slice;rewrite w2n_n2w,N.mod_small by lia.
split;[exact Cap|exact(key_to_nibbles_contents s t dst n ret D N Fit ltac:(lia) Run)].
Qed.
End Qz916.

Module Qz917.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.

Import Qz90d Qz4bb.
Import Qz90e Qz90f Qz44f Qz608.
Import Qz910 Qz913 Qz914 Qz911 Qz915.
Import Qz916 Qz9d Qz4f.
Definition nibble_output_call src len dest:prog 64:=panLang.Call(Some(None,None))(strlit "key_to_nibbles")[src;len;dest].
Lemma converted_output_call {F} (s t:state 64 F) src size dest n dst floor:
code s=guest_table ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->
w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->
evaluate(nibble_output_call src size dest,s)=(None,t) ->
nibble_slice t dst(n2w(2*w2n n))floor /\globals t=globals s /\locals t=locals s.
Proof.
intros C N D Fit Room Limit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as (vs & pc & ls & sh & ret & z & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite N,D in Args;destruct(eval s src) as [v|] eqn:Read;[injection Args as <-|discriminate].
assert(Decl:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh))) in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x) in Body end.
assert(Keys:has_word entry(strlit "out")dst /\has_word entry(strlit "n")n).
{ unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as (Out & Count);split;[exact(converted_key_slice entry z dst n floor ret Out Count Fit Room Limit Body)|].
exact(conj(proj1(nibble_output_range entry z dst n ret Out Count Fit ltac:(lia) Body))eq_refl).
Qed.
End Qz917.

Module Qz918.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.

Import Qz90d Qz4bb.
Import Qz90e Qz90f Qz44f Qz608.
Import Qz910 Qz913 Qz914 Qz911 Qz915.
Import Qz916 Qz9d Qz4f.
Import Qz1c6 Qz917 Qz6d2.
Definition key_count hashed:exp 64:=if hashed:bool then panLang.Const(n2w 32) else Var Local(strlit "klen").
Definition key_capacity hashed:exp 64:=if hashed:bool then panLang.Const(n2w 64) else Panop Mul[panLang.Const(n2w 2);Var Local(strlit "klen")].
Definition encode_buffer hashed key src:prog 64:=DecCall key One(strlit "alloc")[key_capacity hashed]
(Seq(nibble_output_call src(key_count hashed)(Var Local key))
(panLang.Return(panLang.RStruct[Var Local key;key_capacity hashed]))).
Definition key_words hashed (n:word64):=if hashed:bool then 32 else w2n n.
Lemma key_size_eval {F} (s:state 64 F) hashed n:has_word s(strlit "klen")n ->
eval s(key_count hashed)=Some(ValWord(n2w(key_words hashed n))) /\eval s(key_capacity hashed)=Some(ValWord(n2w(2*key_words hashed n))).
Proof.
intros L;destruct hashed;[split;reflexivity|]. cbn [key_words key_count key_capacity eval extra.OPT_MMAP];rewrite n2w_w2n,L.
split;[reflexivity|cbn [ValWord andb list.EVERY forallb List.map pan_op option_map option.OPTION_BIND];rewrite L;change(Some(ValWord(n2w 2*n)%w)=Some(ValWord(n2w(2*w2n n))));rewrite <-word_mul_n2w,n2w_w2n;reflexivity].
Qed.
Definition encoded_key {F} (s:state 64 F) hp (bytes:N) (ret:panSem.v 64):=
let n:=n2w bytes:word64 in let next:=heap_next hp n in
ret=panSem.RStruct[ValWord hp;ValWord n] /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord next) /\
w2n next<=w2n heap_limit /\nibble_slice s hp n(w2n next).
Theorem encode_buffer_result {F} (s t:state 64 F) hp n hashed key src ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->
evaluate(encode_buffer hashed key src,s)=(Some(panSem.Return ret),t) ->encoded_key t hp(2*key_words hashed n)ret.
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n) in *;set(bytes:=2*count) in *.
destruct(key_size_eval s hashed n L) as (_ & Size);destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv & z & u & Args & Look & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Size in Args;injection Args as <-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh))) in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite alloc_lookup_fields in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(heap_alloc_return _ _ (n2w bytes) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & Room & Cap & -> & _ & G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in Tail end.
assert(Keys:has_word entry key hp /\has_word entry(strlit "klen")n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as (K & Le);destruct(key_size_eval entry hashed n Le) as (Count & _).
destruct(returning_sequence (nibble_output_call src(key_count hashed)(Var Local key)) _ entry u ret eq_refl Tail) as (y & Call & End).
assert(W:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
destruct(converted_output_call entry y src _ (Var Local key)(n2w count)hp (w2n(heap_next hp(n2w bytes))) (eq_trans Cz C) Count K ltac:(rewrite W;unfold bytes in Bound;lia) ltac:(rewrite W;exact Room) (w2n_lt _) Call) as (Slice & Gl & Loc).
assert(YK:has_word y key hp) by(unfold has_word;rewrite Loc;exact K).
assert(YL:has_word y(strlit "klen")n) by(unfold has_word;rewrite Loc;exact Le).
destruct(key_size_eval y hashed n YL) as (_ & Bytes).
rewrite evaluate_eqn in End;cbn [evaluate_body eval extra.OPT_MMAP] in End;rewrite YK,Bytes in End.
cbn [option.OPTION_BIND] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
unfold encoded_key;fold count bytes;split;[reflexivity|split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w bytes))));rewrite Gl;change(globals entry) with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|split;[exact Cap|rewrite W in Slice;exact Slice]]].
Qed.
End Qz918.

Module Qz919.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.

Import Qz90d Qz4bb.
Import Qz90e Qz90f Qz44f Qz608.
Import Qz910 Qz913 Qz914 Qz911 Qz915.
Import Qz916 Qz9d Qz4f.
Import Qz1c6 Qz917 Qz6d2.
Import Qz918 ProtectedGlobal Qz2b5 Qz5ec.
Definition secure_key_guard:=match function_body guestFn_mpt_nibble_key with Seq(If g _ _) _=>g|_=>panLang.Const(n2w 0) end.
Definition key_hash_call:prog 64:=panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "key");Var Local(strlit "klen");Var Global(strlit "mpt_hash_scratch")].
Definition encode_hash_key:=encode_buffer true(strlit "nb")(Var Global(strlit "mpt_hash_scratch")).
Definition encode_plain_key:=encode_buffer false(strlit "nb2")(Var Local(strlit "key")).
Example key_conversion_cases:function_body guestFn_mpt_nibble_key=Seq(If secure_key_guard(Seq key_hash_call encode_hash_key)panLang.Skip)encode_plain_key.
Proof. reflexivity. Qed.
Lemma encode_cannot_fall {F} (s t:state 64 F) mode k src:evaluate(encode_buffer mode k src,s)<>(None,t).
Proof.
intro Run;destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & v & z & u & _ & _ & _ & Tail & _).
destruct(seq_done _ _ _ _ Tail) as (y & Call & R).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(eval y _) as [w|];[destruct(_<=?_)|];discriminate.
Qed.
Example key_hash_preserves_heap:call_global_check (strlit "heap_ptr")(preserves_key(strlit "heap_ptr")16)key_hash_call=true.
Proof. vm_compute;reflexivity. Qed.
Theorem trie_key_encoding {F} (s t:state 64 F) hp n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "klen")n ->2*w2n n+4<dimword 64 ->
evaluate(function_body guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->
exists hashed,w2n hp+2*key_words hashed n<=w2n(heap_next hp(n2w(2*key_words hashed n))) /\
encoded_key t hp(2*key_words hashed n)ret /\exists cond,eval s secure_key_guard=Some(ValWord cond) /\hashed=negb(bool_decide(cond=n2w 0)).
Proof.
intros Code Hp Lim N Fit Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run;destruct(eval s secure_key_guard) as [[[cond]| | ]|] eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0))) eqn:Mode.
- destruct(evaluate(Seq key_hash_call encode_hash_key,s)) as [[r|] u] eqn:Secure.
2:{ destruct(seq_done _ _ _ _ Secure) as (z & Hash & Rest);exfalso;exact(encode_cannot_fall z u _ _ _ Rest). }
injection Run as -> ->;destruct(returning_sequence key_hash_call _ s t ret eq_refl Secure) as (z & Hash & Enc).
pose proof(full_globals_sound _ _ (preserves_key_sound _ 16) key_hash_call key_hash_preserves_heap s z None Code Hash) as GH.
assert(K:has_word z(strlit "klen")n) by(unfold has_word;rewrite(framed_sound _ key_hash_call eq_refl s z None Hash Logic.I);exact N).
pose proof(encode_buffer_result z t hp n true (strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret (eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp) Lim K ltac:(discriminate) ltac:(vm_compute;reflexivity) Enc) as Data.
exists true;split;[destruct Data as (_ & _ & _ & A & _);exact A|split;[exact Data|exists cond;auto]].
- rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run.
pose proof(encode_buffer_result s t hp n false (strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate) Fit Run) as Data.
exists false;split;[destruct Data as (_ & _ & _ & A & _);cbn [key_words] in A;rewrite w2n_n2w,(N.mod_small (2*w2n n)) in A by lia;exact A|split;[exact Data|exists cond;auto]].
Qed.
End Qz919.

Module Qz91a.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Definition delete_record_layout (q:word 64) (limit:N) : heap_assertion.
Proof.
refine {| cells:=fun a=>a=(q+n2w 8)%w \/ a=(q+n2w 16)%w \/ a=(q+n2w 32)%w;
holds:=fun m=>exists node,m(q+n2w 8)%w=panSem.Word node /\
((m(q+n2w 16)%w=panSem.Word(n2w 2) /\ w2n node+56<=limit) \/
(m(q+n2w 16)%w=panSem.Word(n2w 3) /\ w2n node+176<=limit /\
exists slot,m(q+n2w 32)%w=panSem.Word slot /\ w2n slot<16)) |}.
intros m m' Same (node & Value & Shape);exists node.
rewrite (Same _ (or_introl eq_refl)),(Same _ (or_intror(or_introl eq_refl))),
(Same _ (or_intror(or_intror eq_refl)));auto.
Defined.

Local Lemma record_guard_value {F}(s:state 64 F) q tag w:
has_word s top_key q ->memory s(q+n2w 16)%w=panSem.Word tag ->
eval s frame_kind_guard=Some(ValWord w) ->
w=(if bool_decide(tag=n2w 2) then n2w 1 else n2w 0).
Proof.
intros T Cell G;unfold frame_kind_guard in G.
set(e:=panLang.Load One (increment top_key(n2w 16))) in G.
cbn [eval] in G;fold e in G.
destruct(eval s e) as[v|] eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R) in G.
cbn [word_cmp ValWord] in G;destruct(bool_decide(tag=n2w 2));now injection G.
Qed.

Local Lemma record_child_address {F}(s:state 64 F) q node slot a:
has_word s top_key q ->has_word s(strlit "fnode")node ->
memory s(q+n2w 32)%w=panSem.Word slot ->eval s delete_child_addr=Some(ValWord a) ->
a=(node+n2w(32+w2n slot*8))%w.
Proof.
intros T Nn Cell A;unfold delete_child_addr in A;cbn [eval extra.OPT_MMAP] in A;fold saved_slot in A;rewrite Nn in A.
destruct(eval s saved_slot) as[v|] eqn:R;[|discriminate].
rewrite(frame_load_value _ _ _ _ _ T Cell R) in A.
change(Some(ValWord(node+(n2w 32+((slot*n2w 8)+n2w 0)))%w)=Some(ValWord a)) in A.
rewrite(proj1 WORD_ADD_0),<-(n2w_w2n slot),word_mul_n2w,word_add_n2w in A;now injection A.
Qed.

Theorem record_supplies_unwind_slots {F}(s:state 64 F) q node res fp limit:
has_word s top_key q ->has_word s(strlit "fnode")node ->has_word s(strlit "res")res ->
memory s(q+n2w 8)%w=panSem.Word node ->holds(delete_record_layout q limit)(memory s) ->
limit<=w2n fp ->unwind_slots s fp.
Proof.
intros T Nn R Cell (nd & Stored & Cases) Bound;rewrite Cell in Stored;injection Stored as <-.
exists node,res;split;[exact Nn|split;[exact R|]].
intros w G;pose proof(w2n_lt fp) as Fit.
destruct Cases as[(Tag & Room)|(Tag & Room & slot & S & Small)];
rewrite(record_guard_value _ _ _ _ T Tag G).
- change(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp).
intros;rewrite frame_slot_offset by lia;lia.
- change(forall a,eval s delete_child_addr=Some(ValWord a) ->w2n a<w2n fp).
intros a A;rewrite(record_child_address _ _ _ _ _ T Nn S A),frame_slot_offset by lia;lia.
Qed.
End Qz91a.

Module Qz91b.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Import Qz91a Qz68 Qz35b.
Definition push_record_inputs {F}(s:state 64 F) (extension:bool) limit :=
exists node,has_word s(strlit "node")node /\
if extension then w2n node+56<=limit /\ exists seg len,
has_word s(strlit "seg")seg /\ has_word s(strlit "sl")len
else w2n node+176<=limit /\ exists idx,has_word s(strlit "idx")idx /\ w2n idx<16.

Lemma installed_record_writes {F} ext(s t:state 64 F) q parent limit:
has_word s(push_key ext)q ->has_word s top_key parent ->push_record_inputs s ext limit ->
evaluate(deletion_push_body(push_key ext),s)=(None,t) ->
holds(delete_record_layout q limit)(memory t).
Proof.
intros Q T (node & Nn & Inputs) E;exists node.
destruct ext.
- destruct Inputs as(Room & seg & len & S & L).
destruct(ext_push_effect _ _ _ _ _ _ _ Q T Nn S L E) as(_ & _ & _ & Mem).
split;[|left;split;[|exact Room]];rewrite Mem,read_written_offset;try reflexivity;repeat constructor.
- destruct Inputs as(Room & idx & Iw & Cap).
destruct(branch_push_effect _ _ _ _ _ _ Q T Nn Iw E) as(_ & _ & _ & Mem).
split;[|right;split;[|split;[exact Room|exists idx;split;[|exact Cap]]]];
rewrite Mem,read_written_offset;try reflexivity;repeat constructor.
Qed.
End Qz91b.

Module Qz91c.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Import Qz91a Qz68 Qz35b.
Import Qzb3 Qz91b Qz913 Qz911.
Definition delete_key_index:exp 64:=LoadByte(Op Add [Var Local(strlit "key");Var Local(strlit "level")]).
Definition delete_index_binding:=Dec(strlit "idx") One delete_key_index (allocating_push false).
Fixpoint index_declarations(p:prog 64):list(prog 64):=
match p with
|Dec k _ _ b=>if bool_decide(k=strlit "idx") then p::index_declarations b else index_declarations b
|Seq a b|If _ a b=>index_declarations a++index_declarations b
|While _ b|DecCall _ _ _ _ b=>index_declarations b
|_=>[] end.


Lemma branch_inputs_from_key {F}(s:state 64 F) key level count node limit v:
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "node")node ->
nibble_prefix s key count ->w2n level<count ->w2n node+176<=limit ->
eval s delete_key_index=Some v ->push_record_inputs (set_var(strlit "idx")v s) false limit.
Proof.
intros K L Nn Bytes Index Room Read.
destruct(small_nibble_index s _ (Bytes _ Index)) as(i & Small & Scalar).
rewrite(n2w_w2n level) in Scalar.
unfold delete_key_index in Read;cbn [eval extra.OPT_MMAP] in Read;rewrite K,L in Read.
change(eval s(LoadByte(panLang.Const (key+(level+n2w 0))%w))=Some v) in Read.
rewrite(proj1 WORD_ADD_0),Scalar in Read;injection Read as <-.
exists node;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn|].
split;[exact Room|exists(n2w i);split].
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite w2n_n2w,N.mod_small;[exact Small|change(i<18446744073709551616);lia].
Qed.
End Qz91c.

Module Qz91d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import lemmas.
Import asm.
Import Qz2d0 Qz35c Qzb3.
Definition delete_match_guard:=Cmp Lower (Var Local(strlit "pl"))(Var Local(strlit "sl")):exp 64.
Definition extension_choice:=If delete_match_guard (Assign Local(strlit "res")(Var Local(strlit "node")))(allocating_push true).
Definition delete_prefix_binding:=DecCall(strlit "pl")One(strlit "common_prefix_length")insertion_prefix_args extension_choice.
Definition extension_push_mark(p:prog 64):=match p with DecCall k _ f [panLang.Const w] (Seq(panLang.Store _(Var Local src)) _)=>
bool_decide(k=strlit "fr") &&bool_decide(f=strlit "scratch_alloc") &&bool_decide(w=n2w 40) &&bool_decide(src=strlit "top")|_=>false end.
Example delete_extension_route:unique_route [binding_tail;conditional_no] extension_push_mark delete_prefix_binding (allocating_push true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_extension_level {F}(start s:state 64 F) key level len seg sl:
code start=guest_table ->reached Qz1e.entry_call start(allocating_push true)s ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->w2n level<=w2n len ->
w2n level+w2n sl<=w2n len.
Proof.
intros C At K Le L Seg Sl Cap.
destruct(recover_route _ _ _ _ _ _ delete_extension_route C At) as(st & Site & Path).
pose proof(path_code _ _ C _ _ Site) as Cs.
destruct Path as(q & u & [= <-] & B & q2 & fin & [= <-] & Cond & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_extension_route Cs B)
as(pc & ls & rt & val & z & Enter & Exec & ->).
inversion Cond;subst.
match goal with G:eval _ delete_match_guard=Some(ValWord ?b), H:(if negb _ then _ else _)=_ |- _=>
destruct(negb(bool_decide(b=n2w 0))) eqn:Side in H;[discriminate H|] end.
unfold has_word in K,Le,L,Seg,Sl;cbn [set_var set_locals locals] in K,Le,L,Seg,Sl;rewrite FLOOKUP_UPDATE in K,Le,L,Seg,Sl.
destruct(insertion_matched_prefix st z pc ls rt val seg sl key level len Cs Seg Sl K Le L Enter Exec)
as(pl & -> & Wsl & Wlen).
rewrite word_sub_w2n in Wlen by(apply WORD_LS;lia).
change(has_word st(strlit "sl")sl) in Sl.
match goal with G:eval _ delete_match_guard=_ |- _=>rename G into Guard end.
unfold delete_match_guard in Guard;cbn [eval set_var set_locals locals] in Guard;rewrite !FLOOKUP_UPDATE in Guard.
change((match FLOOKUP(locals st)(strlit "sl") with Some(panSem.Val(panSem.Word y))=>Some(ValWord(if (pl<+y)%w then n2w 1 else n2w 0))|_=>None end)=Some(ValWord w)) in Guard.
rewrite Sl in Guard;change(Some(ValWord(if (pl<+sl)%w then n2w 1 else n2w 0))=Some(ValWord w)) in Guard;rewrite word_lo_w2n in Guard;destruct(N.ltb_spec(w2n pl)(w2n sl));[injection Guard as <-;discriminate Side|lia].
Qed.
End Qz91d.

Module Qz91e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz91c Qz35c Qz91b Qz32a Qz31f Qz2d2 Qz913.
Definition index_marker(p:prog 64):=match p with Dec k _ (LoadByte _) (DecCall fr _ f _ _)=>
bool_decide(k=strlit "idx") &&bool_decide(fr=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Definition terminal_choice:=Eval vm_compute in hd panLang.Skip (guest_sites(immediate_mark index_marker)Qz1e.entry_call).
Example delete_terminal_route:unique_route [conditional_no] index_marker terminal_choice delete_index_binding.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_delete_index_room {F}(start s:state 64 F) level len:
code start=guest_table ->reached Qz1e.entry_call start delete_index_binding s ->
has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
w2n level<=w2n len ->w2n level<w2n len.
Proof.
intros C At Lv Kl Cap;destruct(recover_route _ _ _ _ _ _ delete_terminal_route C At) as(st & Site & q & u & [= <-] & Edge & _ & <-).
inversion Edge;subst.
match goal with H:(if negb(bool_decide(?b=n2w 0)) then _ else _)=_ |- _=>destruct(negb(bool_decide(b=n2w 0))) eqn:Side in H;[discriminate H|] end.
pose proof(compare_locals _ _ _ _ _ Lv Kl) as G.
match goal with H:eval _ (Cmp _ _ _)=Some(ValWord _) |- _=>rewrite G in H;destruct(bool_decide(level=len)) eqn:Same;[injection H as <-;discriminate Side|] end.
assert(level<>len) by(intro Eq;subst;rewrite bool_decide_eq_true_2 in Same by reflexivity;discriminate).
assert(w2n level<>w2n len) by(intro Eq;apply H;rewrite <-(n2w_w2n level),<-(n2w_w2n len),Eq;reflexivity).
lia.
Qed.
End Qz91e.

Module Qz91f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import lemmas.
Import Qz1c Qz35c Qz35b Qz40 Qz42 Qz64 Qz51 Qz26 Qz1 Qz91d.
Definition ext_advance {F}(p:prog 64):=forall(s t:state 64 F) level sl,
has_word s(strlit "level")level ->has_word s(strlit "sl")sl ->
evaluate(p,s)=(None,t) ->has_word t(strlit "level")(level+sl)%w.
Lemma before_ext_advance {F} p q:framed(strlit "level")p=true ->framed(strlit "sl")p=true ->
@ext_advance F q ->@ext_advance F (Seq p q).
Proof.
intros Fl Fs Next s t level sl L S E;destruct(seq_done _ _ _ _ E) as(mid & First & Tail).
apply(Next mid t level sl);[unfold has_word;rewrite(framed_sound _ _ Fl _ _ _ First I);exact L|
unfold has_word;rewrite(framed_sound _ _ Fs _ _ _ First I);exact S|exact Tail].
Qed.
Lemma ext_push_suffix {F}:@ext_advance F (deletion_push_body(push_key true)).
Proof.
let p:=eval hnf in (deletion_push_body(push_key true)) in change(@ext_advance F p).
repeat first [apply before_ext_advance;[reflexivity|reflexivity|]].
intros s t level sl L S E;destruct(seq_done _ _ _ _ E) as(mid & Step & End).
destruct(assignment_state _ _ _ _ Step) as(v & Read & ->).
cbn [eval OPT_MMAP] in Read;rewrite L,S in Read.
change(Some(ValWord(level+(sl+n2w 0))%w)=Some v) in Read;rewrite(proj1 WORD_ADD_0) in Read;injection Read as <-.
unfold has_word;lazymatch type of End with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "level") p eq_refl _ _ _ End I) end.
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem ext_push_level {F}:@ext_advance F (allocating_push true).
Proof.
intros s t level sl L S E;destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & _ & _ & _ & Run & ->).
apply leave_word;[discriminate|].
lazymatch type of Run with evaluate(_,?en)=_=>apply(ext_push_suffix en u level sl) end;
try exact Run;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
Theorem branch_push_level {F}(s t:state 64 F) level:
has_word s(strlit "level")level ->evaluate(allocating_push false,s)=(None,t) ->
has_word t(strlit "level")(level+n2w 1)%w.
Proof.
intros L E;pose proof(nested_stride_sound (strlit "level")(allocating_push false) 1 eq_refl s level L) as Step.
now rewrite E in Step.
Qed.
End Qz91f.

Module Qz920.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Definition cursor_step {F}(start:state 64 F) keys (p:prog 64):=
forall s t key len level,reached Qz1e.entry_call start p s ->Qz380.word_locals keys s ->
has_word s(strlit "key")key ->has_word s(strlit "klen")len ->has_word s(strlit "level")level ->w2n level<=w2n len ->
evaluate(p,s)=(None,t) ->exists j,has_word t(strlit "level")j /\w2n j<=w2n len.
Lemma cursor_framed {F}(start:state 64 F) keys p:framed(strlit "level")p=true ->cursor_step start keys p.
Proof. intros Ok s t key len level At Words K L Lv B E;exists level;split;[unfold has_word;rewrite(framed_sound _ _ Ok _ _ _ E I);exact Lv|exact B]. Qed.
Lemma cursor_seq {F}(start:state 64 F) keys a b:
forallb(fun k=>framed k a)(strlit "key"::strlit "klen"::keys)=true ->
cursor_step start keys a ->cursor_step start keys b ->cursor_step start keys (Seq a b).
Proof.
intros Fr A B s t key len level At W K L Lv Room E;cbn [forallb] in Fr;apply Bool.andb_true_iff in Fr as(Fk & Fr);apply Bool.andb_true_iff in Fr as(Fl & Fw).
destruct(seq_done _ _ _ _ E) as(u & First & Last).
destruct(A s u key len level (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) W K L Lv Room First) as(j & J & Cap).
eapply(B u t key len j);[eapply reached_child;[exact At|apply seq_right_run;exact First]| | | |exact J|exact Cap|exact Last].
- intros k In;destruct(W k In) as(v & V);exists v;unfold has_word;rewrite(framed_sound k a (proj1(List.forallb_forall _ _) Fw k In) _ _ _ First I);exact V.
- unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ First I);exact K.
- unfold has_word;rewrite(framed_sound _ _ Fl _ _ _ First I);exact L.
Qed.
Lemma cursor_if {F}(start:state 64 F) keys g a b:
cursor_step start keys a ->cursor_step start keys b ->cursor_step start keys (If g a b).
Proof.
intros A B s t key len level At W K L Lv Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| |]|] eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G)) as Ch;destruct(negb _);
[exact(A _ _ _ _ _ Ch W K L Lv Room E)|exact(B _ _ _ _ _ Ch W K L Lv Room E)].
Qed.
Definition cursor_fresh k:=k<>strlit "key" /\k<>strlit "klen" /\k<>strlit "level".
Lemma cursor_decl {F}(start:state 64 F) keys k e p:cursor_fresh k ->
(forall(s:state 64 F) v,eval s e=Some v ->exists w,v=ValWord w) ->
cursor_step start (k::keys)p ->cursor_step start keys (Dec k One e p).
Proof.
intros(Dk & Dl & Dj) Scalar Next s t key len level At W K L Lv Cap E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & u & Read & Ch & Run & ->).
destruct(Scalar s v Read) as(w & ->).
destruct(Next _ _ key len level Ch (word_locals_bind keys s k w W)
(bind_other _ _ _ _ _ Dk K)(bind_other _ _ _ _ _ Dl L)(bind_other _ _ _ _ _ Dj Lv) Cap Run) as(j & J & Bound).
exists j;split;[exact(leave_word s u k _ _ Dj J)|exact Bound].
Qed.
Lemma cursor_binding {F}(start:state 64 F) keys k f args p:cursor_fresh k ->
cursor_step start (k::keys)p ->cursor_step start keys (DecCall k One f args p).
Proof.
intros(Dk & Dl & Dj) Next s t key len level At W K L Lv Cap E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E];destruct(lookup_code _ _ _) as[[pc[ls rt]]|] eqn:Look;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[r|]z] eqn:Run;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Test;[|discriminate E];apply Bool.andb_true_iff in Test as(Sh & Rt);apply bool_decide_spec in Sh,Rt.
destruct(evaluate(p,_)) as[o u] eqn:Tail;injection E as -> <-.
assert(Enter:Qz81.entry_call s f args pc ls rt) by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run Sh Rt)) as Ch.
destruct(shaped_one _ Sh) as(w & ->);set(saved:=set_locals(locals s)z) in *.
destruct(Next _ _ key len level Ch (word_locals_bind keys saved k w W)
(bind_other saved _ _ _ _ Dk K)(bind_other saved _ _ _ _ Dl L)(bind_other saved _ _ _ _ Dj Lv) Cap Tail) as(j & J & Bound).
exists j;split;[exact(leave_word s u k _ _ Dj J)|exact Bound].
Qed.
End Qz920.

Module Qz921.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition setter_body:=function_body guestFn_mpt_set.
Definition delete_args:list(exp 64):=[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));Const(n2w 0)].
Definition setter_delete:prog 64:=panLang.Call(Some(Some(Local,strlit "root"),None))(strlit "_mpt_delete_node")delete_args.
Definition calls_named f(p:prog 64):=match p with panLang.Call _ n _=>bool_decide(n=f)|_=>false end.
Definition delete_arm_path:=[binding_tail;declaration_tail;seq_first;conditional_yes].
Example delete_arm_origin:unique_route delete_arm_path (calls_named(strlit "_mpt_delete_node")) setter_body setter_delete.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition conversion_start {F}(s:state 64 F):=exists hp n,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n heap_limit /\
has_word s(strlit "klen")n /\2*w2n n+4<dimword 64.
Definition setter_encoded_key {F}(s:state 64 F):=exists key len floor,
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) /\nibble_slice s key len floor /\floor<=w2n heap_limit.

Theorem delete_arm_encoded_key {F}(start s:state 64 F):
code start=guest_table ->(forall st,reached Qz1e.entry_call start setter_body st ->conversion_start st) ->
reached Qz1e.entry_call start setter_delete s ->setter_encoded_key s.
Proof.
intros C Input At.
destruct(recover_route _ _ _ _ _ _ delete_arm_origin C At) as(st & Site & Path).
destruct(Input st Site) as(hp & n & Hp & Lim & K & Fit).
pose proof(path_code _ _ C _ _ Site) as Cs.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & Decl & p3 & st3 & [= <-] & SeqEdge & p4 & st4 & [= <-] & Cond & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_arm_origin Cs Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite K in Args.
destruct(FLOOKUP(locals st)(strlit "m")) as[m|];[|discriminate Args].
destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_key_encoding entry z hp n val Cs Hp Lim En Fit Exec) as(mode & _ & Eq & _).
destruct Eq as(-> & _ & Cap & Slice).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all: try match goal with H: (if ?b then _ else _)=_ |- _=>destruct b in H;[|discriminate H] end.
all: eexists;eexists;eexists;split;[cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact(conj Slice Cap)].
Qed.
End Qz921.

Module Qz922.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz31f Qz327 Qz32a Qz318 Qz31e.
Definition invokes_name f(p:prog 64):=match p with panLang.Call _ n _|DecCall _ _ n _ _=>bool_decide(n=f)|_=>false end.
Definition called_once marker f site:=
origins_checked marker no_origin (fun n=>bool_decide(n=f)) /\
excludes_site(disallowed_parent marker no_origin)(fun _=>true)Qz1e.entry_call=true /\
marker Qz1e.entry_call=false /\guest_sites(invokes_name f)Qz1e.entry_call=[site].
Lemma unique_guest_call {F} marker f site body(start en:state 64 F):
called_once marker f site ->marker body=true ->code start=guest_table ->
reached Qz1e.entry_call start body en ->
exists caller args ls rt,reached Qz1e.entry_call start site caller /\
calls_here site f args /\Qz81.entry_call caller f args body ls rt /\en=set_locals ls(dec_clock caller).
Proof.
intros((D & Parents) & Allowed & Off & Sites) Mark C At.
destruct(reached_incoming _ _ _ D Parents Qz1e.entry_call start en body C Allowed Off At Mark)
as(p & s & Seen & _ & [Bad|(n & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst n.
assert(Inv:invokes_name f p=true) by(destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity).
pose proof(reached_selected _ _ _ _ _ C Seen Inv) as Only;rewrite Sites in Only;destruct Only as[<-|[]];eauto 8.
Qed.
Definition delete_wrapper:=function_body guestFn__mpt_delete_node.
Definition delete_body_call:=match delete_wrapper with DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq p _)))=>p|_=>panLang.Skip end.
Definition wrapper_edges:=[binding_tail;declaration_tail;declaration_tail;seq_first].
Definition wrapper_marker:=path_mark wrapper_edges(invokes_name(strlit "_mpt_delete_node_body")).
Definition inner_marker(p:prog 64):=match p with Dec a _ _ (Dec b _ _ (Dec c _ _ (Seq (While _ _) _)))=>
bool_decide(a=strlit "top") &&bool_decide(b=strlit "res") &&bool_decide(c=strlit "go")|_=>false end.
Definition delete_wrapper_call:=match function_body guestFn_mpt_set with DecCall _ _ _ _ (Dec _ _ _ (Seq(If _ p _) _))=>p|_=>panLang.Skip end.
Example wrapper_single_call:called_once wrapper_marker (strlit "_mpt_delete_node") delete_wrapper_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_single_call:called_once inner_marker (strlit "_mpt_delete_node_body") delete_body_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example body_call_route:unique_route wrapper_edges(invokes_name(strlit "_mpt_delete_node_body")) delete_wrapper delete_body_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz922.

Module Qz923.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88a Qz921 Qz922 Qz42 Qz18.
Definition delete_entry_key {F}(s:state 64 F):=exists key len floor,
has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")(n2w 0) /\nibble_slice s key len floor /\floor<=w2n heap_limit.
Definition delete_formals:=List.map(fun k=>(strlit k,One))["node";"key";"klen";"level"].
Example delete_wrapper_decl:FLOOKUP guest_table(strlit "_mpt_delete_node")=Some(delete_formals,(delete_wrapper,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma setter_passes_key {F}(s:state 64 F) ls rt:
code s=guest_table ->setter_encoded_key s ->
Qz81.entry_call s(strlit "_mpt_delete_node")delete_args delete_wrapper ls rt ->
delete_entry_key(set_locals ls(dec_clock s)).
Proof.
intros C (key & len & floor & Pair & Slice) (vs & Args & Look & Tick).
cbn [delete_args OPT_MMAP eval] in Args;rewrite Pair in Args.
destruct(FLOOKUP(locals s)(strlit "root")) as[v|];[|discriminate Args].
change(Some [v;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
exists key,len,floor;unfold has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.

Theorem reached_wrapper_key {F}(start en:state 64 F):code start=guest_table ->
(forall s,reached Qz1e.entry_call start setter_delete s ->setter_encoded_key s) ->
reached Qz1e.entry_call start delete_wrapper en ->delete_entry_key en.
Proof.
intros C Enc At;destruct(unique_guest_call _ _ _ delete_wrapper start en wrapper_single_call eq_refl C At)
as(s & args & ls & rt & Site & (_ & A) & Enter & ->).
change(delete_args=args) in A;subst args.
exact(setter_passes_key s ls rt (path_code _ _ C _ _ Site)(Enc s Site) Enter).
Qed.

Lemma wrapper_passes_mark {F}(s t:state 64 F):
code s=guest_table ->delete_entry_key s ->
follows_route wrapper_edges delete_wrapper s delete_body_call t ->delete_entry_key t.
Proof.
intros C (key & len & floor & K & L & Le & Slice) Path.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & D1 & p3 & st3 & [= <-] & D2 & p4 & st4 & [= <-] & SeqEdge & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "scratch_mark")=Some([],(function_body guestFn_scratch_mark,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z)) in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:exists key,len,floor;split;[|split;[|split]];try exact Slice;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End Qz923.

Module Qz924.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz2ac Qz8c6 Qz6a5 Qz8c5 Qz6a6 Qz6a8 Qz8f.
Import Qz921 Qz922 Qz327 Qz31f Qz6d6.
Definition setter_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nk") &&bool_decide(f=strlit "mpt_nibble_key")|_=>false end.
Example setter_writers_exclusion:forallb(excluded_entry setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example setter_init_exclusion:forallb(excluded_entry setter_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem setter_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
setter_site p=true ->reached Qz1e.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach setter_site init_only setter_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel setter_site setter_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Example setter_call_origins:origins_checked (Qz3b8.path_mark delete_arm_path (calls_named(strlit "_mpt_delete_node"))) no_origin(fun f=>bool_decide(f=strlit "mpt_set")).
Proof. vm_compute;split;reflexivity. Qed.
Example setters_are_statements:forallb(excluded_entry(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end)(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reached_setter_conversion {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_body st ->conversion_start st.
Proof.
intros M Base Site;destruct(setter_site_heap start st setter_body M Base eq_refl Site) as(hp & Hp & Low & High & Al).
destruct setter_call_origins as(D & Parents).
destruct(reached_incoming _ _ _ D Parents Qz1e.entry_call start st setter_body (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & u & Seen & _ & [Bad|(f & args & ls & rt & Name & Call & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach _ _ setters_are_statements Qz1e.entry_call start p u (proj1 M) eq_refl Seen) as No.
destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> ->].
- match type of Seen with reached _ _ (panLang.Call ?kind _ ?args) _=>
destruct(installed_setter_arguments start u kind args setter_body ls rt (proj1 M) Seen Enter) as(n & K & Bound) end.
exists hp,n;split;[exact Hp|split;[exact High|split;[exact K|change(2*w2n n+4<18446744073709551616);lia]]].
- discriminate No.
Qed.
Theorem reached_delete_key_pair {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start setter_delete s ->setter_encoded_key s.
Proof. intros M B;apply(delete_arm_encoded_key start s (proj1 M));intros;now apply(reached_setter_conversion start). Qed.
End Qz924.

Module Qz925.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz31e Qz922 Qz923 Qz924 Qz18.
Import Parameters.
Lemma inner_delete_arguments {F}(s:state 64 F) args ls rt:
calls_here delete_body_call(strlit "_mpt_delete_node_body")args ->
code s=guest_table ->delete_entry_key s ->
Qz81.entry_call s(strlit "_mpt_delete_node_body")args(function_body guestFn__mpt_delete_node_body)ls rt ->
delete_entry_key(set_locals ls(dec_clock s)).
Proof.
intros (_ & <-) C (key & len & floor & K & L & Lv & Slice) (vs & Args & Look & Tick).
cbn [OPT_MMAP eval] in Args;rewrite K,L,Lv in Args.
destruct(FLOOKUP(locals s)(strlit "node")) as[node|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
exists key,len,floor;unfold has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|exact Slice]]].
Qed.

Theorem reached_delete_entry_key {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(function_body guestFn__mpt_delete_node_body)en ->delete_entry_key en.
Proof.
intros M Base At.
destruct(unique_guest_call _ _ _ (function_body guestFn__mpt_delete_node_body) start en body_single_call eq_refl (proj1 M) At)
as(s & args & ls & rt & Site & Call & Enter & ->).
destruct(recover_route _ _ _ _ _ _ body_call_route (proj1 M) Site) as(w & Wrapper & Route).
pose proof(reached_wrapper_key start w (proj1 M) (fun s=>reached_delete_key_pair start s M Base) Wrapper) as Key.
exact(inner_delete_arguments _ _ _ _ Call (path_code _ _ (proj1 M) _ _ Site)
(wrapper_passes_mark _ _ (path_code _ _ (proj1 M) _ _ Wrapper) Key Route) Enter).
Qed.
End Qz925.

Module Qz926.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz19 Qz7c Qz1c5 Qz4a Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Lemma cursor_ext_push {F}(start:state 64 F) keys:
code start=guest_table ->List.In(strlit "seg")keys ->List.In(strlit "sl")keys ->
cursor_step start keys (allocating_push true).
Proof.
intros C Is Il s t key len level At W K L Lv Cap E;destruct(W _ Is) as(seg & S);destruct(W _ Il) as(sl & Sl).
pose proof(reached_extension_level start s key level len seg sl C At K Lv L S Sl Cap) as Fits.
exists(level+sl)%w;split;[exact(ext_push_level s t level sl Lv Sl E)|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[exact Fits|pose proof(w2n_lt len);lia].
Qed.
Lemma cursor_branch_read {F}(start:state 64 F) keys:
code start=guest_table ->cursor_step start keys delete_index_binding.
Proof.
intros C s t key len level At W K L Lv Cap E.
pose proof(reached_delete_index_room start s level len C At Lv L Cap) as Fit.
destruct(normal_decl _ _ _ _ _ _ E) as(v & u & Read & Run & ->).
exists(level+n2w 1)%w;split.
- apply(leave_word s u (strlit "idx")(strlit "level") _ ltac:(discriminate));exact(branch_push_level _ u level (bind_other s (strlit "idx") v (strlit "level") level ltac:(discriminate) Lv) Run).
- rewrite frame_slot_offset by(pose proof(w2n_lt len);lia);lia.
Qed.
Theorem delete_row_cursor {F}(start:state 64 F):code start=guest_table ->cursor_step start [] erase_step.
Proof.
intros C;unfold erase_step,outer_step;cbn [first_loop function_body guestFn__mpt_delete_node_body body].
repeat first
[apply cursor_framed;reflexivity
|apply cursor_ext_push;[exact C|cbn;tauto|cbn;tauto]
|apply cursor_branch_read;exact C
|apply cursor_seq;[reflexivity| |]
|apply cursor_if
|apply cursor_decl;[unfold cursor_fresh;repeat split;discriminate|intros;eapply scalar_load_word;eassumption|]
|apply cursor_binding;[unfold cursor_fresh;repeat split;discriminate|]].
Qed.
End Qz926.

Module Qz927.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qz77f.
Definition witness_observer(p:prog 64):=transaction_array_mark p || match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "decode_host_input")||bool_decide(f=strlit "nodedb_build")|_=>false end.
Definition before_database_calls(f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit
["mem_init";"sha256_init";"keccak_init";"ssz_init";"alloc";"trap_with";"mpt_init";"memzero";"memcpy";"keccak256";"keccak_absorb_block";"keccak_f1600"]).
Example witness_observer_checked:
List.forallb(excluded_entry witness_observer before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry witness_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_witness_site {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site witness_observer before_database_calls a=true ->
witness_observer p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 witness_observer_checked) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Definition startup_mpt_state {F}(start:state 64 F):=
List.fold_left(fun s p=>snd(evaluate(p,s)))[first_initializer;sha_start;sponge_start;mpt_ssz_start;mpt_start]
(set_locals FEMPTY(dec_clock start)).
Theorem installed_mpt_scratch {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->witness_observer p=true ->reached Qz1e.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ allocated_through(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_witness_site first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_witness_site sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_witness_site sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_witness_site mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_witness_site mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_scratch d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable witness_observer (proj2 witness_observer_checked) p u T5 Mark) as(Val & Span).
exists out;split;[|auto].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz927.

Module Qz928.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz924 Qz44f Qz41a.
Example setter_scratch_checks:
List.forallb(excluded_entry setter_site before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry setter_site writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_setter_site {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site setter_site before_database_calls a=true ->
setter_site p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 setter_scratch_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem setter_scratch_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->setter_site p=true ->reached Qz1e.entry_call start p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier /\exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ allocated_through(w2n out+40)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_setter_site first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_setter_site sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_setter_site sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_setter_site mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_setter_site mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_scratch d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable setter_site (proj2 setter_scratch_checks) p u T5 Mark) as(Val & Span).
split;[exact(fixed_runtime_scratch_layout entry a b c M0 Base Mem Sha Sponge p u T3)|exists out;split;[|auto]].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz928.

Module Qz929.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.

Import Qz90d Qz4bb.
Import Qz90e Qz90f Qz44f Qz608.
Import Qz910 Qz913 Qz914 Qz911 Qz915.
Import Qz916 Qz9d Qz4f.
Import Qz1c6 Qz6d2.
Import Qz918 Qz917 Qz88a.
Lemma converted_output_footprint {F} (s t:state 64 F) src size dest n dst floor:
code s=guest_table ->eval s size=Some(ValWord n) ->eval s dest=Some(ValWord dst) ->
w2n n+4<dimword 64 ->w2n dst+2*w2n n<=floor ->floor<dimword 64 ->
evaluate(nibble_output_call src size dest,s)=(None,t) ->
unchanged_around_bytes s t (w2n dst)(2*w2n n).
Proof.
intros C N D Fit Room Limit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as (vs & pc & ls & sh & ret & z & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite N,D in Args;destruct(eval s src) as [v|] eqn:Read;[injection Args as <-|discriminate].
assert(Decl:FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "key_to_nibbles")[v;ValWord n;ValWord dst]=Some(pc,(ls,sh))) in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite Decl in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x) in Body end.
assert(Keys:has_word entry(strlit "out")dst /\has_word entry(strlit "n")n).
{ unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Keys as(Out & Count);exact(proj2(nibble_output_range entry z dst n ret Out Count Fit ltac:(lia) Body)).
Qed.
Theorem encode_buffer_footprint {F} (s t:state 64 F) hp n hashed key src ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "klen")n ->key<>strlit "klen" ->2*key_words hashed n+4<dimword 64 ->
evaluate(encode_buffer hashed key src,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t (w2n hp)(2*key_words hashed n).
Proof.
intros C Hp Lim L Diff Bound Run;set(count:=key_words hashed n) in *;set(bytes:=2*count) in *.
destruct(key_size_eval s hashed n L) as (_ & Size);destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & rv & z & u & Args & Look & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Size in Args;injection Args as <-.
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w bytes)]=Some(pc,(ls,sh))) in Look.
rewrite C in Look;unfold lookup_code in Look;rewrite alloc_lookup_fields in Look. destruct(_ && _)%bool in Look. 2:discriminate Look. injection Look as E1 E2 E3. subst pc ls sh.
apply(heap_alloc_return _ _ (n2w bytes) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w bytes:word64)))(strlit "n")=Some(ValWord(n2w bytes)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & Room & Cap & -> & AllocMem & G);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite Hp in Old;injection Old as <-.
specialize(Room Lim);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in Tail end.
assert(Keys:has_word entry key hp /\has_word entry(strlit "klen")n).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as (K & Le);destruct(key_size_eval entry hashed n Le) as (Count & _).
destruct(returning_sequence (nibble_output_call src(key_count hashed)(Var Local key)) _ entry u ret eq_refl Tail) as (y & Call & End).
assert(W:w2n(n2w count:word64)=count) by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold bytes in Bound;lia]).
pose proof(converted_output_footprint entry y src _ (Var Local key)(n2w count)hp (w2n(heap_next hp(n2w bytes))) (eq_trans Cz C) Count K ltac:(rewrite W;unfold bytes in Bound;lia) ltac:(rewrite W;exact Room) (w2n_lt _) Call) as DiffMem.
apply return_state in End;subst u;intros a Outside;change(memory y a=memory s a);rewrite DiffMem.
- change(memory z a=memory s a);rewrite AllocMem;reflexivity.
- rewrite W;exact Outside.
Qed.
End Qz929.

Module Qz92a.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import alignment.
Import Qz43c Qz43e Qz378 Qz414 Qz422.
Import HostMemory.
Import SourceSemantics.
Import Qz40c Qz3ab Qz335 Qz5de Qz5df Qz5e7 Qz5e8 Qz5e4 Qz5e5 Qz5e9 Qz426.
Import Qz5ea Qz40d Qz5e6 Qz3e8.

Import Qz5eb Qz425 Qz42b Qz42a Qz422 Qz421.

Import Qz5ec.
Import list.
Import Qz5ed Qz5eb Qz5de Qz43e.
Import Qz909 Qz425 Qz421.
Import Qz90a Qz90c.

Import Qz90d Qz4bb.
Import Qz90e Qz90f Qz44f Qz608.
Import Qz910 Qz913 Qz914 Qz911 Qz915.
Import Qz916 Qz9d Qz4f.
Import Qz1c6 Qz917 Qz6d2.
Import Qz918 ProtectedGlobal Qz2b5 Qz5ec.
Import Qz919 Qz929 Qz378 Qz698 Qz416 Qz41a Qz414.
Theorem key_conversion_frame {F}(s t:state 64 F) hp n ret st pad frontier out frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "klen")n ->2*w2n n+4<dimword 64 ->
keccak_scratch_layout s st pad frontier ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->
w2n out+32<=dimword 64 ->(forall a,cells frame a ->w2n a+8<=w2n hp) ->
hash_permissions frame st pad out ->holds frame(memory s) ->
evaluate(function_body guestFn_mpt_nibble_key,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Code Hp Lim N Fit (St & Pad & As & Ap & Rst & Rpad) Output Room Protect HashOK Own Run;rewrite key_conversion_cases in Run.
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run;destruct(eval s secure_key_guard) as [[[cond]| | ]|] eqn:Guard;try discriminate Run.
destruct(negb(bool_decide(cond=n2w 0))) eqn:Mode.
- destruct(evaluate(Seq key_hash_call encode_hash_key,s)) as [[r|] u] eqn:Secure.
2:{ destruct(seq_done _ _ _ _ Secure) as (z & Hash & Rest);exfalso;exact(encode_cannot_fall z u _ _ _ Rest). }
injection Run as -> ->;destruct(returning_sequence key_hash_call _ s t ret eq_refl Secure) as (z & Hash & Enc).
pose proof(full_globals_sound _ _ (preserves_key_sound _ 16) key_hash_call key_hash_preserves_heap s z None Code Hash) as GH.
assert(K:has_word z(strlit "klen")n) by(unfold has_word;rewrite(framed_sound _ key_hash_call eq_refl s z None Hash Logic.I);exact N).
assert(OwnZ:holds frame(memory z)).
{ apply(word_keccak_call_frame s z (Var Local(strlit "key"))(Var Local(strlit "klen"))(Var Global(strlit "mpt_hash_scratch")) st pad out n Code St Pad Output N As Ap ltac:(pose proof(w2n_lt pad);lia) ltac:(pose proof(w2n_lt frontier);lia) Room Hash);assumption. }
pose proof(encode_buffer_footprint z t hp n true (strlit "nb")(Var Global(strlit "mpt_hash_scratch"))ret (eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code) (eq_trans GH Hp) Lim K ltac:(discriminate) ltac:(vm_compute;reflexivity) Enc) as Diff.
apply(frame_byte_range z t _ _ Diff frame);[intros a In (? & ?);specialize(Protect a In);lia|exact OwnZ].
- rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run.
pose proof(encode_buffer_footprint s t hp n false (strlit "nb2")(Var Local(strlit "key"))ret Code Hp Lim N ltac:(discriminate) Fit Run) as Diff.
apply(frame_byte_range s t _ _ Diff frame);[intros a In (? & ?);specialize(Protect a In);lia|exact Own].
Qed.
End Qz92a.

Module Qz92b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Definition nibble_cells (key:word 64)(count:N):footprint:=
fun a=>exists i,i<count /\a=byte_align(key+n2w i)%w.
Definition nibble_assertion (domain:word 64->Prop)(endian:bool)(key:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=nibble_cells key count;holds:=fun m=>forall i,i<count ->exists w,
mem_load_byte m domain endian (key+n2w i)%w=Some w /\w2n w<16|}.
intros m m' Same Bytes i In;destruct(Bytes i In) as(w & Word & Small).
exists w;split;[unfold mem_load_byte;rewrite(Same _ (ex_intro _ i(conj In eq_refl)));exact Word|exact Small].
Defined.
Theorem frame_key_slice {F}(s t:state 64 F) p out key len floor writes:
evaluate(p,s)=(out,t) ->nibble_slice s key len floor ->
writes_within writes(memory s)(memory t) ->disjoint_cells(nibble_cells key(w2n len))writes ->
nibble_slice t key len floor.
Proof.
intros E (Fit & Bytes) Stores Sep;split;[exact Fit|].
pose proof(heap_frame (nibble_assertion(memaddrs s)(be s)key(w2n len)) writes (memory s)(memory t) Stores Sep Bytes) as Framed.
destruct(evaluate_invariants _ _ _ _ E) as(Dom & _ & Be & _).
intros i In;destruct(Framed i In) as(w & Word & Small);exists w;split;[unfold loaded_byte;rewrite Dom,Be;exact Word|exact Small].
Qed.
Lemma nibble_cells_below (key len:word 64) floor a:w2n key+w2n len<=floor ->floor<dimword 64 ->
nibble_cells key(w2n len)a ->w2n a<floor.
Proof.
intros Fit Cap (i & B & ->);unfold byte_align;rewrite w2n_align;change(w2n(key+n2w i)%w/8*8<floor).
rewrite frame_slot_offset by lia;pose proof(N.mul_div_le (w2n key+i) 8 ltac:(lia));nia.
Qed.
End Qz92b.

Module Qz92c.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Import Qz91a Qz68 Qz35b.
Import Qz91b Qz4e.
Import Qz92b Qz916.
Theorem delete_push_scratch_writes {F} ext(s t:state 64 F) fp sp parent:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->push_locals s ext ->evaluate(allocating_push ext,s)=(None,t) ->
writes_within(fun a=>w2n fp<=w2n a)(memory s)(memory t).
Proof.
intros C Sp Fp Range Top Fields E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in F0;rewrite Fp in F0;injection F0 as <-.
set(q:=scratch_base(n2w 40)sp) in *;specialize(Room Range);change(w2n q+40<=w2n sp) in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Q:has_word entry(push_key ext)q) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,push_key ext<>key ->has_word s key w ->has_word entry key w)
by(intros key w Diff W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W).
assert(Par:has_word entry top_key parent) by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as [[n N] Fs];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct Fs as(seg & len & S & L);exists seg,len;split|destruct Fs as[idx I0];exists idx].
all:apply Other;[discriminate|assumption]. }
destruct(initializes_stack ext entry u q parent Q Par Inputs Fill) as(ws & (_ & _ & _ & Effect) & Off).
intros a Below;change(memory u a=memory s a);rewrite Effect.
assert(Old:memory entry a=memory s a) by(change(memory z a=memory s a);rewrite Mem;reflexivity).
clear Effect;rewrite Old;generalize(memory s a);induction Off as[|[i w] rest Bound Others IH];intros old;[reflexivity|].
cbn [written_value];rewrite IH;destruct(decide _) as[Eq|];[|reflexivity].
subst a;cbn [fst] in Bound;rewrite frame_slot_offset in Below by(pose proof(w2n_lt sp);lia);lia.
Qed.

Theorem delete_push_frames_key {F} ext(s t:state 64 F) fp sp parent key len floor:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->push_locals s ext ->evaluate(allocating_push ext,s)=(None,t) ->
floor<=w2n fp ->nibble_slice s key len floor ->nibble_slice t key len floor.
Proof.
intros C Sp Fp Order Top Inputs E Ceiling Slice.
eapply(frame_key_slice s t _ _ key len floor _ E Slice (delete_push_scratch_writes ext s t fp sp parent C Sp Fp Order Top Inputs E)).
intros a Read;pose proof(nibble_cells_below key len floor a (proj1 Slice) ltac:(pose proof(w2n_lt fp);lia) Read);lia.
Qed.
End Qz92c.

Module Qz92d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import Qz65 Qz4e Qz40 Qz87 Qz1 Qz35a Qz92b Qz92c Qz35c Qz35b Qz425 Qz440 Qz91f Qz8c Qz64 Qz51 Qz1c Qz4d Qz42.
Definition descent_slot_expr : exp 64:=panLang.Load One(Op asm.Add [Var Local(strlit "node");panLang.Const(n2w 32);
Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]).
Lemma selected_slot_value {F}(s:state 64 F) node idx v:
has_word s(strlit "node")node ->has_word s(strlit "idx")idx ->eval s descent_slot_expr=Some v ->
v=ValWord(slot_at(memory s)node(w2n idx)).
Proof.
intros Nn Ix;set(addr:=Op asm.Add [Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]:exp 64).
assert(A:eval s addr=Some(ValWord(Qz425.slot_address node(w2n idx)))).
{ unfold addr;cbn [eval extra.OPT_MMAP];rewrite Nn,Ix.
change(Some(ValWord(node+(n2w 32+((idx*n2w 8)+n2w 0)))%w)=Some(ValWord(Qz425.slot_address node (w2n idx)))).
rewrite(proj1 WORD_ADD_0);replace idx with (n2w(w2n idx):word 64) at 1 by apply n2w_w2n.
rewrite word_mul_n2w,word_add_n2w;reflexivity. }
change(eval s(panLang.Load One addr)=Some v ->v=ValWord(slot_at(memory s)node(w2n idx)));cbn [eval];rewrite A;unfold slot_at.
cbn [ValWord mem_load mem_load_f];destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma branch_child_at_exit {F}(s t:state 64 F) q parent node idx:
has_word s(strlit "fr2")q ->has_word s top_key parent ->has_word s(strlit "node")node ->
has_word s(strlit "idx")idx ->evaluate(deletion_push_body(strlit "fr2"),s)=(None,t) ->
has_word t(strlit "node")(slot_at(memory t)node(w2n idx)).
Proof.
intros Q Par Nn Ix Run.
destruct(init_fields_run s q _ _ s t (branch_push_trace s q parent node idx Q Par Nn Ix) eq_refl Run)
as(u & Loc & _ & _ & Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t)) in Tail end.
destruct(seq_done _ _ _ _ Tail) as(m & Top & More);destruct(seq_done _ _ _ _ More) as(z & AssignNode & Rest).
destruct(assignment_state _ _ _ _ Top) as(top & ReadTop & ->).
destruct(assignment_state _ _ _ _ AssignNode) as(v & Read & ->).
assert(N':has_word(set_var top_key top u)(strlit "node")node) by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
assert(I':has_word(set_var top_key top u)(strlit "idx")idx) by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "idx")=Some(ValWord idx));rewrite Loc;exact Ix).
pose proof(selected_slot_value _ _ _ _ N' I' Read) as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(assignments_keep_memory p eq_refl st t Rest) as Obs;
unfold has_word;rewrite(framed_sound (strlit "node") p eq_refl _ _ _ Rest I) end.
rewrite (proj1 Obs);cbn [set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem allocated_branch_selects_child {F}(s t:state 64 F) node idx parent sp fp:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "idx")idx ->
w2n idx<16 ->w2n node+176<=w2n fp ->evaluate(allocating_push false,s)=(None,t) ->
has_word t(strlit "node")(slot_at(memory s)node(w2n idx)).
Proof.
intros C Sp Fp Order Top Nn Ix I16 Room E.
assert(Fields:Qz35c.push_locals s false) by(split;[exists node|exists idx];assumption).
pose proof(delete_push_scratch_writes false s t fp sp parent C Sp Fp Order Top Fields E) as Frame.
assert(Below:w2n(Qz425.slot_address node(w2n idx))<w2n fp).
{ unfold Qz425.slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:slot_at(memory t)node(w2n idx)=slot_at(memory s)node(w2n idx))
by(unfold slot_at;rewrite Frame by lia;reflexivity).
rewrite <-Cell.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Space & -> & Mem & Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
apply leave_word;[discriminate|].
eapply(branch_child_at_exit entry u (scratch_base(n2w 40)p) parent node idx);[| | | |exact Fill];
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Ix].
Qed.
End Qz92d.

Module Qz92e.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Definition ext_fields:list(word64*field_source):=
[(n2w 0,field_literal(n2w 2));(n2w 8,field_literal(n2w 0));(n2w 16,field_literal(n2w 0));(n2w 24,field_literal(n2w 0));
(n2w 32,field_local(strlit "nib"));(n2w 40,field_local(strlit "nlen"));(n2w 48,field_local(strlit "child"))].
Lemma ext_tail_exact {F} (s t:state 64 F) base nib nlen child ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "child")child ->
evaluate(node_tail guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 2) /\ memory t(base+n2w 48)%w=panSem.Word child.
Proof.
intros Base Nib Nlen Ch Run.
assert(V:forall off f,In(off,f)ext_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") ext_fields s t base ret Base V Run) as W.
unfold has_word in *.
split;[rewrite <-(proj1 WORD_ADD_0 base) at 1|];
match goal with |-memory t ?a=_=>specialize(W a);cbn [ext_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ch in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Import alignment.
Import Qz5de Qz43e Qz422.
Import SourceSemantics.
End Qz92e.

Module Qz92f.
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
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz2ac Qz8c6 Qz6a5 Qz8c5 Qz6a6 Qz6a8 Qz8f.
Import Qz921 Qz922 Qz327 Qz31f Qz6d6.
Definition node_alloc_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "nd") &&bool_decide(f=strlit "alloc")|_=>false end.
Example node_alloc_writers_exclusion:forallb(excluded_entry node_alloc_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example node_alloc_init_exclusion:forallb(excluded_entry node_alloc_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem node_alloc_site_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
node_alloc_site p=true ->reached Qz1e.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach node_alloc_site init_only node_alloc_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel node_alloc_site node_alloc_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Import Qza1 Qz8e1 Qz92e.
End Qz92f.

Module Qz930.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import Qz65 Qz4e Qz40 Qz87 Qz1 Qz35a Qz92b Qz92c Qz35c Qz35b Qz425 Qz440 Qz91f Qz8c Qz64 Qz51 Qz1c Qz4d Qz42.
Import Qz92d Qz92f Qz5ed Qz5ec Qz18.
Import Parameters.
Definition live_child (live:word 64->Prop)(x:word 64):=x=n2w 0 \/live x.
Definition delete_nodes_below (limit:N)(m:word 64->word_lab 64)(live:word 64->Prop):=forall node,live node ->
let tag:=theWord(m node) in w2n node+32<=limit /\
(tag=n2w 2 ->w2n node+56<=limit /\live_child live(theWord(m(node+n2w 48)%w))) /\
(tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->w2n node+176<=limit /\
forall i,i<16 ->live_child live(slot_at m node i)).
Definition delete_nodes_closed:=delete_nodes_below scratchStart.
Lemma delete_nodes_raise m live lo hi:lo<=hi ->delete_nodes_below lo m live ->delete_nodes_below hi m live.
Proof.
intros Le Old node In;destruct(Old _ In) as(Header & Ext & Branch);split;[lia|split].
- intro Tag;destruct(Ext Tag) as(R & Ch);split;[lia|exact Ch].
- intros A B C;destruct(Branch A B C) as(R & Ch);split;[lia|exact Ch].
Qed.
Definition heap_zero_or_same (m m':word 64->word_lab 64):=forall a,w2n a<scratchStart ->
m' a=m a \/m' a=panSem.Word(n2w 0).
Lemma cleared_child_cell (m m':word 64->word_lab 64) live a:heap_zero_or_same m m' ->
w2n a<scratchStart ->live_child live(theWord(m a)) ->live_child live(theWord(m' a)).
Proof. intros Changes Low Valid;destruct(Changes a Low) as[->| ->];[exact Valid|left;reflexivity]. Qed.
Lemma delete_nodes_after_clears m m' live:heap_zero_or_same m m' ->delete_nodes_closed m live ->delete_nodes_closed m' live.
Proof.
intros Ch Old node In;destruct(Old node In) as(Room & Ext & Branch);split;[exact Room|].
destruct(Ch node ltac:(lia)) as[Tag|Zero].
- rewrite Tag;split.
+ intro E;destruct(Ext E) as(B & Child);split;[exact B|].
apply(cleared_child_cell m m' _ _ Ch);[assert(To:scratchStart<dimword 64) by (vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia|exact Child].
+ intros N0 N1 N2;destruct(Branch N0 N1 N2) as(B & Kids);split;[exact B|intros i I16].
unfold slot_at;apply(cleared_child_cell m m' _ _ Ch);[|exact(Kids i I16)].
unfold Qz425.slot_address;assert(To:scratchStart<dimword 64) by (vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
- rewrite Zero;cbn [theWord];split;[discriminate|intro Bad;contradiction].
Qed.


Theorem closed_branch_push {F}(s t:state 64 F) live node idx parent sp fp:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "idx")idx ->w2n idx<16 ->
delete_nodes_closed(memory s)live ->live node ->
let tag:=theWord(memory s node) in tag<>n2w 0 ->tag<>n2w 1 ->tag<>n2w 2 ->
evaluate(allocating_push false,s)=(None,t) ->delete_nodes_closed(memory t)live /\
exists child,has_word t(strlit "node")child /\live_child live child.
Proof.
intros C Sp Fp (Base & Order) Top Nn Ix I16 Closed Live tag N0 N1 N2 Run.
destruct(Closed node Live) as(_ & _ & Branch);destruct(Branch N0 N1 N2) as(Room & Children).
assert(Fields:Qz35c.push_locals s false) by(split;[exists node|exists idx];assumption).
pose proof(delete_push_scratch_writes false s t fp sp parent C Sp Fp Order Top Fields Run) as Frame.
split;[eapply delete_nodes_after_clears;[|exact Closed]|exists(slot_at(memory s)node(w2n idx));split].
- intros a Low;left;apply Frame;lia.
- exact(allocated_branch_selects_child s t node idx parent sp fp C Sp Fp Order Top Nn Ix I16 ltac:(lia) Run).
- exact(Children _ I16).
Qed.
End Qz930.

Module Qz931.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import Qz65 Qz4e Qz40 Qz87 Qz1 Qz35a Qz92b Qz92c Qz35c Qz35b Qz425 Qz440 Qz91f Qz8c Qz64 Qz51 Qz1c Qz4d Qz42.
Import Qz92d Qz92f Qz5ed Qz5ec Qz18.
Import Parameters.
Import Qz2ac Qz930 Qza1 Qz8e1 Qz67 Qz92e.
Lemma old_child_published live (fresh x:word 64):live_child live x ->live_child (fun a=>live a \/a=fresh) x.
Proof. unfold live_child;tauto. Qed.
End Qz931.

Module Qz932.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import Qz65 Qz4e Qz40 Qz87 Qz1 Qz35a Qz92b Qz92c Qz35c Qz35b Qz425 Qz440 Qz91f Qz8c Qz64 Qz51 Qz1c Qz4d Qz42.
Import Qz92d Qz92f Qz5ed Qz5ec Qz18.
Import Parameters.
Import Qz930 Qza1 Qz8e1 Qz92e.
Import Qz2ac Qz931 Qz67 Qz55.
Import Qz448 Qz378.
Definition handle_fields:list(word64*field_source):=[(n2w 0,field_local(strlit "root_node"));(n2w 8,field_local(strlit "secured"))].
Definition trie_handle (base root secured:word64):heap_assertion.
Proof.
refine {| cells:=fun a=>a=base \/a=(base+n2w 8)%w;
holds:=fun m=>m base=panSem.Word root /\m(base+n2w 8)%w=panSem.Word secured|}.
intros m m' Same (R & S);rewrite(Same _ (or_introl eq_refl)),(Same _ (or_intror eq_refl));auto.
Defined.
Lemma handle_tail {F}(s t:state 64 F) base root sec ret:
has_word s(strlit "m")base ->has_word s(strlit "root_node")root ->has_word s(strlit "secured")sec ->
evaluate(node_tail guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->holds(trie_handle base root sec)(memory t).
Proof.
intros M R S Run.
assert(V:forall off f,List.In(off,f)handle_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f [H|[H|[]]];injection H as <- <-;cbn [field_value];eexists;eassumption. }
pose proof(constructor_word_sound (strlit "m") handle_fields s t base ret M V Run) as W.
unfold has_word in R,S;split;[rewrite <-(proj1 WORD_ADD_0 base) at 1|];
match goal with |-memory t ?a=_=>specialize(W a);cbn [handle_fields constructor_word field_value] in W;rewrite R,S in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
Theorem mpt_new_publishes_root {F}(s t:state 64 F) base root sec ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
has_word s(strlit "root_node")root ->has_word s(strlit "secured")sec ->
evaluate(function_body guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->
fresh_node s t base 16 ret /\holds(trie_handle base root sec)(memory t).
Proof.
intros C Hp Lim Root Sec Run;split.
- apply(fresh_fields (strlit "m")[strlit "root_node";strlit "secured"] 16(node_tail guestFn_mpt_new));
[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity|exact C|exact Hp|exact Lim|intros k [<-|[<-|[]]];eexists;eassumption|exact Run].
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 16) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 16:word64)))(strlit "n")=Some(ValWord(n2w 16:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (ptr & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr)) in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
apply(handle_tail entry u base root sec ret);[| | |exact Tail];unfold entry,has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz932.

Module Qz933.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import Qz65 Qz4e Qz40 Qz87 Qz1 Qz35a Qz92b Qz92c Qz35c Qz35b Qz425 Qz440 Qz91f Qz8c Qz64 Qz51 Qz1c Qz4d Qz42.
Import Qz92d Qz92f Qz5ed Qz5ec Qz18.
Import Parameters.
Import Qz930 Qza1 Qz8e1 Qz92e.
Import Qz2ac Qz931 Qz67 Qz55.
Import Qz448 Qz378.
Import Qz932.
Definition delete_tree_reads (base:word 64)(live:word 64->Prop)(a:word 64):=
w2n a+8<=w2n base /\exists node,live node /\(a=node \/a=(node+n2w 48)%w \/exists i,i<16 /\a=Qz425.slot_address node i).
Definition delete_tree_assertion (base:word 64)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=delete_tree_reads base live;holds:=fun m=>delete_nodes_below(w2n base)m live|}.
intros m m' Same Closed node In;destruct(Closed node In) as(Room & Ext & Branch).
assert(Tag:m' node=m node) by(apply Same;split;[lia|exists node;tauto]).
rewrite Tag;split;[exact Room|split].
- intro Kind;destruct(Ext Kind) as(Fit & Child);split;[exact Fit|].
assert(S:m'(node+n2w 48)%w=m(node+n2w 48)%w).
{ apply Same;split;[rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia|exists node;tauto]. } now rewrite S.
- intros N0 N1 N2;destruct(Branch N0 N1 N2) as(Fit & Children);split;[exact Fit|intros i I16].
unfold slot_at;rewrite Same;[exact(Children i I16)|split].
+ unfold Qz425.slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
+ exists node;split;[exact In|right;right;exists i;auto].
Defined.
End Qz933.

Module Qz934.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Definition setter_root_site:=match setter_body with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition root_expr:=match setter_root_site with Dec _ _ e _=>e|_=>Const(n2w 0) end.
Lemma setter_root_read {F}(s:state 64 F) v:eval s root_expr=Some v ->exists handle root,
has_word s(strlit "m")handle /\memory s handle=Word root /\v=ValWord root.
Proof.
cbn [root_expr setter_root_site setter_body function_body guestFn_mpt_set body eval OPT_MMAP].
destruct(FLOOKUP(locals s)(strlit "m")) as[[[m]| |]|] eqn:M;try discriminate.
change((if classical_dec(memaddrs s(m+(n2w 0+n2w 0))%w) then Some(Val(memory s(m+(n2w 0+n2w 0))%w)) else None)=Some v ->exists handle root,has_word s(strlit "m")handle /\memory s handle=Word root /\v=ValWord root).
rewrite !(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate;destruct(memory s m) as[root] eqn:R.
intros[= <-];exists m,root;unfold has_word;auto.
Qed.
Lemma setter_arm_root {F}(start s:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start setter_delete s ->
exists before handle root,reached Qz1e.entry_call start setter_root_site before /\
has_word before(strlit "m")handle /\memory before handle=Word root /\memory s=memory before /\has_word s(strlit "root")root.
Proof.
intros C At;assert(Route:unique_route [declaration_tail;seq_first;conditional_yes](calls_named(strlit "_mpt_delete_node"))setter_root_site setter_delete) by(exact(proj2 delete_arm_origin)).
destruct(recover_route _ _ _ _ _ _ Route C At) as(st & Seen & p & st1 & [= <-] & Decl & p2 & st2 & [= <-] & SeqEdge & p3 & st3 & [= <-] & Cond & _ & <-).
inversion Decl;subst;inversion SeqEdge;subst;inversion Cond;subst.
all:match goal with Read:eval ?before (panLang.Load _ _)=Some ?v |- _=>destruct(setter_root_read before v Read) as(handle & root & Handle & Rd & ->) end.
all:eexists;exists handle,root;split;[exact Seen|split;[exact Handle|split;[exact Rd|split;[reflexivity|]]]];
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz934.

Module Qz935.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Definition key_workspace_end (out:word 64):=N.max (w2n sponge_frontier)(w2n out+40).
Lemma above_key_workspace frame out:
(forall a,cells frame a ->key_workspace_end out<=w2n a) ->
hash_permissions frame sponge_state_address sponge_pad_address out.
Proof.
intros Above;unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Read [Touch _];specialize(Above a Read);unfold key_workspace_end in Above;
change(w2n sponge_frontier) with 2701132496 in Above;
change(w2n sponge_state_address) with 2701132160 in *;
change(w2n sponge_pad_address) with 2701132360 in *;lia.
Qed.
Lemma setter_handle_footprint handle root sec hp out:
w2n handle+16<=w2n hp ->key_workspace_end out<=w2n handle ->
owned_below(trie_handle handle root sec)hp /\hash_permissions(trie_handle handle root sec)sponge_state_address sponge_pad_address out.
Proof.
intros Fit Low;pose proof(w2n_lt hp) as Cap;split.
- intros a [->| ->];[lia|rewrite frame_slot_offset by lia;lia].
- apply above_key_workspace;intros a [->| ->];[lia|rewrite frame_slot_offset by lia;lia].
Qed.
Lemma setter_tree_footprint {F}(s:state 64 F) hp live out:
w2n hp<=w2n heap_limit ->delete_nodes_below(w2n hp)(memory s)live ->
(forall n,live n ->key_workspace_end out<=w2n n) ->
owned_below(delete_tree_assertion hp live)hp /\hash_permissions(delete_tree_assertion hp live)sponge_state_address sponge_pad_address out.
Proof.
intros Lim Closed Above;split;[intros a [B _];exact B|apply above_key_workspace].
intros a (End & node & In & [->|[->|(i & I & ->)]]);specialize(Above node In);try exact Above;
destruct(Closed node In) as(Header & _);assert(Cap:w2n heap_limit+176<dimword 64) by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- unfold Qz425.slot_address;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz935.

Module Qz936.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz934.
Lemma setter_passes_root {F}(s:state 64 F) ls rt root:
code s=guest_table ->setter_encoded_key s ->has_word s(strlit "root")root ->
Qz81.entry_call s(strlit "_mpt_delete_node")delete_args delete_wrapper ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros C (key & len & floor & Pair & Slice) Root (vs & Args & Look & Tick).
cbn [delete_args OPT_MMAP eval] in Args;rewrite Pair in Args.
rewrite Root in Args.
change(Some [ValWord root;ValWord key;ValWord len;ValWord(n2w 0)]=Some vs) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma mark_preserves_root {F}(s t:state 64 F) root:
code s=guest_table ->has_word s(strlit "node")root ->follows_route wrapper_edges delete_wrapper s delete_body_call t ->
memory t=memory s /\has_word t(strlit "node")root.
Proof.
intros C Root Path.
destruct Path as(p1 & st1 & [= <-] & Bind & p2 & st2 & [= <-] & D1 & p3 & st3 & [= <-] & D2 & p4 & st4 & [= <-] & SeqEdge & _ & <-).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ body_call_route C Bind)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "scratch_mark")=Some([],(function_body guestFn_scratch_mark,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Exec with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "scratch_ptr")),en)=(Some(panSem.Return val),z)) in Exec end.
apply return_state in Exec;subst z.
inversion D1;subst;inversion D2;subst;inversion SeqEdge;subst.
all:split;[reflexivity|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Root].
Qed.
Lemma body_passes_root {F}(s:state 64 F) args ls rt root:
calls_here delete_body_call(strlit "_mpt_delete_node_body")args ->code s=guest_table ->delete_entry_key s ->
has_word s(strlit "node")root ->
Qz81.entry_call s(strlit "_mpt_delete_node_body")args(function_body guestFn__mpt_delete_node_body)ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "node")root.
Proof.
intros (_ & <-) C (key & len & floor & K & L & Lv & Slice) Root (vs & Args & Look & Tick).
cbn [OPT_MMAP eval] in Args;rewrite K,L,Lv in Args.
rewrite Root in Args.
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem reached_delete_root_origin {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(function_body guestFn__mpt_delete_node_body)en ->
exists before handle root,reached Qz1e.entry_call start setter_root_site before /\
has_word before(strlit "m")handle /\memory before handle=Word root /\memory en=memory before /\has_word en(strlit "node")root.
Proof.
intros M Base At;pose proof(proj1 M) as C.
destruct(unique_guest_call _ _ _ (function_body guestFn__mpt_delete_node_body) start en body_single_call eq_refl C At)
as(s & args & ls & rt & Site & Call & Enter & ->).
destruct(recover_route _ _ _ _ _ _ body_call_route C Site) as(w & Wrapper & Route).
pose proof(path_code _ _ C _ _ Wrapper) as Cw.
pose proof(reached_wrapper_key start w C (fun st=>reached_delete_key_pair start st M Base) Wrapper) as Key.
destruct(unique_guest_call _ _ _ delete_wrapper start w wrapper_single_call eq_refl C Wrapper)
as(st & ar & ls0 & rt0 & Del & (_ & A) & Pass & ->).
change(delete_args=ar) in A;subst ar.
destruct(setter_arm_root start st C Del) as(before & handle & root & Seen & H & Cell & Mem & R).
pose proof(setter_passes_root st ls0 rt0 root (path_code _ _ C _ _ Del)(reached_delete_key_pair start st M Base Del) R Pass) as W.
destruct(mark_preserves_root _ _ root Cw W Route) as(Ms & Nn).
exists before,handle,root;split;[exact Seen|split;[exact H|split;[exact Cell|split]]].
- change(memory s=memory before);rewrite Ms;exact Mem.
- exact(body_passes_root _ _ _ _ root Call (path_code _ _ C _ _ Site)(wrapper_passes_mark _ _ Cw Key Route) Nn Enter).
Qed.
End Qz936.

Module Qz937.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz935 Qz936.
Definition setter_published_tree {F}(s:state 64 F):=exists hp handle root sec live out,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\has_word s(strlit "m")handle /\
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
w2n handle+16<=w2n hp /\key_workspace_end out<=w2n handle /\
(forall n,live n ->key_workspace_end out<=w2n n) /\holds(trie_handle handle root sec)(memory s) /\
delete_nodes_below(w2n hp)(memory s)live /\live_child live root.
Definition root_site_mark:=path_mark [declaration_tail;seq_first;conditional_yes](calls_named(strlit "_mpt_delete_node")).
Example setter_binding_path:unique_route [binding_tail] root_site_mark setter_body setter_root_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma reached_loaded_trie {F}(start before:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached Qz1e.entry_call start setter_body st ->setter_published_tree st) ->
reached Qz1e.entry_call start setter_root_site before ->
exists handle root live,has_word before(strlit "m")handle /\memory before handle=Word root /\
delete_nodes_closed(memory before)live /\live_child live root.
Proof.
intros M B Input At;destruct(recover_route _ _ _ _ _ _ setter_binding_path (proj1 M) At) as(st & Site & p & u & [= <-] & Edge & _ & <-).
destruct(Input st Site) as(hp & handle & root & sec & live & out & Hp & Hm & Out & Room & Low & Nodes & Handle & Closed & Valid).
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site) as(Layout & o & _ & Output & x & X & Span).
rewrite Out in Output;injection Output as <-;rewrite Hp in X;injection X as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64) by(pose proof(w2n_lt hp);lia).
pose proof(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out) as Transfer.
destruct(setter_handle_footprint handle root sec hp out Room Low) as(Fh & Ph).
destruct(setter_tree_footprint st hp live out Lim Closed Nodes) as(Ft & Pt).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec) as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Ft Pt Closed Exec) as TreeZ.
exists handle,root,live;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
split;[exact(proj1 HandZ)|split;[apply(delete_nodes_raise _ _ (w2n hp) scratchStart Lim TreeZ)|exact Valid]].
Qed.
Theorem reached_delete_live_root {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached Qz1e.entry_call start setter_body st ->setter_published_tree st) ->
reached Qz1e.entry_call start(function_body guestFn__mpt_delete_node_body)en ->
exists root live,has_word en(strlit "node")root /\delete_nodes_closed(memory en)live /\live_child live root.
Proof.
intros M B Input At;destruct(reached_delete_root_origin start en M B At) as(st & h & root & Site & H & Cell & Mem & Node).
destruct(reached_loaded_trie start st M B Input Site) as(handle & r & live & H0 & Cell0 & Closed & Valid).
unfold has_word in H0;rewrite H in H0;injection H0 as <-;rewrite Cell in Cell0;injection Cell0 as <-.
exists root,live;rewrite Mem;auto.
Qed.
End Qz937.

Module Qz938.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Import Qz91a Qz68 Qz35b.
Import Qz91b Qz4e.
Definition layout_stack m limit fs:=List.Forall
(fun q:word 64=>w2n q+40<=dimword 64 /\ holds(delete_record_layout q limit)m)fs.

Lemma layout_stack_above m m' limit fs low:
deletion_stack m low fs ->layout_stack m limit fs ->
(forall a,low<=w2n a ->m' a=m a) ->layout_stack m' limit fs.
Proof.
revert low;induction fs as[|q fs IH];intros low Chain Layout High;[constructor|].
destruct Chain as(Bound & Nz & Parent & Tail).
inversion Layout as[|? ? [Fit View] Views];subst;constructor.
- split;[exact Fit|].
eapply(heap_frame _ (fun a=>w2n a<low) m m');[| |exact View].
+ intros a Outside;apply High;lia.
+ intros a Read;change(a=(q+n2w 8)%w \/ a=(q+n2w 16)%w \/ a=(q+n2w 32)%w) in Read.
destruct Read as[Eq|[Eq|Eq]];subst a;rewrite frame_slot_offset by lia;lia.
- apply(IH _ Tail Views);intros;apply High;lia.
Qed.

Lemma allocated_record_layout {F} ext(s t:state 64 F) sp fp fs limit:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->
has_word s top_key(parent_of fs) ->deletion_stack(memory s)(w2n sp)fs ->
layout_stack(memory s)limit fs ->push_record_inputs s ext limit ->
evaluate(allocating_push ext,s)=(None,t) ->
exists q,has_word t top_key q /\ globals t=globals s |+ (strlit "scratch_ptr",ValWord q) /\
w2n fp<=w2n q /\ w2n q+40<=w2n sp /\ deletion_stack(memory t)(w2n q)(q::fs) /\
layout_stack(memory t)limit(q::fs).
Proof.
intros C Sp Fp Range Top Stack Layout Inputs E.
assert(Fields:push_locals s ext).
{ destruct Inputs as(node & Nn & All);split;[now exists node|].
destruct ext;[exact(proj2 All)|destruct All as(_ & idx & Id & _);now exists idx]. }
destruct(allocated_deletion_stack ext s t sp fp fs C Sp Fp Range Top Stack Fields E)
as(q & T & G & Above & Room & Chain & High).
exists q;split;[exact T|split;[exact G|split;[exact Above|split;[exact Room|split;[exact Chain|]]]]].
constructor;[split;[pose proof(w2n_lt sp);lia|]|exact(layout_stack_above _ _ _ _ _ Stack Layout High)].
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & Args & L & Alloc & Fill & ->).
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;injection Args as <-.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Ge & Fit & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p)) in P;rewrite Sp in P;injection P as <-.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
set(ptr:=scratch_base(n2w 40)sp) in *.
assert(Q:has_word entry(push_key ext)ptr) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall key w,push_key ext<>key ->has_word s key w ->has_word entry key w)
by(intros key w Diff W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W).
assert(Par:has_word entry top_key(parent_of fs)) by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Fresh:push_record_inputs entry ext limit).
{ destruct Inputs as(node & Nn & All);exists node;split;[apply Other;[destruct ext;discriminate|exact Nn]|].
destruct ext;[destruct All as(B & seg & len & S & Ls);split;[exact B|exists seg,len;split]|destruct All as(B & idx & Id & Cap);split;[exact B|exists idx;split;[|exact Cap]]];
(apply Other;[discriminate|assumption]). }
pose proof(installed_record_writes ext entry u ptr _ limit Q Par Fresh Fill) as View.
assert(New:has_word u top_key ptr).
{ destruct(initializes_stack ext entry u ptr _ Q Par) as(ws & (_ & New & _) & _).
- destruct Fresh as(node & Nn & All);split;[now exists node|];destruct ext;[exact(proj2 All)|destruct All as(_ & idx & Id & _);now exists idx].
- exact Fill.
- exact New. }
assert(T':has_word(leave_local s u(push_key ext))top_key ptr) by(apply leave_word;[destruct ext;discriminate|exact New]).
unfold has_word in T,T';rewrite T' in T;injection T as <-;exact View.
Qed.
End Qz938.

Module Qz939.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Import Qz91a.
Import Qzef.
Lemma scalar_result_call {F} (s t:state 64 F) f args params body:
FLOOKUP(code s)(strlit f)=Some(params,(body,One)) ->
evaluate(result_call f args,s)=(None,t) ->exists w,has_word t(strlit "res")w.
Proof.
intros D E;unfold result_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate].
unfold lookup_code in E;rewrite D in E;destruct(_ && _)%bool in E;[|discriminate].
destruct(clock s=?0) in E;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_)) as[[r|]u] eqn:Run;[destruct r|];try discriminate.
destruct(bool_decide(shape_of v=One)) eqn:S;[|discriminate].
apply bool_decide_spec in S;destruct(shaped_one v S) as(w & ->).
destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate].
exists w;unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem unwind_finish_result {F}(s t:state 64 F):
code s=guest_table ->evaluate(unwind_finish,s)=(None,t) ->exists w,has_word t(strlit "res")w.
Proof.
intros C E;rewrite unwind_branches,evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s frame_kind_guard) as[[[w]| |]|];[|discriminate E|discriminate E|discriminate E].
destruct(negb _).
- eapply scalar_result_call;[|exact E];rewrite C;vm_compute;reflexivity.
- destruct(seq_done _ _ _ _ E) as(mid & Store & Call).
eapply scalar_result_call;[|exact Call];rewrite(evaluate_code_invariant _ _ _ _ Store),C;vm_compute;reflexivity.
Qed.
End Qz939.

Module Qz93a.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Import Qz91a.
Import Qz938 Qz939.
Theorem laid_out_unwind_row {F}(s t:state 64 F) q fs hp fp sp low limit res:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n fp<=low ->limit<=w2n fp ->has_word s top_key q ->has_word s(strlit "res")res ->
deletion_stack(memory s)low(q::fs) ->layout_stack(memory s)limit(q::fs) ->
evaluate(erase_unwind,s)=(None,t) ->
exists next rv,arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key(parent_of fs) /\has_word t(strlit "res")rv /\
deletion_stack(memory t)(w2n q+40)fs /\layout_stack(memory t)limit fs.
Proof.
intros M P O Low Ceiling T R Chain Layout Run.
inversion Layout as[|? ? [Fit (node & Cell & Contents)] Remaining];subst.
rewrite unwind_code in Run;destruct(normal_decl _ _ _ _ _ _ Run) as(v & u & Read & Body & ->).
pose proof(frame_load_value s q 8 node v T Cell Read) as ->.
set(entry:=set_var(strlit "fnode")(ValWord node)s) in *.
assert(Env:has_word entry top_key q /\has_word entry(strlit "fnode")node /\has_word entry(strlit "res")res).
{ unfold entry,has_word,top_key in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Env as(Te & Nd & Re).
assert(Slots:unwind_slots entry fp).
{ eapply(record_supplies_unwind_slots entry q node res fp limit Te Nd Re Cell);[now exists node|exact Ceiling]. }
destruct(seq_done _ _ _ _ Body) as(mid & Finish & Pop).
destruct(mapped_unwind_finish entry mid hp fp sp M P O Slots Finish) as(next & Rise & Ptr & Ord & High).
assert(Tm:has_word mid top_key q).
{ unfold has_word;rewrite(framed_sound top_key unwind_finish eq_refl _ _ _ Finish I);exact Te. }
assert(Links:deletion_stack(memory mid)low(q::fs)).
{ apply(stack_above (memory s) _ _ _ Chain);intros a H;apply High;lia. }
destruct(pop_deletion_stack mid u low q fs Tm Links Pop) as(Next & Tail).
destruct(unwind_finish_result entry mid (proj1 M) Finish) as(rv & Result).
destruct(assignment_state _ _ _ _ Pop) as(x & ReadPop & ->).
exists next,rv;split;[exact Ptr|split;[exact Ord|split;[apply leave_word;[discriminate|exact Next]|]]].
split.
- apply leave_word;[discriminate|];unfold has_word,top_key;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Result.
- split;[exact Tail|].
destruct Chain as(Bound & Nz & Parent & Rest).
apply(layout_stack_above (memory s) (memory mid) limit fs (w2n q+40) Rest Remaining).
intros a H;apply High;lia.
Qed.
End Qz93a.

Module Qz93b.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz5f5.
Import Qz89f Qz5ef.
Import Qz378 Qz93.
Import extra.

Import Qz91a.
Import Qz93a Qz938 Qz5f0.
Import Qz10 Qzcb Qzc.
Definition ready_unwind {F}(s:state 64 F) fs limit:=
exists hp fp sp low res,arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
w2n fp<=low /\limit<=w2n fp /\has_word s top_key(parent_of fs) /\has_word s(strlit "res")res /\
deletion_stack(memory s)low fs /\layout_stack(memory s)limit fs.

Theorem ready_unwind_work {F}(s t:state 64 F) fs limit r k:
mapped s ->ready_unwind s fs limit ->evaluate(While stack_guard erase_unwind,s)=(r,t) ->
r<>Some TimeOut ->source_work statement_steps(While stack_guard erase_unwind)s=Some k ->
k<=4+(4+segment_price erase_unwind unwind_step_ticks)*unwind_pass_limit.
Proof.
intros M Start E NT W.
assert(Cap:possible_pops fs<=unwind_pass_limit).
{ destruct Start as(hp & fp & sp & low & rv & P & O & Low & Ceiling & T & R & Stack & Layout).
pose proof(frames_fit_domain _ _ _ Stack) as Count.
change(possible_pops fs<=1+(heapEnd+39-unwind_floor)/40).
destruct O as(_ & _ & B & _).
assert(unwind_floor<=low) by(change(2952790016<=w2n fp) in B;change(2701131768<=low);lia).
assert(D:(heapEnd+39-low)/40<=(heapEnd+39-unwind_floor)/40) by(apply N.Div0.div_le_mono;lia).
lia. }
set(inv:=fun st:state 64 F=>fun n:N=>mapped st /\exists frames,ready_unwind st frames limit /\n=possible_pops frames).
set(price:=segment_price erase_unwind unwind_step_ticks).
assert(B:k<=statement_steps(While stack_guard erase_unwind)+(statement_steps(While stack_guard erase_unwind)+price)*possible_pops fs).
{ eapply(ranked_fine_work statement_steps stack_guard erase_unwind inv price);
[|exact(conj M(ex_intro _ fs(conj Start eq_refl)))|exact E|exact NT|exact W].
intros st n v out u (Ms & frames & Ready & ->) G Nz Clock Run Good.
destruct Ready as(hp & fp & sp & low & rv & P & O & Low & Ceiling & Top & Result & Stack & Layout).
destruct frames as[|q tail].
- unfold stack_guard,run_guard in G;cbn [eval] in G;rewrite Top in G;change(Some(ValWord(n2w 0))=Some(ValWord v)) in G;injection G as <-;contradiction.
- split;[intros h H;exact(unwind_fine_row (dec_clock st) out u h Ms Run Good H)|].
assert(Pos:0<possible_pops(q::tail)) by(cbn [possible_pops];destruct(_ <? _);lia).
destruct out as[exit|];[destruct exit|];try exact Pos;try solve[exfalso;exact(row_free_sound erase_unwind eq_refl F _ _ Run)].
pose proof(normal_unwind_address (dec_clock st) u Ms Run) as Dom.
change(has_word st top_key q) in Top;change(local_index st "top"<heapEnd) in Dom;
unfold local_index in Dom;fold top_key in Dom;rewrite(ordered_index_word w2n _ _ _ Top) in Dom.
destruct(laid_out_unwind_row (dec_clock st) u q tail hp fp sp low limit rv Ms P O Low Ceiling Top Result Stack Layout Run)
as(next & val & Ptr & Ord & Next & Res & Rest & Layout').
exists(possible_pops tail);split;[cbn [possible_pops];apply N.ltb_lt in Dom;rewrite Dom;lia|].
split;[exact(mapped_preserved _ _ _ _ Run Ms)|exists tail;split;[|reflexivity]].
exists next,fp,sp,(w2n q+40),val;split;[exact Ptr|split;[exact Ord|]].
destruct Stack as(Q & _);split;[lia|split;[exact Ceiling|split;[exact Next|split;[exact Res|exact(conj Rest Layout')]]]]. }
change(statement_steps(While stack_guard erase_unwind)) with 4 in B;unfold price in B;nia.
Qed.
End Qz93b.

Module Qz93c.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import Qz65 Qz4e Qz40 Qz87 Qz1 Qz35a Qz92b Qz92c Qz35c Qz35b Qz425 Qz440 Qz91f Qz8c Qz64 Qz51 Qz1c Qz4d Qz42.
Definition descent_ext_child : exp 64:=panLang.Load One(Op asm.Add [Var Local(strlit "node");panLang.Const(n2w 48)]).
Lemma ext_child_value {F}(s:state 64 F) node v:has_word s(strlit "node")node ->
eval s descent_ext_child=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w)).
Proof.
intro Nn;unfold descent_ext_child;cbn [eval extra.OPT_MMAP];rewrite Nn.
change((if classical_dec (memaddrs s (node+(n2w 48+n2w 0))%w) then Some(Val(memory s(node+(n2w 48+n2w 0))%w)) else None)=Some v ->v=ValWord(theWord(memory s(node+n2w 48)%w))).
rewrite(proj1 WORD_ADD_0);destruct(classical_dec _);try discriminate.
destruct(memory s _);intros[= <-];reflexivity.
Qed.
Lemma ext_child_at_exit {F}(s t:state 64 F) q parent node seg len:
has_word s(strlit "fr")q ->has_word s top_key parent ->has_word s(strlit "node")node ->
has_word s(strlit "seg")seg ->has_word s(strlit "sl")len ->evaluate(deletion_push_body(strlit "fr"),s)=(None,t) ->
has_word t(strlit "node")(theWord(memory t(node+n2w 48)%w)).
Proof.
intros Q Par Nn Seg Len Run.
destruct(init_fields_run s q _ _ s t (ext_push_trace s q parent node seg len Q Par Nn Seg Len) eq_refl Run)
as(u & Loc & _ & _ & Tail).
lazymatch type of Tail with evaluate(?whole,u)=_=>let body:=eval hnf in whole in change(evaluate(body,u)=(None,t)) in Tail end.
destruct(seq_done _ _ _ _ Tail) as(m & Top & More);destruct(seq_done _ _ _ _ More) as(z & AssignNode & Rest).
destruct(assignment_state _ _ _ _ Top) as(top & ReadTop & ->).
destruct(assignment_state _ _ _ _ AssignNode) as(v & Read & ->).
assert(N':has_word(set_var top_key top u)(strlit "node")node) by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(FLOOKUP(locals u)(strlit "node")=Some(ValWord node));rewrite Loc;exact Nn).
pose proof(ext_child_value _ _ _ N' Read) as ->.
lazymatch type of Rest with evaluate(?p,?st)=_=>pose proof(assignments_keep_memory p eq_refl st t Rest) as Obs;
unfold has_word;rewrite(framed_sound (strlit "node") p eq_refl _ _ _ Rest I) end.
rewrite (proj1 Obs);cbn [set_var set_locals locals memory];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem allocated_ext_selects_child {F}(s t:state 64 F) node seg len parent sp fp:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")len ->
w2n node+56<=w2n fp ->evaluate(allocating_push true,s)=(None,t) ->
has_word t(strlit "node")(theWord(memory s(node+n2w 48)%w)).
Proof.
intros C Sp Fp Order Top Nn Seg Len Room E.
assert(Fields:Qz35c.push_locals s true) by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(delete_push_scratch_writes true s t fp sp parent C Sp Fp Order Top Fields E) as Frame.
assert(Below:w2n(node+n2w 48)%w<w2n fp).
{ rewrite frame_slot_offset by(pose proof(w2n_lt fp);lia);lia. }
assert(Cell:theWord(memory t(node+n2w 48)%w)=theWord(memory s(node+n2w 48)%w))
by(rewrite Frame by lia;reflexivity).
rewrite <-Cell.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & v & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
apply(scratch_sized_return (n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & F0 & Above & Space & -> & Mem & Gl).
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st) in * end.
apply leave_word;[discriminate|].
eapply(ext_child_at_exit entry u (scratch_base(n2w 40)p) parent node seg len);[| | | | |exact Fill];
unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;first[reflexivity|exact Top|exact Nn|exact Seg|exact Len].
Qed.
End Qz93c.

Module Qz93d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import byte.
Import Qz5ed Qz5ec.
Lemma zero_byte_lane (addr:word 64) big:get_byte addr (n2w 0) big=n2w 0.
Proof.
unfold get_byte,byte_index;change(dimindex 64 / 8) with 8.
assert(B:w2n addr mod 8<8) by(apply N.mod_lt;lia).
remember(w2n addr mod 8) as j;assert(E:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7) by lia.
destruct E as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]];destruct big;reflexivity.
Qed.
Theorem cleared_key_slice {F}(s t:state 64 F)p out key len floor:
evaluate(p,s)=(out,t) ->(forall a,memory t a=memory s a \/memory t a=Word(n2w 0)) ->
nibble_slice s key len floor ->nibble_slice t key len floor.
Proof.
intros E Change (Fit & Bytes);split;[exact Fit|];intros i In.
destruct(Bytes i In) as(w & Read & Small).
destruct(evaluate_invariants _ _ _ _ E) as(Dom & _ & End & _).
unfold small_byte_at,loaded_byte,mem_load_byte in *;rewrite Dom,End.
set(addr:=(key+n2w i)%w) in *;destruct(Change(byte_align addr)) as[->| ->].
- exists w;auto.
- destruct(memory s(byte_align addr));destruct(classical_dec _) eqn:Check;try discriminate Read.
rewrite zero_byte_lane;exists(n2w 0);split;[reflexivity|vm_compute;reflexivity].
Qed.
Theorem invalidate_key_slice {F}(s t:state 64 F) node key len floor:
code s=guest_table ->has_word s(strlit "node")node ->evaluate(invalidate_site,s)=(None,t) ->
nibble_slice s key len floor ->nibble_slice t key len floor.
Proof.
intros C Nn E Slice;destruct(invalidate_call_words _ _ _ C Nn E) as(_ & Effect).
apply(cleared_key_slice s t _ _ key len floor E);[intro a;rewrite Effect;destruct(decide _);auto|exact Slice].
Qed.
End Qz93d.

Module Qz93e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import Qz65 Qz4e Qz40 Qz87 Qz1 Qz35a Qz92b Qz92c Qz35c Qz35b Qz425 Qz440 Qz91f Qz8c Qz64 Qz51 Qz1c Qz4d Qz42.
Import Qz92d Qz92f Qz5ed Qz5ec Qz18.
Import Parameters.
Import Qz930 Qz93c Qz93d.
Theorem invalidated_closed_nodes {F}(s t:state 64 F) live node:code s=guest_table ->has_word s(strlit "node")node ->
evaluate(invalidate_site,s)=(None,t) ->delete_nodes_closed(memory s)live ->delete_nodes_closed(memory t)live.
Proof.
intros C Nn Run Closed;eapply delete_nodes_after_clears;[|exact Closed].
destruct(invalidate_call_words _ _ _ C Nn Run) as(_ & Changes);intros a Low;rewrite Changes;destruct(decide _);auto.
Qed.
Theorem closed_ext_push {F}(s t:state 64 F) live node seg len parent sp fp:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp<=w2n sp ->
has_word s top_key parent ->has_word s(strlit "node")node ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")len ->
delete_nodes_closed(memory s)live ->live node ->theWord(memory s node)=n2w 2 ->
evaluate(allocating_push true,s)=(None,t) ->delete_nodes_closed(memory t)live /\
exists child,has_word t(strlit "node")child /\live_child live child.
Proof.
intros C Sp Fp (Base & Order) Top Nn Seg Len Closed Live Tag Run.
destruct(Closed node Live) as(_ & Ext & _);destruct(Ext Tag) as(Room & Child).
assert(Fields:Qz35c.push_locals s true) by(split;[exists node;exact Nn|exists seg,len;auto]).
pose proof(delete_push_scratch_writes true s t fp sp parent C Sp Fp Order Top Fields Run) as Frame.
split;[eapply delete_nodes_after_clears;[|exact Closed]|exists(theWord(memory s(node+n2w 48)%w));split].
- intros a Low;left;apply Frame;lia.
- exact(allocated_ext_selects_child s t node seg len parent sp fp C Sp Fp Order Top Nn Seg Len ltac:(lia) Run).
- exact Child.
Qed.
End Qz93e.

Module Qz93f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qz922 Qzb3 Qz31e Qz923.
Definition erase_loop:=While descent_guard erase_step.
Definition erase_spine:=match function_body guestFn__mpt_delete_node_body with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ p))=>p|_=>panLang.Skip end.
Definition erase_row_marker(p:prog 64):=match p with Seq(Assign Local k _) (If _ (Assign Local r _) (Dec name _ _ _))=>
bool_decide(k=strlit "go") &&bool_decide(r=strlit "res") &&bool_decide(name=strlit "k")|_=>false end.
Definition erase_loop_marker(p:prog 64):=match p with While _ b=>erase_row_marker b|_=>false end.
Definition erase_spine_marker(p:prog 64):=match p with Seq a _=>erase_loop_marker a|_=>false end.
Example erase_loop_origins:
origins_checked erase_loop_marker(immediate_mark erase_loop_marker)no_origin /\
guest_sites(immediate_mark erase_loop_marker)Qz1e.entry_call=[erase_spine;erase_loop] /\
unique_route [declaration_tail;declaration_tail;declaration_tail] erase_spine_marker (function_body guestFn__mpt_delete_node_body)erase_spine.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition bounded_delete_cursor {F}(s:state 64 F):=exists key len level,
has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\w2n level<=w2n len.
Theorem reached_delete_loop_cursor {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start erase_loop s ->bounded_delete_cursor s.
Proof.
intros M Base Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start s erase_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s.
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(en & Entry & Path).
destruct(reached_delete_entry_key start en M Base Entry) as(key & len & floor & K & L & Lv & _).
destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists key,len,(n2w 0);unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact K|split;[exact L|split;[exact Lv|apply N.le_0_l]]].
- inversion Edge;subst.
assert(Run:evaluate(erase_step,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked erase_step eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Time.
destruct(IH (clock start-clock before) ltac:(lia) before At eq_refl) as(key & len & level & K & L & Lv & Bound).
assert(Row:reached Qz1e.entry_call start erase_step(dec_clock before)) by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
destruct(delete_row_cursor start (proj1 M) (dec_clock before) s key len level Row ltac:(intros j H;contradiction) K L Lv Bound Run) as(j & J & Cap).
exists key,len,j;split;[unfold has_word;rewrite(framed_sound (strlit "key") erase_step eq_refl _ _ _ Run I);exact K|].
split;[unfold has_word;rewrite(framed_sound (strlit "klen") erase_step eq_refl _ _ _ Run I);exact L|exact(conj J Cap)].
Qed.
End Qz93f.

Module Qz940.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz35c Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import ProtectedGlobal Qz2b5 Qz4d Qz4e.
Import alignment.
Definition descent_stack {F}(s:state 64 F) fs:=exists hp fp sp res,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\has_word s top_key(parent_of fs) /\has_word s(strlit "res")res /\
deletion_stack(memory s)(w2n sp)fs /\layout_stack(memory s)scratchStart fs.
Lemma descent_ready {F}(s:state 64 F) fs:descent_stack s fs ->ready_unwind s fs scratchStart.
Proof.
intros(hp & fp & sp & res & P & O & T & R & Chain & Layout);exists hp,fp,sp,(w2n sp),res.
split;[exact P|split;[exact O|]];destruct O as(_ & _ & Lo & Ord & _);auto 8.
Qed.
Lemma initial_descent_stack {F}(s:state 64 F):guest_arenas s ->descent_stack(delete_start s)[].
Proof.
intros(hp & fp & sp & P & O);exists hp,fp,sp,(n2w 0);split;[exact P|split;[exact O|]].
split;[reflexivity|split;[reflexivity|split;[exact Logic.I|constructor]]].
Qed.
Lemma allocated_scratch_alignment {F} ext(s t:state 64 F) sp q:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) ->evaluate(allocating_push ext,s)=(None,t) ->aligned 3 q.
Proof.
intros C Sp Final Run;destruct(normal_bind _ _ _ _ _ _ _ Run) as(vs & pc & ls & sh & rv & z & u & [= <-] & Look & Alloc & Fill & ->).
unfold lookup_code in Look;rewrite C,scratch_lookup_sized in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply(scratch_sized_return(n2w 40) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & P & Fr & Above & Room & -> & Mem & G).
lazymatch type of Fill with evaluate(?b,?entry)=_=>pose proof(full_globals_sound _ _ (preserves_key_sound (strlit "scratch_ptr") 0) b ltac:(destruct ext;reflexivity) entry u None (eq_trans Cz C) Fill) as Same end.
change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q)) in Final.
rewrite Same in Final;change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q)) in Final.
rewrite G,FLOOKUP_UPDATE in Final;injection Final as <-.
unfold scratch_base;change(n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.
Lemma descent_stack_push {F} ext(s t:state 64 F) fs:mapped s ->descent_stack s fs ->
push_record_inputs s ext scratchStart ->evaluate(allocating_push ext,s)=(None,t) ->
exists q,descent_stack t(q::fs).
Proof.
intros M (hp & fp & sp & res & P & O & Top & Res & Chain & Layout) Input Run.
assert(A:guest_arenas s) by(exists hp,fp,sp;auto).
destruct P as(Hp & Fp & Sp);pose proof O as(_ & _ & Lower & Order & _).
assert(Positive:0<w2n fp) by(change(2952790016<=w2n fp) in Lower;lia).
destruct(allocated_record_layout ext s t sp fp fs scratchStart (proj1 M) Sp Fp ltac:(lia) Top Chain Layout Input Run)
as(q & T & G & B & Room & Ch & La).
assert(Al:aligned 3 q) by(eapply(allocated_scratch_alignment ext s t sp q (proj1 M) Sp);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Run]).
assert(NewOrder:ordered_arenas hp fp q).
{ destruct O as(Lo & Hi & Floor & Le & Cap & Ah & Af & As);unfold ordered_arenas;repeat split;try assumption;lia. }
exists q,hp,fp,q,res;split;[unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;auto|split;[exact NewOrder|split;[exact T|split;[|exact(conj Ch La)]]]].
unfold has_word;rewrite(framed_sound (strlit "res")(allocating_push ext) ltac:(destruct ext;reflexivity) _ _ _ Run I);exact Res.
Qed.
End Qz940.

Module Qz941.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qzb3 Qz3b8 Qz2d2 Qz9a Qz64 Qz5f2.
Import asm.
Definition kind_guard:=Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 0)):exp 64.
Definition reject_hash:=If kind_guard (panLang.Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)]) panLang.Skip.
Lemma reject_hash_normal {F}(s t:state 64 F) tag:code s=guest_table ->has_word s(strlit "k")tag ->
evaluate(reject_hash,s)=(None,t) ->tag<>n2w 0 /\t=s.
Proof.
intros C K Run;assert(Q:eval s kind_guard=Some(ValWord(if bool_decide(tag=n2w 0) then n2w 1 else n2w 0))) by(unfold kind_guard;cbn [eval];rewrite K;reflexivity).
unfold reject_hash in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite Q in Run.
destruct(bool_decide(tag=n2w 0)) eqn:B;cbn [bool_decide negb] in Run.
- exfalso;exact(mpt_fail_cannot_finish _ _ _ _ C Run I).
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;injection Run as <-;split;[intro E;subst;discriminate B|reflexivity].
Qed.
Definition dispatch_path:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second].
Definition kind_dispatch:=match erase_step with Seq _ (If _ _ (Dec _ _ _ (Seq _ (Seq _ tail))))=>tail|_=>panLang.Skip end.
Definition dispatch_marker(p:prog 64):=match p with If(Cmp asm.Equal(Var Local k)(panLang.Const _))(Seq(Assign Local r (Var Local n))_) (If _ _ _) =>
bool_decide(k=strlit "k") &&bool_decide(r=strlit "res") &&bool_decide(n=strlit "node")|_=>false end.
Example installed_dispatch_path:unique_route dispatch_path dispatch_marker erase_step kind_dispatch.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_statement_edge {F}a b(s t:state 64 F):a<>b ->child_run(Seq a b)s b t ->evaluate(a,s)=(None,t).
Proof. intros Ne Edge;inversion Edge;subst;congruence || assumption. Qed.
Lemma else_edge {F}g a b(s t:state 64 F):a<>b ->child_run(If g a b)s b t ->t=s /\eval s g=Some(ValWord(n2w 0)).
Proof.
intros Ne Edge;inversion Edge;subst;split;[reflexivity|].
match goal with E:(if negb(bool_decide(?w=n2w 0)) then _ else _)=_ |- _=>
destruct(bool_decide(w=n2w 0)) eqn:B in E;[apply bool_decide_spec in B;subst;assumption|cbn in E;contradiction] end.
Qed.
Definition dispatch_locals {F}(s:state 64 F) tag:=set_var(strlit "k")(ValWord tag)(set_var(strlit "go")(ValWord(n2w 0))s).
Theorem dispatch_trace {F}(s t:state 64 F) node:code s=guest_table ->has_word s(strlit "node")node ->
follows_route dispatch_path erase_step s kind_dispatch t ->
let tag:=theWord(memory s node) in node<>n2w 0 /\tag<>n2w 0 /\evaluate(invalidate_site,dispatch_locals s tag)=(None,t).
Proof.
intros C Nn Path tag;destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & p4 & u4 & [= <-] & E4 & p5 & u5 & [= <-] & E5 & _ & <-).
apply second_statement_edge in E1;[|discriminate];destruct(assignment_state _ _ _ _ E1) as(v & [= <-] & ->).
apply else_edge in E2;[|discriminate];destruct E2 as(-> & Non).
assert(Ne:node<>n2w 0).
{ intro Z;subst node;cbn [eval] in Non.
change(FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 0))s))(strlit "node")=Some(ValWord(n2w 0))) in Nn;rewrite Nn in Non;discriminate. }
apply second_statement_edge in E4;[|discriminate];apply second_statement_edge in E5;[|discriminate].
inversion E3;subst.
set(before:=set_var(strlit "go")(ValWord(n2w 0))s) in *.
assert(N0:has_word before(strlit "node")node) by exact Nn.
assert(Cell:memory before(node+n2w 0)%w=Word tag).
{ rewrite(proj1 WORD_ADD_0);change(memory s node=Word(theWord(memory s node)));destruct(memory s node);reflexivity. }
pose proof(node_field_value before node 0 tag val N0 Cell H5) as ->.
change(evaluate(reject_hash,dispatch_locals s tag)=(None,u4)) in E4.
destruct(reject_hash_normal (dispatch_locals s tag) u4 tag C ltac:(reflexivity) E4) as(Nonzero & ->);auto.
Qed.
End Qz941.

Module Qz942.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz941 Qz93d Qz93e.
Lemma dispatch_word_local {F}(s:state 64 F) tag k w:k<>strlit "k" ->k<>strlit "go" ->
has_word s k w ->has_word(dispatch_locals s tag)k w.
Proof. intros A B W;unfold dispatch_locals,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact W. Qed.
Theorem live_dispatch_data {F}(s t:state 64 F) live node key len floor:
code s=guest_table ->has_word s(strlit "node")node ->live_child live node ->delete_nodes_closed(memory s)live ->
nibble_slice s key len floor ->follows_route dispatch_path erase_step s kind_dispatch t ->
let tag:=theWord(memory s node) in live node /\tag<>n2w 0 /\has_word t(strlit "node")node /\has_word t(strlit "k")tag /\
theWord(memory t node)=tag /\delete_nodes_closed(memory t)live /\nibble_slice t key len floor /\globals t=globals s /\
(forall k w,k<>strlit "k" ->k<>strlit "go" ->has_word s k w ->has_word t k w).
Proof.
intros C Nn Live Closed Slice Path tag;destruct(dispatch_trace _ _ _ C Nn Path) as(Non & Good & Run).
set(pre:=dispatch_locals s tag) in *.
assert(Node:has_word pre(strlit "node")node) by exact Nn.
destruct(invalidate_footprint pre t node C Node Run) as(Loc & _).
destruct(invalidate_call_words pre t node C Node Run) as(Gl & Changes).
assert(Same:memory t node=memory pre node).
{ rewrite Changes;destruct(decide _) as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];rewrite <-(proj1 WORD_ADD_0 node) in Eq at 2;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
destruct Live as[Z|Live];[contradiction|];split;[exact Live|split;[exact Good|split;[unfold has_word;rewrite Loc;exact Node|split;[unfold has_word;rewrite Loc;reflexivity|]]]].
split;[rewrite Same;reflexivity|split;[exact(invalidated_closed_nodes pre t live node C Node Run Closed)|split;[exact(invalidate_key_slice pre t node key len floor C Node Run Slice)|split;[exact Gl|]]]].
intros k w A B W;unfold has_word;rewrite Loc;exact(dispatch_word_local s tag k w A B W).
Qed.
End Qz942.

Module Qz943.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qz922 Qzb3 Qz31e Qz923.
Import Qz93f.
Fixpoint branch_framed (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_second::rest,Seq a b=>framed key a &&branch_framed key rest b
|declaration_tail::rest,Dec k _ _ b=>negb(bool_decide(key=k)) &&branch_framed key rest b
|conditional_no::rest,If _ _ b=>branch_framed key rest b
|_,_=>false end.
Lemma branch_local {F} ds p goal key(s t:state 64 F):branch_framed key ds p=true ->
follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Safe Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
destruct d,p;try discriminate Safe;injection Child as <-;
try (apply andb_true_iff in Safe as(Keep & Safe));rewrite(IH _ _ Safe Steps);
inversion Edge;subst;try reflexivity.
+ eapply(framed_sound _ _ Keep);[eassumption|exact Logic.I].
+ cbn [set_var set_locals locals];apply slot_update_unequal;exact Keep.
Qed.
Definition branch_route:=[seq_second;conditional_no;declaration_tail;seq_second;seq_second;conditional_no;conditional_no;conditional_no].
Example reached_branch_path:
sole_parent erase_row_marker erase_loop /\unique_route branch_route index_marker erase_step delete_index_binding.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_delete_branch_cursor {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start delete_index_binding s ->exists key len level,
has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\w2n level<w2n len.
Proof.
intros M B Site;destruct reached_branch_path as(Parent & Route).
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) Site) as(row & Seen & Path).
destruct(recover_sole_parent _ _ _ _ _ Parent (proj1 M) Seen eq_refl) as(head & Loop & Edge).
destruct(reached_delete_loop_cursor start head M B Loop) as(key & len & lev & K & L & Lv & Cap).
assert(Same:locals row=locals head) by(inversion Edge;subst;reflexivity).
assert(K':has_word s(strlit "key")key) by(unfold has_word;rewrite(branch_local branch_route erase_step delete_index_binding (strlit "key") _ _ eq_refl Path),Same;exact K).
assert(L':has_word s(strlit "klen")len) by(unfold has_word;rewrite(branch_local branch_route erase_step delete_index_binding (strlit "klen") _ _ eq_refl Path),Same;exact L).
assert(V':has_word s(strlit "level")lev) by(unfold has_word;rewrite(branch_local branch_route erase_step delete_index_binding (strlit "level") _ _ eq_refl Path),Same;exact Lv).
exists key,len,lev;repeat split;try assumption;exact(reached_delete_index_room start s lev len (proj1 M) Site V' L' Cap).
Qed.
End Qz943.

Module Qz944.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz93f Qz91b Qz3b8 Qz913 Qzb3.
Definition delete_row_operands {F}(s:state 64 F):=exists live node key len floor,
has_word s(strlit "node")node /\live_child live node /\delete_nodes_closed(memory s)live /\
has_word s(strlit "key")key /\has_word s(strlit "klen")len /\nibble_slice s key len floor /\floor<=scratchStart.
Lemma cut_dispatch {F}(s t:state 64 F) rest target:
follows_route(dispatch_path++rest)erase_step s target t ->
exists u,follows_route dispatch_path erase_step s kind_dispatch u /\follows_route rest kind_dispatch u target t.
Proof.
intros(p & u & [= <-] & A & p2 & u2 & [= <-] & B & p3 & u3 & [= <-] & C & p4 & u4 & [= <-] & D & p5 & u5 & [= <-] & E & Tail).
exists u5;split;[|exact Tail];do 5 (eexists; eexists;split;[reflexivity|split;[eassumption|]]);split;reflexivity.
Qed.
Lemma checked_kind_else {F}(s t:state 64 F) a b tag i:
has_word s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s b t ->a<>b ->
tag<>n2w i /\t=s.
Proof.
intros K Edge Diff;destruct(else_edge _ _ _ _ _ Diff Edge) as(-> & Test);split;[|reflexivity].
intro Eq;subst tag;cbn [eval] in Test;rewrite K in Test;cbn [ValWord asm.word_cmp] in Test;rewrite bool_decide_eq_true_2 in Test by reflexivity;discriminate.
Qed.
Example branch_push_from_index:unique_route [declaration_tail]
(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end)
delete_index_binding(allocating_push false).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem branch_push_operands_from_row {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall s,reached Qz1e.entry_call start erase_step s ->delete_row_operands s) ->
reached Qz1e.entry_call start(allocating_push false)st ->push_record_inputs st false scratchStart.
Proof.
intros M Start Inputs At;destruct(recover_route _ _ _ _ _ _ branch_push_from_index (proj1 M) At) as(idx & Site & p & en & [= <-] & Decl & _ & <-).
destruct(recover_route _ _ _ _ _ _ (proj2 reached_branch_path) (proj1 M) Site) as(row & Seen & Path).
destruct(Inputs row Seen) as(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling).
destruct(cut_dispatch row idx [conditional_no;conditional_no;conditional_no] delete_index_binding Path) as(d & Prefix & Tail).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ (proj1 M) _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(NotLeaf & ->).
destruct(checked_kind_else _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(NotExt & ->).
apply else_edge in E3;[|discriminate];destruct E3 as(-> & _).
destruct(Tree node Member) as(_ & _ & Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt) as(Room & _).
destruct(reached_delete_branch_cursor start d M Start Site) as(k & n & lv & Ks & Ls & Level & Strict).
pose proof(Vars (strlit "key") key ltac:(discriminate) ltac:(discriminate) K) as Key;pose proof(Vars (strlit "klen") len ltac:(discriminate) ltac:(discriminate) L) as Len.
unfold has_word in Ks,Ls;rewrite Key in Ks;injection Ks as <-;rewrite Len in Ls;injection Ls as <-.
inversion Decl;subst;eapply(branch_inputs_from_key _ key lv (w2n len) node scratchStart);[exact Key|exact Level|exact Nd|exact(proj2 KeySlice)|exact Strict|exact Room|eassumption].
Qed.
End Qz944.

Module Qz945.
Import Qze3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Definition exact_invalidate(p:prog 64):=match p with panLang.Call(Some(None,None)) f [Var Local k]=>bool_decide(f=strlit "node_invalidate") &&bool_decide(k=strlit "node")|_=>false end.
Definition dispatch_parent(p:prog 64):=match p with Seq a b=>exact_invalidate a &&dispatch_marker b|_=>false end.
Definition other_invalidate_parent(p:prog 64):=immediate_mark exact_invalidate p && negb(dispatch_parent p).
Definition descent_callees(f:funname):=List.existsb(fun n=>bool_decide(f=n))(List.map strlit
["_collapse_branch";"alloc";"common_prefix_length";"memcpy";"memeq";"min";"mpt_fail";"nibbles_concat";"node_invalidate";"node_new_ext";"node_new_leaf";"scratch_alloc";"trap_with"]).
Example descent_callee_exclusion:forallb(excluded_entry other_invalidate_parent descent_callees)(functions guestAst)=true /\
excludes_site other_invalidate_parent descent_callees erase_loop=true.
Proof. vm_compute;split;reflexivity. Qed.
Example invalidate_origins:origins_checked exact_invalidate(immediate_mark exact_invalidate)no_origin /\
guest_sites dispatch_parent Qz1e.entry_call=[Seq invalidate_site kind_dispatch].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_dispatch_path:=[seq_second;conditional_no;declaration_tail;seq_second].
Example invalidate_parent_route:unique_route pre_dispatch_path dispatch_parent erase_step(Seq invalidate_site kind_dispatch).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem invalidate_extent_from_rows {F}(start head st:state 64 F)node:
code start=guest_table ->reached Qz1e.entry_call start erase_loop head ->
(forall row,reached Qz1e.entry_call start erase_step row ->delete_row_operands row) ->
reached erase_loop head invalidate_site st ->has_word st(strlit "node")node ->w2n node+32<=scratchStart.
Proof.
intros C Loop Inputs Site Nn;pose proof(path_code _ _ C _ _ Loop) as Ch.
destruct invalidate_origins as((D & P) & Only).
destruct(reached_incoming _ _ _ D P erase_loop head st invalidate_site Ch eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(excluded_reach _ _ (proj1 descent_callee_exclusion) erase_loop head p before Ch (proj2 descent_callee_exclusion) At) as No.
unfold other_invalidate_parent in No;rewrite Marked in No;destruct(dispatch_parent p) eqn:Which;[|discriminate No].
assert(Global:reached Qz1e.entry_call start p before) by(eapply reached_trans;[exact Loop|exact At]).
pose proof(reached_selected _ _ _ _ _ C Global Which) as I;rewrite Only in I;destruct I as[<-|[]].
assert(Same:st=before) by(inversion Edge;subst;reflexivity);subst st.
destruct(recover_route _ _ _ _ _ _ invalidate_parent_route C Global) as(row & Seen & Path).
destruct(Inputs row Seen) as(live & n & key & len & floor & N & Cut & Tree & _).
unfold has_word in Nn;rewrite(branch_local pre_dispatch_path erase_step _ (strlit "node") _ _ eq_refl Path),N in Nn;injection Nn as <-.
destruct Cut as[->|In];[vm_compute;discriminate|exact(proj1(Tree n In))].
Qed.
End Qz945.

Module Qz946.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz93f Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz91d Qz2d0.
Definition ext_dispatch_tail:=[conditional_no;conditional_yes;declaration_tail;declaration_tail;binding_tail;conditional_no].
Example ext_row_route:unique_route(dispatch_path++ext_dispatch_tail) extension_push_mark erase_step(allocating_push true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma checked_kind_yes {F}(s t:state 64 F) a b tag i:
has_word s(strlit "k")tag ->child_run(If(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))a b)s a t ->a<>b ->
tag=n2w i /\t=s.
Proof.
intros K Edge Ne;assert(Q:eval s(Cmp asm.Equal(Var Local(strlit "k"))(Const(n2w i)))=Some(ValWord(if bool_decide(tag=n2w i) then n2w 1 else n2w 0))) by(cbn [eval];rewrite K;reflexivity).
inversion Edge;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |- _=>first[rewrite Q in H;injection H as <-|fail 1] end.
destruct(bool_decide(tag=n2w i)) eqn:D;[apply bool_decide_spec in D;exact D|congruence || (cbn in *;congruence)].
Qed.
Theorem extension_push_operands_from_row {F}(start st:state 64 F):mapped start ->
(forall s,reached Qz1e.entry_call start erase_step s ->delete_row_operands s) ->
reached Qz1e.entry_call start(allocating_push true)st ->push_record_inputs st true scratchStart.
Proof.
intros M Inputs At;destruct(recover_route _ _ _ _ _ _ ext_row_route (proj1 M) At) as(row & Seen & Path).
destruct(Inputs row Seen) as(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling).
destruct(cut_dispatch row st ext_dispatch_tail _ Path) as(d & Prefix & Tail).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ (proj1 M) _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & D1 & p4 & u4 & [= <-] & D2 & p5 & u5 & [= <-] & Bind & p6 & u6 & [= <-] & Cond & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(_ & ->).
destruct(checked_kind_yes _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(IsExt & ->).
destruct(Tree node Member) as(_ & Ext & _);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl) as(Room & _).
assert(DispatchCode:code d=guest_table).
{ unfold dispatch_path in Prefix;destruct Prefix as(b & v1 & _ & P1 & b2 & v2 & _ & P2 & b3 & v3 & _ & P3 & b4 & v4 & _ & P4 & b5 & v5 & _ & P5 & _ & <-).
exact(child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Seen) P1) P2) P3) P4) P5). }
assert(Cu:code u4=guest_table) by(exact(child_code _ _ _ _ (child_code _ _ _ _ DispatchCode D1) D2)).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)
as(b & ls & rt & val & z & _ & _ & ->).
apply else_edge in Cond;[|discriminate];destruct Cond as(-> & _).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in
destruct(shaped_one v(eq_sym Sh)) as(w & ->);clear Sh end.
exists node;split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd|split;[exact Room|]].
do 2 eexists;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End Qz946.

Module Qz947.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz93f Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Definition clear_cell off:=panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)).
Definition clear_tail:=Seq(clear_cell 160)(Seq(clear_cell 168)collapse_delete_site).
Definition clear_mark (off:N)(p:prog 64):=match p with panLang.Store(Op asm.Add[Var Local k;Const n])(Const z)=>
bool_decide(k=strlit "node") &&bool_decide(n=n2w off) &&bool_decide(z=n2w 0)|_=>false end.
Definition clear_pair_mark(p:prog 64):=match p with Seq a (Seq b _) =>clear_mark 160 a &&clear_mark 168 b|_=>false end.
Definition clear_choice_path:=[conditional_no;conditional_no;conditional_yes;conditional_no].
Example clear_pair_route:unique_route(dispatch_path++clear_choice_path) clear_pair_mark erase_step clear_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example clear_sites:unique_route [seq_first](clear_mark 160) clear_tail(clear_cell 160) /\
unique_route [seq_second;seq_first](clear_mark 168) clear_tail(clear_cell 168).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma if_locals_same {F}g a b(s t:state 64 F) p:child_run(If g a b)s p t ->s=t.
Proof. inversion 1;reflexivity. Qed.
Lemma clear_pair_node_room {F}(start s:state 64 F):code start=guest_table ->
(forall row,reached Qz1e.entry_call start erase_step row ->delete_row_operands row) ->
reached Qz1e.entry_call start clear_tail s ->exists node,has_word s(strlit "node")node /\w2n node+176<=scratchStart.
Proof.
intros C Inputs Site;destruct(recover_route _ _ _ _ _ _ clear_pair_route C Site) as(row & Seen & Path).
destruct(cut_dispatch row s clear_choice_path _ Path) as(d & Prefix & Tail).
destruct(Inputs row Seen) as(live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Cap).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ C _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & _).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & p4 & u4 & [= <-] & E4 & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(NotLeaf & ->).
destruct(checked_kind_else _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(NotExt & ->).
apply if_locals_same in E3,E4;subst u3 u4.
destruct(Tree node Member) as(_ & _ & Branch);rewrite TagMem in Branch;destruct(Branch Nonzero NotLeaf NotExt) as(Room & _);exists node;auto.
Qed.
Theorem clear_sites_from_rows {F}(start s:state 64 F)off node:code start=guest_table ->
(forall row,reached Qz1e.entry_call start erase_step row ->delete_row_operands row) ->List.In off [160;168] ->
reached Qz1e.entry_call start(clear_cell off)s ->has_word s(strlit "node")node ->w2n node+176<=scratchStart.
Proof.
intros C Inputs [<-|[<-|[]]] Site Nn.
- destruct(recover_route _ _ _ _ _ _ (proj1 clear_sites) C Site) as(pre & At & p & u & [= <-] & Edge & _ & <-).
destruct(clear_pair_node_room start pre C Inputs At) as(n & N & Room);inversion Edge;subst;unfold has_word in Nn;rewrite N in Nn;now injection Nn as <-.
- destruct(recover_route _ _ _ _ _ _ (proj2 clear_sites) C Site) as(pre & At & p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & _ & <-).
apply second_statement_edge in E1;[|discriminate];destruct(store_keeps_bindings _ _ _ _ E1) as(Loc & _).
destruct(clear_pair_node_room start pre C Inputs At) as(n & N & Room);inversion E2;subst;unfold has_word in Nn;rewrite Loc,N in Nn;now injection Nn as <-.
Qed.
End Qz947.

Module Qz948.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz51 Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Lemma frame_descent_stack {F}(s t:state 64 F) fs:descent_stack s fs ->
globals t=globals s ->FLOOKUP(locals t)top_key=FLOOKUP(locals s)top_key ->
FLOOKUP(locals t)(strlit "res")=FLOOKUP(locals s)(strlit "res") ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->descent_stack t fs.
Proof.
intros(hp & fp & sp & res & P & O & Top & Res & Ch & La) Gl T R High.
pose proof O as(_ & _ & Floor & Ord & _);exists hp,fp,sp,res;split;[unfold arena_pointers;rewrite Gl;exact P|split;[exact O|]].
unfold has_word;rewrite T,R;split;[exact Top|split;[exact Res|split]].
- apply(stack_above _ _ _ _ Ch);intros;apply High;lia.
- apply(layout_stack_above _ _ _ _ _ Ch La);intros;apply High;lia.
Qed.
Lemma invalidate_descent_stack {F}(s t:state 64 F) fs node:code s=guest_table ->
has_word s(strlit "node")node ->w2n node+32<=scratchStart ->descent_stack s fs ->
evaluate(invalidate_site,s)=(None,t) ->descent_stack t fs.
Proof.
intros C Nn Room Stack Run;destruct(invalidate_footprint s t node C Nn Run) as(Loc & _).
destruct(invalidate_call_words s t node C Nn Run) as(Gl & Effect).
apply(frame_descent_stack s t fs Stack Gl);try now rewrite Loc.
intros a High;rewrite Effect;destruct(decide _) as[Hit|];[|reflexivity].
destruct Hit as[Eq|[Eq|[Eq|[]]]];subst a;rewrite frame_slot_offset in High by(assert(scratchStart<dimword 64) by(vm_compute;reflexivity);lia);lia.
Qed.
Lemma store_descent_stack {F}(s t:state 64 F) fs addr rhs a w:descent_stack s fs ->
eval s addr=Some(ValWord a) ->eval s rhs=Some(ValWord w) ->w2n a<scratchStart ->
evaluate(panLang.Store addr rhs,s)=(None,t) ->descent_stack t fs.
Proof.
intros Stack A V Low Run;destruct(stored_word s t addr rhs a w A V Run) as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Run) as(L & G).
apply(frame_descent_stack s t fs Stack G);[rewrite L;reflexivity|rewrite L;reflexivity|intros x High;apply Other;intro Eq;subst;lia].
Qed.
Theorem collapse_descent_stack {F}(s t:state 64 F) fs:mapped s ->descent_stack s fs ->
evaluate(collapse_delete_site,s)=(None,t) ->descent_stack t fs.
Proof.
intros M (hp & fp & sp & res & P & O & T & R & Ch & La) E.
assert(D:FLOOKUP guest_table(strlit "_collapse_branch")=Some([(strlit "node",One)],(function_body guestFn__collapse_branch,One))) by(vm_compute;reflexivity).
assert(Result:exists w,has_word t(strlit "res")w) by(eapply scalar_result_call;[rewrite(proj1 M);exact D|exact E]).
destruct Result as(w & W).
destruct(assignment_call _ _ _ _ _ E) as(args & pc & ls & sh & v & z & Args & Look & Run & ->).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
destruct(mapped_branch_frame entry z hp fp sp v M P O Run) as(next & Rise & P' & O' & High).
exists next,fp,sp,w;split;[exact P'|split;[exact O'|split;[|split;[exact W|split]]]].
- unfold has_word;cbn [set_var set_kvar set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- change(deletion_stack(memory z)(w2n sp)fs);apply(stack_above _ _ _ _ Ch);intros;apply High;destruct O as(_ & _ & _ & Ord & _);lia.
- change(layout_stack(memory z)scratchStart fs);apply(layout_stack_above _ _ _ _ _ Ch La);intros;apply High;destruct O as(_ & _ & _ & Ord & _);lia.
Qed.
End Qz948.

Module Qz949.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz89 Qz5f2 Qz55 Qz337 Qz380 Qz81 Qz1c Qzf Qz7c Qz19 Qz1c5 Qz8c Qz5f3 Qz920.
Definition layout_step {F} root(start:state 64 F) keys p:=forall s t fs,
reached root start p s ->mapped s ->word_locals keys s ->descent_stack s fs ->evaluate(p,s)=(None,t) ->
exists gs,descent_stack t gs.
Lemma layout_bind {F}(s:state 64 F) fs k v:k<>top_key ->k<>strlit "res" ->descent_stack s fs ->descent_stack(set_var k v s)fs.
Proof.
intros A B Stack;apply(frame_descent_stack s _ fs Stack);try reflexivity;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_leave {F}(s t:state 64 F) fs k:k<>top_key ->k<>strlit "res" ->descent_stack t fs ->descent_stack(leave_local s t k)fs.
Proof.
intros A B Stack;apply(frame_descent_stack t _ fs Stack);try reflexivity;unfold leave_local;cbn [set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
Qed.
Lemma layout_seq {F} root(start:state 64 F)keys a b:
forallb(fun k=>Qz42.framed k a)keys=true ->layout_step root start keys a ->layout_step root start keys b ->layout_step root start keys(Seq a b).
Proof.
intros Fr A B s t fs At M W Stack Run;destruct(seq_done _ _ _ _ Run) as(u & First & Next).
destruct(A s u fs (reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) M W Stack First) as(gs & St).
eapply(B u t gs);[eapply reached_child;[exact At|apply seq_right_run,First]|exact(mapped_preserved _ _ _ _ First M)| |exact St|exact Next].
intros k In;destruct(W k In) as(w & H);exists w;unfold has_word;rewrite(framed_sound _ _ (proj1(List.forallb_forall _ _) Fr k In) _ _ _ First I);exact H.
Qed.
Lemma layout_if {F} root(start:state 64 F)keys g a b:layout_step root start keys a ->layout_step root start keys b ->layout_step root start keys(If g a b).
Proof.
intros A B s t fs At M W St E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|] eqn:G;try discriminate.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g a b s w G)) as R;destruct(negb _);[exact(A _ _ _ R M W St E)|exact(B _ _ _ R M W St E)].
Qed.
Lemma layout_decl {F} root(start:state 64 F) keys k sh e q:k<>top_key ->k<>strlit "res" ->
(forall(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w) ->layout_step root start(k::keys)q ->layout_step root start keys(Dec k sh e q).
Proof.
intros Ne Nr Word Tail s t fs At M Keys St E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & z & Read & R & Run & ->).
destruct(Word s v Read) as(w & ->);destruct(Tail _ _ fs R M (word_locals_bind _ _ _ _ Keys)(layout_bind _ fs _ _ Ne Nr St) Run) as(gs & Next).
exists gs;now apply layout_leave.
Qed.
Lemma layout_read_binding {F} root(start:state 64 F) keys k f args q:
k<>top_key ->k<>strlit "res" ->erase_read_env f=true ->layout_step root start (k::keys) q ->
layout_step root start keys(DecCall k One f args q).
Proof.
intros Ne Nr Allowed Tail s t fs At M W Stack E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[pc [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[res|] z] eqn:Run;[destruct res|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;injection E as -> <-.
assert(Enter:entry_call s f args pc ls rt) by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ s _ _ _ _ _ Enter Run S T)) as Cont.
destruct(shaped_one _ S) as[w ->].
rewrite(proj1 M) in L;pose proof(erase_reads_sound f Allowed vs pc ls rt L (set_locals ls(dec_clock s)) z _ (proj1 M) Run) as Obs.
set(saved:=set_locals(locals s)z).
assert(Chain:descent_stack saved fs) by(apply(frame_descent_stack s saved fs Stack);[exact(f_equal snd Obs)|reflexivity|reflexivity|intros;exact(f_equal(fun m=>fst m a) Obs)]).
destruct(Tail _ _ fs Cont (mapped_preserved _ _ _ _ Run M) (word_locals_bind _ _ _ _ W) (layout_bind saved fs _ _ Ne Nr Chain) Body) as(gs & Next).
exists gs;now apply layout_leave.
Qed.
End Qz949.

Module Qz94a.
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
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz41 Qz5c Qz51.
Import Qz10 Qz337 Qz5f0 Qz5ef Qz5f4 Qz5ee.
Import Qz850 Qz84e Qz120 Qz7da Qzcb Qz11.
Import Qz852 Qz89f.
Import Qz369 Qzb3 Qzc7 Qz80 Qz2d8 Qz1d6 Qz76 Qzb7 Qz1ee Qz7b.
Import Qz1e Qz723 Qz6d8 Qz2d6 Qz75a.
Import Qz76c.
Import Qz397.
Import Qz851 Qz5f5 Qz5f1 Qz2ac.
Import Qzf Qz93b Qz8a0 Qz8a7 Qz8a6.
Definition descent_record_layout {F} root(start:state 64 F):=forall s mid,
reached root start (function_body guestFn__mpt_delete_node_body)s ->mapped s ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
enters_loop stack_guard mid=true ->exists fs,ready_unwind mid fs scratchStart.
Theorem layout_delete_budget {F}root(start:state 64 F):
descent_record_layout root start ->
reached_budget root start (function_body guestFn__mpt_delete_node_body) transition_delete_price.
Proof.
intros Descent s r t k At M.
assert(B:work_at s (function_body guestFn__mpt_delete_node_body) (2+(2+(2+(1+(counted_down+(1+(transition_up+2)))))))).
{ do 3 (apply checked_declare;intros ? [= <-] _).
change(work_at (delete_start s) (Seq(While descent_guard erase_step)
(Seq(While stack_guard erase_unwind)(panLang.Return(named "res")))) (1+(counted_down+(1+(transition_up+2))))).
apply seq_work_after.
- intros o u h;exact(mapped_erase_descent_work (delete_start s) o u h M).
- intros mid Down.
apply seq_work_after.
+ intros o u h;destruct(enters_loop stack_guard mid) eqn:Guard.
* destruct(Descent s mid At M Down Guard) as(fs & Ready).
exact(ready_unwind_work mid u fs scratchStart o h (mapped_preserved _ _ _ _ Down M) Ready).
* intros Run NT Work;rewrite source_work_unfold in Work;cbn [work_layer] in Work;rewrite Guard in Work;injection Work as <-.
unfold transition_up;apply N.le_add_r.
+ intros u _ o z h _ _ W;rewrite source_work_unfold in W;cbn [work_layer] in W;injection W as <-;reflexivity. }
exact(B r t k).
Qed.
Theorem running_set_from_descent {F}(s:state 64 F):mapped s ->
descent_record_layout Qz1e.entry_call s ->
reached_budget Qz1e.entry_call s (function_body guestFn_mpt_set) running_set_price.
Proof.
intros M Slots;pose proof(proj1 M) as C;set(root:=Qz1e.entry_call).
pose proof(reached_put root s _ _ _ _ _ _ (trie_base_env root s) decl_mpt_insert_node (installed_running_insert s C)) as Ins.
pose proof(reached_put root s _ _ _ _ _ _ Ins decl_mpt_delete_node_body (layout_delete_budget root s Slots)) as Both.
pose proof(fold_property add_counted_call (fun m=>reached_env root s(normal_lookup m)) (add_counted_reached root s) trie_wrappers _ Both) as Env.
exact(Env _ _ _ _ _ declmpt_set running_set_checked).
Qed.
End Qz94a.

Module Qz94b.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz368 Qzc3.
Import Qz948 Qz89 Qz55 Qz337 Qz380 Qz81 Qz1c Qzf Qz7c Qz19 Qz1c5 Qz8c Qz5f3 Qz920.
Import Qz64 Qz949 Qzb3 Qz5f4 Qz5f2 Qz94a Qz50 Qz51.
Definition descent_site_bounds {F} root(start:state 64 F):=
(forall ext s,reached root start(allocating_push ext)s ->push_record_inputs s ext scratchStart) /\
(forall s node,reached root start invalidate_site s ->has_word s(strlit "node")node ->w2n node+32<=scratchStart) /\
(forall off s node,List.In off [160;168] ->reached root start(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0)))s ->
has_word s(strlit "node")node ->w2n node+176<=scratchStart).
Lemma layout_read_only {F} root(start:state 64 F)keys p:read_only erase_read_env p=true ->
Qz42.framed top_key p=true ->Qz42.framed(strlit "res")p=true ->layout_step root start keys p.
Proof.
intros Check T R s t fs At M W St E;pose proof(read_only_sound _ (@erase_reads_sound F) _ Check _ _ _ (proj1 M) E) as Obs.
exists fs;apply(frame_descent_stack s t fs St);[exact(f_equal snd Obs)|exact(framed_sound _ _ T _ _ _ E I)|exact(framed_sound _ _ R _ _ _ E I)|intros a _;exact(f_equal(fun m=>fst m a)Obs)].
Qed.
Lemma layout_res_assignment {F} root(start:state 64 F)keys e:
(forall(s:state 64 F)v,word_locals keys s ->eval s e=Some v ->exists w,v=ValWord w) ->
layout_step root start keys(Assign Local(strlit "res")e).
Proof.
intros Word s t fs At M W (hp & fp & sp & res & P & O & Top & R & Ch & La) E.
destruct(assignment_state _ _ _ _ E) as(v & Read & ->);destruct(Word s v W Read) as(w & ->).
exists fs,hp,fp,sp,w;split;[exact P|split;[exact O|split;[|split;[|exact(conj Ch La)]]]];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact Top|reflexivity].
Qed.
Lemma layout_zero_field {F} root(start:state 64 F)keys off:List.In off [160;168] ->List.In(strlit "node")keys ->
descent_site_bounds root start ->layout_step root start keys(panLang.Store(increment(strlit "node")(n2w off))(Const(n2w 0))).
Proof.
intros Field Key (_ & _ & Bounds) s t fs At M W St E;destruct(W _ Key) as(node & Nn).
pose proof(Bounds off s node Field At Nn) as Room;exists fs.
apply(store_descent_stack s t fs _ (Const(n2w 0)) (node+n2w off)%w (n2w 0) St (increment_eval _ _ _ _ Nn) eq_refl);[|exact E].
destruct Field as[<-|[<-|[]]];rewrite frame_slot_offset by(assert(scratchStart<dimword 64) by(vm_compute;reflexivity);lia);lia.
Qed.
Theorem installed_layout_row {F}root(start:state 64 F):descent_site_bounds root start ->layout_step root start [strlit "node"] erase_step.
Proof.
intros Bound;unfold erase_step,outer_step;cbn [first_loop function_body guestFn__mpt_delete_node_body body].
repeat first
[lazymatch goal with |-layout_step _ _ _ (DecCall _ _ (strlit "scratch_alloc") _ _)=>
intros s t fs At M W St E;first[destruct(descent_stack_push true s t fs M St (proj1 Bound true s At) E) as(q & New)|destruct(descent_stack_push false s t fs M St (proj1 Bound false s At) E) as(q & New)];exists(q::fs);exact New end
|lazymatch goal with |-layout_step _ _ _ (panLang.Call _ (strlit "node_invalidate") _)=>
intros s t fs At M W St E;destruct(W (strlit "node") ltac:(cbn;tauto)) as(node & Nn);exists fs;apply(invalidate_descent_stack s t fs node (proj1 M) Nn (proj1(proj2 Bound) s node At Nn) St E) end
|lazymatch goal with |-layout_step _ _ _ (panLang.Call _ (strlit "_collapse_branch") _)=>
intros s t fs At M W St E;exists fs;exact(collapse_descent_stack s t fs M St E) end
|apply (layout_zero_field _ _ _ 160);[cbn;tauto|cbn;tauto|exact Bound]
|apply (layout_zero_field _ _ _ 168);[cbn;tauto|cbn;tauto|exact Bound]
|apply layout_read_only;[vm_compute;reflexivity|reflexivity|reflexivity]
|apply layout_res_assignment;intros s v W Read;first[injection Read as <-;eexists;reflexivity|destruct(W (strlit "node") ltac:(cbn;tauto)) as(w & Word);change(FLOOKUP(locals s)(strlit "node")=Some v) in Read;rewrite Word in Read;injection Read as <-;eexists;reflexivity]
|apply layout_seq;[reflexivity| |]
|apply layout_if
|apply layout_decl;[discriminate|discriminate|intros;first[eapply scalar_load_word;eassumption|eapply delete_byte_word;eassumption]|]
|apply layout_read_binding;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
End Qz94b.

Module Qz94c.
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
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz922 Qz6f8 Qz8ad.
Example delete_body_excludes_writers:forallb(excluded_entry inner_marker arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_body_excludes_initializers:forallb(excluded_entry inner_marker init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delete_entry_arena_observer {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->
saved_pair_words Qz1e.entry_call s lower ->
inner_marker p=true ->reached Qz1e.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena inner_marker s u p lower delete_body_excludes_writers delete_body_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem live_delete_entry_arenas {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1e.entry_call start(function_body guestFn__mpt_delete_node_body)s ->guest_arenas s.
Proof.
intros M B Sites At;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Sites)) as(Standalone & Pairs).
eapply(delete_entry_arena_observer start s (function_body guestFn__mpt_delete_node_body) 0 M B Standalone Pairs eq_refl At);apply N.le_0_l.
Qed.
End Qz94c.

Module Qz94d.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz930 Qz93e Qz93f Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz89 Qz5f2 Qz55 Qz337 Qz380 Qz81 Qz1c Qzf Qz7c Qz19 Qz1c5 Qz8c Qz5f3 Qz920.
Import Qz94b Qz94a Qzb3 Qz93b Qzef Qz5f4 Qz365 Qz94c Qz8ad.
Theorem typed_delete_descent {F}root(start:state 64 F) g s t:
descent_site_bounds root start ->reached root start (While g erase_step)s ->mapped s ->
(exists fs,descent_stack s fs) ->evaluate(While g erase_step,s)=(None,t) ->exists fs,descent_stack t fs.
Proof.
intros Bound;revert t;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t At M Chain E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try discriminate E.
destruct(negb _) eqn:On;[|injection E as <-;exact Chain].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0) by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start erase_step(dec_clock s)) by(exact(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ _ G Nz Tick))).
destruct(evaluate(erase_step,dec_clock s)) as[[v|]u] eqn:Run.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Run) as Ord;destruct v;try contradiction;discriminate E.
- assert(L:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ Run);cbn [clock dec_clock set_clock] in *;lia).
destruct(erase_row_node _ _ Run) as(node & Nn);destruct Chain as(fs & Stack).
assert(Next:exists gs,descent_stack u gs).
{ eapply(installed_layout_row root start Bound _ _ fs Visit M);[intros k [<-|[]];exists node;exact Nn|exact Stack|exact Run]. }
exact(IH (clock u) L u eq_refl t (reached_child _ _ _ _ _ _ At (while_next_run _ _ _ _ _ _ G Nz Tick Run (or_introl eq_refl))) (mapped_preserved _ _ _ _ Run M) Next E).
Qed.
Definition delete_body_site_bounds {F}(start:state 64 F):=forall s,
reached Qz1e.entry_call start(function_body guestFn__mpt_delete_node_body)s ->
descent_site_bounds (While descent_guard erase_step)(delete_start s).
Theorem produced_descent_layout {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->delete_body_site_bounds start ->descent_record_layout Qz1e.entry_call start.
Proof.
intros M B P Sites s mid At Ms Run Active.
pose proof(live_delete_entry_arenas start s M B P At) as A.
destruct(typed_delete_descent _ _ descent_guard (delete_start s) mid (Sites _ At)(reached_root _ _) Ms
(ex_intro _ [] (initial_descent_stack s A)) Run) as(fs & St).
exists fs;apply descent_ready,St.
Qed.
End Qz94d.

Module Qz94e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.
Import Qz948 Qz51 Qz89 Qz5f2 Qz55 Qz337 Qz380 Qz81 Qz1c Qz7c Qz19 Qz1c5 Qz8c Qz5f3 Qz920.
Import Qz94b Qz936 Qz64 Qzb3 Qz5f4 Qz365 Qzf Qz94a Qz94d Qz94c Qz8ad.
Lemma null_delete_row {F}(s t:state 64 F):has_word s(strlit "node")(n2w 0) ->evaluate(erase_step,s)=(None,t) ->
t=set_var(strlit "res")(ValWord(n2w 0))(set_var(strlit "go")(ValWord(n2w 0))s).
Proof.
intros Null Run;rewrite erase_reset_site in Run;destruct(seq_done _ _ _ _ Run) as(mid & Reset & Tail).
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
unfold erase_tail in Tail;cbn [erase_step outer_step first_loop function_body guestFn__mpt_delete_node_body body] in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval] in Tail.
change(has_word (set_var(strlit "go")(ValWord(n2w 0))s)(strlit "node")(n2w 0)) in Null.
rewrite Null in Tail.
change(evaluate(Assign Local(strlit "res")(Const(n2w 0)),set_var(strlit "go")(ValWord(n2w 0))s)=(None,t)) in Tail.
destruct(assignment_state _ _ _ _ Tail) as(v & [= <-] & ->);reflexivity.
Qed.
End Qz94e.

Module Qz94f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qz922 Qzb3 Qz31e Qz923.
Import Qz921 Qz943 Qz944 Qz937 Qz93f Qz924.
Definition active_delete {F}(s:state 64 F):=exists w,eval s descent_guard=Some(ValWord w) /\w<>n2w 0.
Definition row_continuation {F}(start:state 64 F):=forall s t,reached Qz1e.entry_call start erase_step s ->
delete_row_operands s ->evaluate(erase_step,s)=(None,t) ->active_delete t ->delete_row_operands t.
Theorem reached_active_delete_head {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached Qz1e.entry_call start setter_body st ->setter_published_tree st) ->row_continuation start ->
reached Qz1e.entry_call start erase_loop s ->active_delete s ->delete_row_operands s.
Proof.
intros M Base Trees Step Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site -> Active.
destruct erase_loop_origins as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start s erase_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s.
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(en & Entry & Path).
destruct(reached_delete_live_root start en M Base Trees Entry) as(node & live & Nd & Closed & Valid).
destruct(reached_delete_entry_key start en M Base Entry) as(key & len & floor & K & L & Lv & Slice & Cap).
destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
exists live,node,key,len,floor;split;[exact Nd|split;[exact Valid|split;[exact Closed|split;[exact K|split;[exact L|exact(conj Slice Cap)]]]]].
- inversion Edge;subst.
assert(Run:evaluate(erase_step,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked erase_step eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Time.
assert(Old:active_delete before) by(exists w;auto).
pose proof(IH (clock start-clock before) ltac:(lia) before At eq_refl Old) as Ready.
assert(Row:reached Qz1e.entry_call start erase_step(dec_clock before)) by(eapply reached_child;[exact At|apply while_body_run with(w:=w);assumption]).
exact(Step _ _ Row Ready Run Active).
Qed.
Theorem reached_delete_row_operands {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall st,reached Qz1e.entry_call start setter_body st ->setter_published_tree st) ->row_continuation start ->
reached Qz1e.entry_call start erase_step s ->delete_row_operands s.
Proof.
intros M B Trees Step At;destruct(recover_sole_parent _ _ _ _ _ (proj1 reached_branch_path)(proj1 M) At eq_refl) as(head & Site & Edge).
inversion Edge;subst;apply(reached_active_delete_head start head M B Trees Step Site);exists w;auto.
Qed.
End Qz94f.

Module Qz950.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz924 Qz44f Qz41a.
Import Qz7c1 Qz935 Qz2f0 Qz31a.
Definition trie_allocation(p:prog 64):=match p with DecCall k _ f _ _=>
(bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")|_=>false end.
Example trie_allocation_checks:
List.forallb(excluded_entry trie_allocation before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry trie_allocation writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_trie_allocation {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site trie_allocation before_database_calls a=true ->
trie_allocation p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 trie_allocation_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem trie_allocation_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->trie_allocation p=true ->reached Qz1e.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ allocated_through(key_workspace_end out)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_trie_allocation first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_trie_allocation sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_trie_allocation sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_trie_allocation mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_trie_allocation mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_scratch d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable trie_allocation (proj2 trie_allocation_checks) p u T5 Mark) as(Val & Span).
assert(Floor:allocated_through(w2n sponge_frontier)(globals u)).
{ destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) (proj1 Mc) _ trie_allocation (proj2 trie_allocation_checks)
Marks Pure (post_sponge_cursor entry a b c M0 Base Mem Sha Sponge) p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Mc) Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
exists out;split;[|split;[exact Val|]];cycle 1.
- destruct Span as(h & H & Low & HighBound);destruct Floor as(h2 & H2 & Low2 & _);rewrite H in H2;injection H2 as <-.
exists h;split;[exact H|unfold key_workspace_end;lia].
-
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz950.

Module Qz951.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Definition published_handle_at {F}(s:state 64 F)(handle:word 64):=exists hp root sec live out,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
w2n handle+16<=w2n hp /\key_workspace_end out<=w2n handle /\(forall n,live n ->key_workspace_end out<=w2n n) /\
holds(trie_handle handle root sec)(memory s) /\delete_nodes_below(w2n hp)(memory s)live /\live_child live root.
Lemma handle_at_setter {F}(s:state 64 F) handle:has_word s(strlit "m")handle ->published_handle_at s handle ->setter_published_tree s.
Proof. intros H (hp & root & sec & live & out & Ptr & Hash & Rest);exists hp,handle,root,sec,live,out;auto. Qed.
End Qz951.

Module Qz952.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import Qz8e7.
Theorem mpt_initializer_index_scratch {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists dst last,FLOOKUP(globals t)(strlit "mpt_key_scratch")=Some(ValWord dst) /\heap_ptr_at t last /\
w2n hp<=w2n dst /\w2n dst+16<=w2n last<=w2n heap_limit.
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
exists after_hash,(heap_next after_hash(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|].
split;[unfold heap_ptr_at;rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qz952.

Module Qz953.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import Qz8e8 Qz952.
Example mpt_index_checks:
List.forallb(entry_ok(strlit "mpt_key_scratch")after_mpt_calls)(functions guestAst)=true /\
keeps_key(strlit "mpt_key_scratch")after_mpt_calls after_mpt_startup=true /\
List.forallb(excluded_entry calls_mem_init no_main_calls)(functions guestAst)=true /\
excludes_site calls_mem_init no_main_calls after_mpt_startup=true /\
check_marks [] after_mpt_startup=true /\writes_other_heap after_mpt_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem runtime_mpt_index {F}(s t:state 64 F) hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(mpt_start,s)=(None,t) ->
exists out,w2n hp<=w2n out /\forall observer,
List.forallb(excluded_entry observer writer_family)(functions guestAst)=true ->
forall p u,reached after_mpt_startup t p u ->observer p=true ->
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\allocated_through(w2n out+16)(globals u).
Proof.
intros C Ptr Hi Run;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) C) as Ct.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
destruct(mpt_initializer_index_scratch (set_locals ls(dec_clock s)) z hp val C Ptr Hi Eval) as(out & last & Out & Last & Lo & End).
exists out;split;[exact Lo|];intros observer Obs p u Site Mark.
destruct mpt_index_checks as(Closed & Safe & Ex & Pure & Marks & Writes).
split;[rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe Site));exact Out|].
refine(runtime_heap_floor after_mpt_startup _ (w2n out+16) Ct _ observer Obs Marks Writes _ p u Site Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ct Pure Visit) as No.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate No.
- exists last;split;[exact Last|exact End].
Qed.
End Qz953.

Module Qz954.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz924 Qz44f Qz41a.
Import Qz7c1 Qz935 Qz2f0 Qz31a.
Import Qz953.
Definition index_workspace_site(p:prog 64):=match p with DecCall k _ f _ _=>
((bool_decide(k=strlit "m") ||bool_decide(k=strlit "nd")) &&bool_decide(f=strlit "alloc")) ||(bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word"))|_=>false end.
Example index_workspace_checks:
List.forallb(excluded_entry index_workspace_site before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry index_workspace_site writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_index_workspace {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site index_workspace_site before_database_calls a=true ->
index_workspace_site p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 index_workspace_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem installed_index_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->index_workspace_site p=true ->reached Qz1e.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ allocated_through(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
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
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt) as(out & _ & Stable).
destruct(Stable index_workspace_site (proj2 index_workspace_checks) p u T5 Mark) as(Val & Span).
exists out;split;[|exact(conj Val Span)].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qz954.

Module Qz955.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz954 Qz951 Qz389 Qz388 Qz9d.
Definition empty_index_handle {F}(s:state 64 F)h:=exists hp out dst,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\holds(trie_handle h(n2w 0)(n2w 0))(memory s).


Theorem new_empty_index {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_mpt_new)s ->
has_word s(strlit "root_node")(n2w 0) ->has_word s(strlit "secured")(n2w 0) ->
evaluate(function_body guestFn_mpt_new,s)=(Some(panSem.Return ret),t) ->exists h,ret=ValWord h /\empty_index_handle t h.
Proof.
intros M B Site R S Run.
destruct(trie_allocation_workspace start s (function_body guestFn_mpt_new) M B eq_refl Site) as(out & _ & Hash & hp & Ptr & Low & Hi).
destruct(installed_index_workspace start s (function_body guestFn_mpt_new) M B eq_refl Site) as(dst & _ & Key & hp2 & Ptr2 & IndexLow & _).
rewrite Ptr in Ptr2;injection Ptr2 as <-.
destruct(mpt_new_publishes_root s t hp _ _ ret (path_code _ _ (proj1 M) _ _ Site) Ptr Hi R S Run) as((Ret & Room & _ & G & _) & Handle).
exists hp;split;[exact Ret|exists(heap_next hp(n2w 16)),out,dst;rewrite G,!FLOOKUP_UPDATE].
exact(conj eq_refl(conj Hash(conj Key(conj Room(conj Low(conj IndexLow Handle)))))).
Qed.
End Qz955.

Module Qz956.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Definition index_new_call:=match function_body guestFn_build_mpt_indexed with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition initialized_index:=match index_new_call with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition index_init_marker(p:prog 64):=match p with Dec i _ _ (Seq (While _ (DecCall k _ f _ _)) _)=>
bool_decide(i=strlit "i") &&bool_decide(k=strlit "klen") &&bool_decide(f=strlit "rlp_encode_word")|_=>false end.
Example installed_index_init:unique_route[binding_tail]index_init_marker index_new_call initialized_index.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz955.
Theorem reached_indexed_empty_layout {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start initialized_index st ->
exists handle,has_word st(strlit "m")handle /\empty_index_handle st handle.
Proof.
intros M B At;destruct(recover_route _ _ _ _ _ _ installed_index_init (proj1 M) At) as(s & Site & p & u & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ installed_index_init C Edge) as(pc & ls & rt & v & z & Enter & Run & ->).
destruct Enter as(vs & Args & Look & Pos);cbn [OPT_MMAP eval] in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One))) by(vm_compute;reflexivity).
assert(Look0:=Look);unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Entry:reached Qz1e.entry_call start(function_body guestFn_mpt_new)entry).
{ eapply reached_child;[exact Site|apply bound_run with(rt:=One);eexists;split;[reflexivity|exact(conj Look0 Pos)]]. }
assert(Root:has_word entry(strlit "root_node")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Sec:has_word entry(strlit "secured")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(new_empty_index start entry z _ M B Entry Root Sec Run) as(handle & -> & Owned).
exists handle;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Owned].
Qed.
End Qz956.

Module Qz957.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz44f Qz8f6.
Import Qz956 Qz8f Qz1c6 Qz1c4.
Definition header_trie_args: list(exp 64):=[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")].
Definition after_header_trie:=match indexed_transactions with Seq _ q=>q|_=>panLang.Skip end.
Example index_transactions_call:indexed_transactions=Seq(Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args)after_header_trie.
Proof. reflexivity. Qed.
End Qz957.

Module Qz958.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz5 Qz3 Qz1c Qz18 Qz38e Qz5c4 Qz9d Qz4a.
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
End Qz958.

Module Qz959.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import finite_map.
Import Qz42.
Import Ast.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz5c4 Qz958.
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
End Qz959.

Module Qz95a.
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
Import Qz5 Qz18 Qz67 Qz4f Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz40.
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
End Qz95a.

Module Qz95b.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import Qz5fd Qz7 Qz5d9 Qz16a Qz86 Qz8f Qze6 Qz2b6 Qz414.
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
rewrite <-Pos;apply(Qz414.copy_call_range s t (Op asm.Add[loc "blob";Const(n2w 1)]) (loc "p") request_bytes (blob+n2w 1)%w (w2n len) (proj1 M) A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31) with 33806089735 in Bound;change(dimword 64) with 18446744073709551616;lia.
Qed.
End Qz95b.

Module Qz95c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1 Qz40 Qz1c.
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
End Qz95c.

Module Qz95d.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz95c Qz5f3 Qz42.
Definition request_array_body:=match function_body guestFn_encode_execution_requests with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition request_array_loop:=match request_array_body with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>Skip end.
Definition request_array_row:=match request_array_loop with While _ p=>p|_=>Skip end.
Example request_counter_checks:counter_ceiling(strlit "n")request_array_row=Some 1 /\counter_effect(strlit "i")request_array_row=Some 1.
Proof. vm_compute;auto. Qed.
End Qz95d.

Module Qz95e.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz95d Qz95b Qz51 Qz50 Qz1c.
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
End Qz95e.

Module Qz95f.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz95a Qz95b Qz95e Qz4f Qz159 Qz40 Qz1c.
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
End Qz95f.

Module Qz960.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz95f Qz95d Qz95e Qz40 Qz1c Qz55 Qz56 Qz42 Qz959 Qz150.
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
End Qz960.

Module Qz961.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Definition selected_delete_edge {F}(ext:bool)(s:state 64 F)(node:word 64):Prop:=
let tag:=theWord(memory s node) in if ext then
(exists seg sl,has_word s(strlit "seg")seg /\has_word s(strlit "sl")sl) /\tag=n2w 2
else (exists idx,has_word s(strlit "idx")idx /\w2n idx<16) /\tag<>n2w 0 /\tag<>n2w 1 /\tag<>n2w 2.
Theorem push_supplies_next_row {F} ext(s t:state 64 F) live node key len floor parent:
code s=guest_table ->guest_arenas s ->has_word s top_key parent ->
has_word s(strlit "node")node ->live node ->delete_nodes_closed(memory s)live ->
has_word s(strlit "key")key ->has_word s(strlit "klen")len ->nibble_slice s key len floor ->
floor<=scratchStart ->selected_delete_edge ext s node ->evaluate(allocating_push ext,s)=(None,t) ->
delete_row_operands t.
Proof.
intros C (hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Order & _) Top Nd Member Closed K L Slice Cap Select Run.
assert(Fields:Qz35c.push_locals s ext).
{ split;[now exists node|destruct ext;cbn in Select|-*;[exact(proj1 Select)|destruct Select as((i & Ix & _) & _);now exists i]]. }
pose proof(delete_push_frames_key ext s t fp sp parent key len floor C Sp Fp Order Top Fields Run ltac:(lia) Slice) as KeyFrame.
assert(Post:delete_nodes_closed(memory t)live /\ exists child,has_word t(strlit "node")child /\live_child live child).
{ destruct ext.
- destruct Select as((seg & sl & Seg & Sl) & Tag).
exact(closed_ext_push s t live node seg sl parent sp fp C Sp Fp (conj Low Order) Top Nd Seg Sl Closed Member Tag Run).
- destruct Select as((idx & Ix & Strict) & N0 & N1 & N2).
exact(closed_branch_push s t live node idx parent sp fp C Sp Fp (conj Low Order) Top Nd Ix Strict Closed Member N0 N1 N2 Run). }
destruct Post as(Tree & child & Child & Valid);exists live,child,key,len,floor;repeat first [exact Child|exact Valid|exact Tree|exact KeyFrame|exact Cap|split].
- unfold has_word;rewrite(framed_sound (strlit "key")(allocating_push ext) ltac:(destruct ext;reflexivity) s t None Run I);exact K.
- unfold has_word;rewrite(framed_sound (strlit "klen")(allocating_push ext) ltac:(destruct ext;reflexivity) s t None Run I);exact L.
Qed.
End Qz961.

Module Qz962.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz3a0 Qz946.
Theorem reached_delete_top_shape {F}(start s:state 64 F):mapped start ->
reached Qz1e.entry_call start erase_loop s ->slot_shape s top_key=Some One.
Proof.
intros M Site;remember(clock start-clock s) as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH] using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct erase_loop_origins as((D & P) & Sites & Route).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start s erase_loop (proj1 M) eq_refl eq_refl Site eq_refl)
as(p & before & At & Edge & [Marked|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) At Marked) as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before) by(inversion Edge;subst;reflexivity);subst s.
destruct(recover_route _ _ _ _ _ _ Route (proj1 M) At) as(en & Entry & Path).
destruct Path as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & _ & <-).
inversion E1;subst;inversion E2;subst;inversion E3;subst.
unfold slot_shape;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some(shape_of val)=Some One);f_equal;symmetry;assumption.
- inversion Edge;subst.
assert(Run:evaluate(erase_step,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _ (no_continue_checked erase_step eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run) as Drop;change(clock s<=clock before-1) in Drop.
pose proof(path_clock_bound _ _ _ _ At) as Time.
rewrite(shape_checked_sound top_key erase_step eq_refl _ _ None Run I).
exact(IH (clock start-clock before) ltac:(lia) before At eq_refl).
Qed.
Theorem reached_row_top {F}(start s:state 64 F):mapped start ->
reached Qz1e.entry_call start erase_step s ->exists w,has_word s top_key w.
Proof.
intros M At;destruct(recover_sole_parent _ _ _ _ _ (proj1 reached_branch_path)(proj1 M) At eq_refl) as(head & Site & Edge).
pose proof(reached_delete_top_shape start head M Site) as S;inversion Edge;subst;unfold slot_shape in S.
destruct(FLOOKUP(locals head)top_key) as[v|] eqn:L;[|discriminate];injection S as Sh.
destruct(shaped_one v Sh) as[parent ->];exists parent;exact L.
Qed.
End Qz962.

Module Qz963.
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
Import Qz3b8 Qz42.
Import Qz4f9.
Fixpoint conditional_slot_route (key:mlstring) ds (p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed key a &&conditional_slot_route key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&conditional_slot_route key rest b
|conditional_yes::rest,If _ a _=>conditional_slot_route key rest a
|conditional_no::rest,If _ _ b=>conditional_slot_route key rest b
|_,_=>false end.
Theorem conditional_lexical_slot {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
conditional_slot_route key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;first [apply andb_true_iff in Frame as(Safe & Next)|rename Frame into Next];
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];eapply(framed_sound _ _ Safe);[eassumption|exact Logic.I].
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
End Qz963.

Module Qz964.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz3a0 Qz946.
Import Qz962 Qz963 Qz91d.
Definition push_route ext:=if ext:bool then dispatch_path++ext_dispatch_tail else branch_route++[declaration_tail].
Definition push_mark ext:=if ext:bool then extension_push_mark else
(fun p=>match p with DecCall k _ f _ _=>bool_decide(k=strlit "fr2") &&bool_decide(f=strlit "scratch_alloc")|_=>false end).
Lemma installed_push_route ext:unique_route(push_route ext)(push_mark ext)erase_step(allocating_push ext).
Proof. destruct ext;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_push_top {F}(start s:state 64 F) ext:mapped start ->
reached Qz1e.entry_call start(allocating_push ext)s ->exists parent,has_word s top_key parent.
Proof.
intros M At;destruct(recover_route _ _ _ _ _ _ (installed_push_route ext) (proj1 M) At) as(row & Seen & Path).
destruct(reached_row_top start row M Seen) as(parent & Word);exists parent;unfold has_word.
rewrite(conditional_lexical_slot _ _ _ _ top_key _ _ (installed_push_route ext) ltac:(destruct ext;reflexivity)
(path_code _ _ (proj1 M) _ _ Seen) Path);exact Word.
Qed.
End Qz964.

Module Qz965.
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
Import Qz3a4 ProtectedGlobal Qz3a5 Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz922 Qz6f8 Qz8ad.
Import Qz35c.
Definition delete_allocation_site(p:prog 64):=match p with DecCall k _ f _ _=>
(bool_decide(k=strlit "fr") ||bool_decide(k=strlit "fr2")) &&bool_decide(f=strlit "scratch_alloc")|_=>false end.
Example delete_push_excludes_writers:forallb(excluded_entry delete_allocation_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example delete_push_excludes_initializers:forallb(excluded_entry delete_allocation_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delete_push_arena_observer {F}(s u:state 64 F) p lower:
mapped s ->base_addr s=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call s lower ->
saved_pair_words Qz1e.entry_call s lower ->
delete_allocation_site p=true ->reached Qz1e.entry_call s p u ->lower<=clock u ->guest_arenas u.
Proof.
apply(paired_source_arena delete_allocation_site s u p lower delete_push_excludes_writers delete_push_excludes_initializers).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;destruct tail;reflexivity.
Qed.
Theorem reached_delete_push_arenas {F}(start s:state 64 F) ext:mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1e.entry_call start(allocating_push ext)s ->guest_arenas s.
Proof.
intros M B Sites At;destruct(checked_pair_order _ M B (live_saved_pairs_sound _ (proj1 M) Sites)) as(Standalone & Pairs).
apply(delete_push_arena_observer start s (allocating_push ext) 0 M B Standalone Pairs);[destruct ext;reflexivity|exact At|apply N.le_0_l].
Qed.
End Qz965.

Module Qz966.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz961 Qz964 Qz965.
Lemma lexical_reached {F} ds p(s:state 64 F)q t root start:
reached root start p s ->follows_route ds p s q t ->reached root start q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R Path;[destruct Path as[<- <-];exact R|].
destruct Path as(b & u & _ & Edge & Tail);eapply IH;[eapply reached_child;[exact R|exact Edge]|exact Tail].
Qed.
Theorem branch_push_transfer {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1e.entry_call start erase_step row ->delete_row_operands row ->
follows_route(push_route false)erase_step row(allocating_push false)st ->evaluate(allocating_push false,st)=(None,t) ->delete_row_operands t.
Proof.
intros M B Pairs Seen (live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling) Path Run.
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path) as At.
destruct(reached_push_top start st false M At) as(parent & Top).
pose proof(reached_delete_push_arenas start st false M B Pairs At) as Arenas.
destruct(cut_dispatch row st [conditional_no;conditional_no;conditional_no;declaration_tail] _ Path) as(d & Prefix & Tail).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ (proj1 M) _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & E3 & p4 & u4 & [= <-] & Decl & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(NotLeaf & ->).
destruct(checked_kind_else _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(NotExt & ->).
apply else_edge in E3 as Same;[|discriminate];destruct Same as(-> & _).
assert(Site:reached Qz1e.entry_call start delete_index_binding d).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply lexical_reached;[exact Seen|exact Prefix]|exact E1]|exact E2]|exact E3]. }
destruct(reached_delete_branch_cursor start d M B Site) as(k & n & lv & Ks & Ls & Level & Strict).
pose proof(Vars (strlit "key") key ltac:(discriminate) ltac:(discriminate) K) as Key;pose proof(Vars (strlit "klen") len ltac:(discriminate) ltac:(discriminate) L) as Len.
unfold has_word in Ks,Ls;rewrite Key in Ks;injection Ks as <-;rewrite Len in Ls;injection Ls as <-.
destruct(Tree node Member) as(_ & _ & Br);rewrite TagMem in Br;destruct(Br Nonzero NotLeaf NotExt) as(Room & _).
inversion Decl;subst.
match goal with H:eval _ _=Some ?v |- _=>destruct(branch_inputs_from_key _ key lv (w2n len) node scratchStart v Key Level Nd (proj2 KeySlice) Strict Room H) as(_ & _ & _ & idx & Ix & Small) end.
eapply(push_supplies_next_row false _ t live node key len floor parent);[exact(path_code _ _ (proj1 M) _ _ At)|exact Arenas|exact Top| |exact Member|exact Tree| | |exact KeySlice|exact Ceiling| |exact Run].
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd.
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key.
- unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- split;[exists idx;exact(conj Ix Small)|change(theWord(memory d node)<>n2w 0 /\theWord(memory d node)<>n2w 1 /\theWord(memory d node)<>n2w 2);rewrite TagMem;auto].
Qed.
End Qz966.

Module Qz967.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz2d8 Qz966.
Lemma caller_publishes_setter {F}(s:state 64 F) h k a b c d ls rt:
code s=guest_table ->has_word s k h ->published_handle_at s h ->
Qz81.entry_call s(strlit "mpt_set")[Var Local k;a;b;c;d] setter_body ls rt ->
setter_published_tree(set_locals ls(dec_clock s)).
Proof.
intros C H Own (vs & Args & Look & _);cbn [OPT_MMAP] in Args;change(eval s(Var Local k)) with (FLOOKUP(locals s)k) in Args.
rewrite H in Args;destruct(eval s a),(eval s b),(eval s c),(eval s d);try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,declmpt_set in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
apply(handle_at_setter _ h);[unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Own].
Qed.
End Qz967.

Module Qz968.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Definition indexed_set_call:=match trie_row with DecCall _ _ _ _ (Seq a _)=>a|_=>panLang.Skip end.
Definition indexed_set_mark(p:prog 64):=match p with panLang.Call _ f [Var Local k;Var Global g;_;_;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "m") &&bool_decide(g=strlit "mpt_key_scratch")|_=>false end.
Example index_encoder_path:unique_route[binding_tail;seq_first]indexed_set_mark trie_row indexed_set_call.
Proof. vm_compute;repeat split;reflexivity. Qed.


Definition index_loop:=match initialized_index with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.


Import Qz967 Qz966.
Definition indexed_args:=match indexed_set_call with panLang.Call _ _ args=>args|_=>[] end.
End Qz968.

Module Qz969.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz954 Qz951 Qz389 Qz388 Qz9d.
Import Qz955.
Definition indexed_forest {F}(s:state 64 F)h:=exists hp out dst root sec live,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\delete_nodes_below(w2n hp)(memory s)live /\live_child live root.


Lemma indexed_forest_published {F}(s:state 64 F) h:indexed_forest s h ->published_handle_at s h.
Proof.
intros(hp & out & dst & root & sec & live & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Tree & Valid).
exists hp,root,sec,live,out;split;[exact Ptr|split;[exact Hash|split;[exact Room|split;[exact Low|split;[intros n In;pose proof(NodeLow n In);lia|exact(conj Handle(conj Tree Valid))]]]]].
Qed.
Theorem index_encoder_preserves_forest {F}(s t:state 64 F) h dst w ret:
code s=guest_table ->indexed_forest s h ->allocated_through(w2n dst+16)(globals s) ->
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "w")w ->evaluate(word_encoder,s)=(Some(panSem.Return ret),t) ->indexed_forest t h.
Proof.
intros C (hp & out & d & root & sec & live & Ptr & Hash & Key & Room & Low & IndexLow & NodeLow & Handle & Tree & Valid)
(hp2 & P2 & _ & Hi) Dst D W E;rewrite Ptr in P2;injection P2 as <-;rewrite Dst in Key;injection Key as <-.
pose proof(w2n_lt hp) as Limit;destruct(rlp_word_output_range s t dst w ret C D W ltac:(lia) E) as(k & B & _ & G & Outside).
exists hp,out,dst,root,sec,live;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Dst|split;[exact Room|split;[exact Low|split;[exact IndexLow|split;[exact NodeLow|]]]]]]].
split;[eapply(holds_local(trie_handle h root sec));[|exact Handle];intros a [->| ->];apply Outside;right;[lia|rewrite frame_slot_offset by lia;lia]|split;[|exact Valid]].
eapply(holds_local(delete_tree_assertion hp live));[|exact Tree].
intros a (_ & n & In & [->|[->|(i & Idx & ->)]]);apply Outside;right;pose proof(NodeLow n In) as Above;
destruct(Tree n In) as(Header & _);assert(Cap:w2n heap_limit+176<dimword 64) by(vm_compute;reflexivity);
[lia|rewrite frame_slot_offset by lia;lia|unfold Qz425.slot_address;rewrite frame_slot_offset by lia;lia].
Qed.
End Qz969.

Module Qz96a.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz924 Qz44f Qz41a.
Import Qz7c1 Qz935 Qz2f0 Qz31a.
Import Qz953.
Import Qz8d4.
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
mapped start ->base_addr start=n2w sourceBase ->block_allocation_mark p=true ->reached Qz1e.entry_call start p u ->
exists out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ allocated_through(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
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
End Qz96a.

Module Qz96b.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.

Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.

Import Qz653 Qz652.

Import Qz654 Qz659.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz8c Qz6a6 Qz17c Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qze0 Qz41a Qz63 Qz76.

Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6 Qz3ab.
Import Qz8ec Qz96a Qz927.
Theorem state_init_after_index_workspace {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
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
End Qz96b.

Module Qz96c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz96b Qz927.
Theorem block_index_order_in_attempt input ctxt s0 k st p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->reached initialized_attempt_tail st p u ->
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
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
destruct(state_init_after_index_workspace start _ _ _ M (declaration_base _ _ _ D) E Run)as(key & bs & Key & Bs & Bound).
exists key,bs;split;[exact Key|split;[|exact Bound]].
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ (proj1(path_mapped _ _ _ _ M Site)) (proj2 block_pointer_after_init) To));exact Bs.
Qed.
End Qz96c.

Module Qz96d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz96b Qz927.
Import Qz96c Qz282 Qz954.
Definition index_key_writer_site(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "klen" /\ f=strlit "rlp_encode_word")|_=>false end.
Definition outside_header_index f:=safe_before_init f &&negb(bool_decide(f=strlit "build_mpt_indexed" \/ f=strlit "payload_header")).
Example index_row_after_init_checks:
forallb(cut_entry tail_marker index_key_writer_site outside_header_index)(functions guestAst)=true /\
before_cut tail_marker index_key_writer_site outside_header_index Qz1e.entry_call=true /\
before_cut tail_marker index_key_writer_site outside_header_index trie_row=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem indexed_row_key_below_block input ctxt s0 k row:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start trie_row row ->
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
End Qz96d.

Module Qz96e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz3 Qz5 Qz934 Qz4d Qz414 Qz389 Qz16a Qz1c6 Qz86.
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
pose proof(Qz414.copy_call_range entry u (Var Local(strlit "out")) (Var Global(strlit "empty_trie_root")) (panLang.Const(n2w 32)) dst 32 C D eq_refl eq_refl Fit Copy)as Same.
split;[|intros a Away;apply Same;exact Away].
exact(Qz86.globals_check_sound _ copy_globals_env empty_digest_copy eq_refl entry u None C Copy).
- rewrite(evaluate_eqn(Seq _ _))in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate in Done.
destruct(evaluate(empty_digest_copy,entry))as[[r|]mid];[discriminate|rewrite(evaluate_eqn(panLang.Return _))in Done;cbn[evaluate_body eval]in Done;discriminate].
Qed.
End Qz96e.

Module Qz96f.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1 Qz3 Qz5 Qz934 Qz4d Qz414 Qz389 Qz16a Qz1c6 Qz86.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.
Import Qz96e.
Definition empty_digest_copy:=Qz96e.empty_digest_copy.
Definition nonempty_root_hash:=Qz96e.nonempty_root_hash.
Theorem empty_index_root_around {F}(s t:state 64 F) handle dst ret:
code s=guest_table ->has_word s(strlit "m")handle ->memory s handle=Word(n2w 0) ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory t a=memory s a.
Proof. exact(Qz96e.empty_index_root_around s t handle dst ret). Qed.
Theorem empty_index_root_frame {F}(s t:state 64 F) handle dst ret:
code s=guest_table ->has_word s(strlit "m")handle ->memory s handle=Word(n2w 0) ->has_word s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros C H R O Fit Run;destruct(empty_index_root_around s t handle dst ret C H R O Fit Run)as(G & Frame).
split;[exact G|intros a Low;apply Frame;left;exact Low].
Qed.
End Qz96f.

Module Qz970.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz3a2 Qz1c6 Qz921.
Definition setter_update_tail:=match setter_root_site with Dec _ _ _ (Seq _ tail)=>tail|_=>Skip end.
Lemma setter_store_trace {F}(s t:state 64 F) handle newroot ret:
has_word s(strlit "m")handle ->has_word s(strlit "root")newroot ->
evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ret=ValWord(n2w 0) /\forall a,memory t a=if decide(a=handle) then Word newroot else memory s a.
Proof.
intros Hm Root E.
change(evaluate(Seq (panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root")))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence (panLang.Store(increment(strlit "m")(n2w 0))(Var Local(strlit "root"))) _ s t ret eq_refl E) as(mid & Write & End).
destruct(header_store s mid (strlit "m")handle 0 (Var Local(strlit "root"))newroot Hm Root Write) as(_ & Globals & Cells).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[exact Globals|split;[reflexivity|intro a;change(memory mid a=if decide(a=handle) then Word newroot else memory s a);rewrite Cells,(proj1 WORD_ADD_0);reflexivity]].
Qed.
End Qz970.

Module Qz971.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import Qz65 Qz4e Qz40 Qz87 Qz1 Qz35a Qz92b Qz92c Qz35c Qz35b Qz425 Qz440 Qz91f Qz8c Qz64 Qz51 Qz1c Qz4d Qz42.
Import Qz92d Qz92f Qz5ed Qz5ec Qz18.
Import Parameters.
Import Qz930 Qza1 Qz8e1 Qz92e.
Import Qz2ac Qz931 Qz67 Qz55.
Import Qz90b.
Lemma leaf_publishes_tag {F}(s t:state 64 F) hp nib nlen ptr len ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->memory t hp=panSem.Word(n2w 1).
Proof.
intros C Hp Nib Nlen Ptr Len Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Ni & Nl & P & L);destruct(leaf_tail_exact entry u hp nib nlen ptr len ret Nd Ni Nl P L Tail) as (Kind & Field & Length).
exact Kind.
Qed.
End Qz971.

Module Qz972.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz378 Qz913 Qz911 Qz535.
Import lemmas.
Import asm.
Import alignment.
Import Qz4a.
Import Qz65 Qz4e Qz40 Qz87 Qz1 Qz35a Qz92b Qz92c Qz35c Qz35b Qz425 Qz440 Qz91f Qz8c Qz64 Qz51 Qz1c Qz4d Qz42.
Import Qz92d Qz92f Qz5ed Qz5ec Qz18.
Import Parameters.
Import Qz930 Qza1 Qz8e1 Qz92e.
Import Qz2ac Qz931 Qz67 Qz55.
Lemma extension_publishes_child {F}(s t:state 64 F) hp nib nlen child ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
memory t hp=panSem.Word(n2w 2) /\memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros C Hp Nib Nlen Ch Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 56) _) in Alloc;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 56:word64)))(strlit "n")=Some(ValWord(n2w 56:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite Hp in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as (Nd & Ni & Nl & ChE);destruct(ext_tail_exact entry u hp nib nlen child ret Nd Ni Nl ChE Tail) as (Kind & Field).
exact(conj Kind Field).
Qed.
End Qz972.

Module Qz973.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Inductive trie_block_kind:=hashed_block|leaf_block|extension_block|branch_block.
Definition trie_block_bytes kind:N:=match kind with hashed_block=>32|leaf_block=>64|extension_block=>56|branch_block=>176 end.
Definition trie_block_tag kind:word 64:=n2w(match kind with hashed_block=>0|leaf_block=>1|extension_block=>2|branch_block=>3 end).
Definition trie_blocks (limit:N)(live:word 64->Prop)(kind:word 64->trie_block_kind):=
(forall n,live n ->w2n n+trie_block_bytes(kind n)<=limit) /\
(forall a b,live a ->live b ->a<>b ->w2n a+trie_block_bytes(kind a)<=w2n b \/w2n b+trie_block_bytes(kind b)<=w2n a).
Definition extended_kind (kinds:word 64->trie_block_kind) base newkind n:=if decide(n=base) then newkind else kinds n.
Lemma allocate_trie_block live kinds base hi k:trie_blocks(w2n base)live kinds ->w2n base+trie_block_bytes k<=hi ->
trie_blocks hi(fun x=>live x \/x=base)(extended_kind kinds base k).
Proof.
intros(Fit & Sep) Room;assert(Old:forall n,live n ->extended_kind kinds base k n=kinds n).
{ intros n In;unfold extended_kind;destruct(decide _) as[->|];[|reflexivity].
specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia. }
assert(New:extended_kind kinds base k base=k) by(unfold extended_kind;destruct(decide _);congruence).
split.
- intros n [In| ->];[rewrite Old by exact In;specialize(Fit _ In);lia|now rewrite New].
- intros a b [A| ->] [B| ->] Ne;[rewrite !Old by assumption;exact(Sep a b A B Ne)|rewrite Old,New by assumption;left;exact(Fit a A)|rewrite New,Old by assumption;right;exact(Fit b B)|contradiction].
Qed.
Definition structural_cell kinds live a:=exists n:word 64,live n /\(a=n \/match kinds n with
|extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16 /\a=Qz425.slot_address n i|_=>False end).
Definition stored_edges (live:word 64->Prop) (kind:trie_block_kind) (m:word_heap) n:=match kind with
|extension_block=>live_child live(theWord(m(n+n2w 48)%w))
|branch_block=>forall i,i<16 ->live_child live(slot_at m n i)|_=>True end.
Definition trie_graph_assertion (kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=structural_cell kinds live;holds:=fun m=>forall n,live n ->theWord(m n)=trie_block_tag(kinds n) /\stored_edges live(kinds n)m n|}.
intros m m' Same Graph n In;destruct(Graph n In) as(Tag & Edges);split;[rewrite Same;[exact Tag|exists n;tauto]|].
destruct(kinds n) eqn:Kind;cbn [stored_edges] in *;try exact I.
- rewrite Same;[exact Edges|exists n;split;[exact In|right;rewrite Kind;reflexivity]].
- intros i Lt;unfold slot_at;rewrite Same;[exact(Edges i Lt)|exists n;split;[exact In|right;rewrite Kind;exists i;auto]].
Defined.
Lemma separated_graph_closed limit kinds live m:trie_blocks limit live kinds ->holds(trie_graph_assertion kinds live)m ->delete_nodes_below limit m live.
Proof.
intros(Fit & _) Graph n In;destruct(Graph n In) as(Tag & Edges);specialize(Fit n In);rewrite Tag.
destruct(kinds n);cbn [trie_block_bytes stored_edges] in *;split;[lia| |lia| |lia| |lia|];split;
first[discriminate|intros;split;assumption|intros _ Bad;exfalso;apply Bad;reflexivity|intros Bad;exfalso;apply Bad;reflexivity|intros _ _ Bad;exfalso;apply Bad;reflexivity].
Qed.
End Qz973.

Module Qz974.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Lemma structural_word_in_block k n (a:word 64):w2n n+trie_block_bytes k<=dimword 64 ->
(a=n \/match k with extension_block=>a=(n+n2w 48)%w|branch_block=>exists i,i<16 /\a=Qz425.slot_address n i|_=>False end) ->
w2n n<=w2n a /\w2n a+8<=w2n n+trie_block_bytes k.
Proof.
intros Fit [->|Edge];[destruct k;cbn;lia|];destruct k;cbn [trie_block_bytes] in *;try contradiction.
- subst a;rewrite frame_slot_offset by lia;lia.
- destruct Edge as(i & Lt & ->);unfold Qz425.slot_address;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma leaf_payload_separates limit kinds live n:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=leaf_block ->
disjoint_cells(cells(trie_graph_assertion kinds live))(fun a=>a=(n+n2w 48)%w \/a=(n+n2w 56)%w).
Proof.
intros Lim(Fit & Sep) In K a (b & Is & Edge) W.
pose proof(Fit n In) as Ncap;rewrite K in Ncap;cbn [trie_block_bytes] in Ncap.
destruct(decide(b=n)) as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|[]];destruct W as[Eq|Eq];apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- pose proof(structural_word_in_block (kinds b)b a ltac:(specialize(Fit b Is);lia) Edge) as Range.
destruct(Sep b n Is In Ne) as[Before|After];try rewrite K in After;cbn [trie_block_bytes] in *;
destruct W as[->| ->];rewrite frame_slot_offset in Range by lia;lia.
Qed.
Definition replace_leaf_payload:=Seq(panLang.Store(increment(strlit "node")(n2w 48))(Var Local(strlit "vptr")))
(Seq(panLang.Store(increment(strlit "node")(n2w 56))(Var Local(strlit "vlen")))(panLang.Return(Var Local(strlit "node")))).




Theorem matched_leaf_preserves_graph {F}(s t:state 64 F) limit kinds live n ptr len ret:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=leaf_block ->
holds(trie_graph_assertion kinds live)(memory s) ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(replace_leaf_payload,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros Lim Blocks In K Own N P L E;unfold replace_leaf_payload in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q s t ret eq_refl E) as(u & W1 & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q u t ret eq_refl Rest) as(v & W2 & End) end.
destruct(header_store s u (strlit "node") n 48 (Var Local(strlit "vptr")) ptr N P W1) as(Loc1 & G1 & S1).
assert(Nu:has_word u(strlit "node")n) by(unfold has_word;rewrite Loc1;exact N).
assert(Lu:has_word u(strlit "vlen")len) by(unfold has_word;rewrite Loc1;exact L).
destruct(header_store u v (strlit "node") n 56 (Var Local(strlit "vlen")) len Nu Lu W2) as(Loc2 & G2 & S2).
assert(Nv:has_word v(strlit "node")n) by(unfold has_word;rewrite Loc2;exact Nu).
destruct(encoding_return v _ (Var Local(strlit "node"))n ret Nv End) as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
eapply(heap_frame (trie_graph_assertion kinds live) _ (memory s)(memory v));[|exact(leaf_payload_separates limit kinds live n Lim Blocks In K)|exact Own].
intros a No;rewrite S2,S1;repeat destruct(decide _);intuition congruence.
Qed.
End Qz974.

Module Qz975.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.

Import Qz973 Qz974 Qz971 Qz92f Qz440.
Lemma inherited_edges live more k m n:(forall x,live x ->more x) ->stored_edges live k m n ->stored_edges more k m n.
Proof.
intros Grow Edges;destruct k;cbn [stored_edges] in *;try exact I.
- destruct Edges as[Zero|In];[left;exact Zero|right;now apply Grow].
- intros i Lt;destruct(Edges i Lt) as[Zero|In];[left;exact Zero|right;now apply Grow].
Qed.
Lemma publish_fresh_graph {F}(s t:state 64 F) base kinds live k ret:
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
fresh_node s t base(trie_block_bytes k)ret ->theWord(memory t base)=trie_block_tag k ->
stored_edges (fun x=>live x \/x=base)k(memory t)base ->
let next:=heap_next base(n2w(trie_block_bytes k)) in let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base k in
trie_blocks(w2n next)more ks /\holds(trie_graph_assertion ks more)(memory t).
Proof.
intros Bounds Old (_ & Room & Limit & G & Outside) Tag Edges next more ks.
pose proof(allocate_trie_block live kinds base (w2n next) k Bounds Room) as B;split;[exact B|].
assert(Kept:holds(trie_graph_assertion kinds live)(memory t)).
{ apply(holds_local _ (memory s)(memory t));[|exact Old].
intros a(n & In & Edge);destruct Bounds as(Fit & _);specialize(Fit n In).
pose proof(structural_word_in_block (kinds n)n a ltac:(pose proof(w2n_lt base);lia) Edge) as Range;apply Outside;left;lia. }
intros n [In| ->].
- assert(Ne:n<>base) by(intro Eq;subst;destruct Bounds as(Fit & _);specialize(Fit _ In);destruct(kinds base);cbn in Fit;lia).
unfold ks,extended_kind;destruct(decide _) as[Bad|_];[contradiction|].
destruct(Kept n In) as(T & E);split;[exact T|eapply inherited_edges;[intros;left;eassumption|exact E]].
- unfold ks,extended_kind;destruct(decide _) as[_|Bad];[exact(conj Tag Edges)|contradiction].
Qed.
Theorem fresh_leaf_graph {F}(start s t:state 64 F) base kinds live nib nlen ptr len ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_leaf)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base leaf_block in
trie_blocks(w2n(heap_next base(n2w 64)))more ks /\holds(trie_graph_assertion ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Ni Nl V L E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp & Hp & _ & Lim & _).
rewrite Ptr in Hp;injection Hp as <-;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
apply(publish_fresh_graph s t base kinds live leaf_block ret Blocks Graph (leaf_fresh s t base ret C Ptr Lim Sc E));[rewrite(leaf_publishes_tag s t base nib nlen ptr len ret C Ptr Ni Nl V L E);reflexivity|exact I].
Qed.
End Qz975.

Module Qz976.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz954 Qz951 Qz389 Qz388 Qz9d.
Import Qz955.
Import Qz969 Qz973 Qz974.
Definition indexed_graph {F}(s:state 64 F)h:=exists hp out dst root sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root.


Lemma indexed_graph_owns_forest {F}(s:state 64 F) h:indexed_graph s h ->indexed_forest s h.
Proof.
intros(hp & out & dst & root & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Handle & Blocks & Graph & Child).
exists hp,out,dst,root,sec,live;exact(conj Ptr(conj Hash(conj Key(conj Room(conj Low(conj Idx(conj Above(conj Handle(conj(separated_graph_closed _ _ _ _ Blocks Graph)Child))))))))).
Qed.
End Qz976.

Module Qz977.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Lemma forest_at_set_call {F}(start row st:state 64 F) h i:mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start trie_row row ->
has_word row(strlit "m")h ->has_word row(strlit "i")i ->indexed_forest row h ->
follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->
has_word st(strlit "m")h /\indexed_forest st h.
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
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|exact(index_encoder_preserves_forest entry z h dst i val C Own Floor Key D W Run)].
Qed.
Theorem indexed_iteration_setter {F}(start head row st:state 64 F) h ls rt:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start index_loop head ->
has_word head(strlit "m")h ->indexed_forest head h ->
child_run index_loop head trie_row row ->follows_route[binding_tail;seq_first]trie_row row indexed_set_call st ->
Qz81.entry_call st(strlit "mpt_set")indexed_args setter_body ls rt ->
setter_published_tree(set_locals ls(dec_clock st)).
Proof.
intros M B Seen H Forest Edge Path Enter.
pose proof(reached_child _ _ _ _ _ _ Seen Edge) as Row;pose proof(lexical_reached _ _ _ _ _ _ _ Row Path) as Site.
assert(W:exists i,has_word row(strlit "i")i).
{ inversion Edge;subst.
match goal with G:eval head _=Some(ValWord _) |- _=>
cbn [eval] in G;destruct(FLOOKUP(locals head)(strlit "i")) as[[[i]| |]|] eqn:Ix;try discriminate G;exists i;exact Ix end. }
assert(L:locals row=locals head) by(inversion Edge;subst;reflexivity).
assert(Fo:indexed_forest row h) by(inversion Edge;subst;exact Forest).
destruct W as(i & Ix);destruct(forest_at_set_call start row st h i M B Row ltac:(unfold has_word;rewrite L;exact H) Ix Fo Path) as(Hm & Ready).
eapply(caller_publishes_setter st h (strlit "m"));[exact(path_code _ _ (proj1 M) _ _ Site)|exact Hm|exact(indexed_forest_published _ _ Ready)|exact Enter].
Qed.
End Qz977.

Module Qz978.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz969 Qz954 Qz967 Qz966.
Import Qz977 Qz64.


Lemma normal_binding_route {F} k sh f args q (s t:state 64 F):
evaluate(DecCall k sh f args q,s)=(None,t) ->
exists en last,child_run(DecCall k sh f args q)s q en /\evaluate(q,en)=(None,last) /\t=leave_local s last k.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_)) as[[r|] z] eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End Qz978.

Module Qz979.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Example key_preserves_workspaces:call_global_check(strlit "mpt_key_scratch")(preserves_key(strlit "mpt_key_scratch")16)(function_body guestFn_mpt_nibble_key)=true /\
call_global_check(strlit "mpt_hash_scratch")(preserves_key(strlit "mpt_hash_scratch")16)(function_body guestFn_mpt_nibble_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz979.

Module Qz97a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz971 Qz972 Qz931 Qz92f Qz92e Qz67.
Import Qz2b5 Qz937.
Import Qz976 Qz979 Qz973 Qz974.
Lemma indexed_graph_key_footprint hp kinds live out:trie_blocks(w2n hp)live kinds ->
(forall n,live n ->key_workspace_end out<=w2n n) ->
owned_below(trie_graph_assertion kinds live)hp /\hash_permissions(trie_graph_assertion kinds live)sponge_state_address sponge_pad_address out.
Proof.
intros(Fit & _) Above.
assert(Range:forall a,cells(trie_graph_assertion kinds live)a ->key_workspace_end out<=w2n a /\w2n a+8<=w2n hp).
{ intros a(n & In & Edge);specialize(Fit n In);specialize(Above n In).
destruct(structural_word_in_block (kinds n)n a ltac:(pose proof(w2n_lt hp);lia) Edge);lia. }
split;[intros a R;exact(proj2(Range a R))|apply above_key_workspace;intros a R;exact(proj1(Range a R))].
Qed.
End Qz97a.

Module Qz97b.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz956 Qz955 Qz282 Qz388.
Import Qz968 Qz954 Qz967 Qz966.
Import Qz977.

Import Qz969.
Import Qz978 Qz5f8 Qz4d Qz1c6 Qze0 Qz970 Qz2d8 Qz8f Qz173.
Import Qz979.
Definition setter_update_arm:=match setter_root_site with Dec _ _ _ (Seq arm _)=>arm|_=>panLang.Skip end.


Lemma returning_binding_route {F} k sh f args q (s t:state 64 F) ret:
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists en last,child_run(DecCall k sh f args q)s q en /\evaluate(q,en)=(Some(panSem.Return ret),last) /\t=leave_local s last k.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_)) as[[r|] z] eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|exact(conj Body eq_refl)].
Qed.
End Qz97b.

Module Qz97c.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974.
Theorem matched_leaf_frames {F}(s t:state 64 F) n ptr len ret:
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(replace_leaf_payload,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\forall a,a<>(n+n2w 48)%w ->a<>(n+n2w 56)%w ->memory t a=memory s a.
Proof.
intros N P L E;unfold replace_leaf_payload in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q s t ret eq_refl E) as(u & W1 & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q u t ret eq_refl Rest) as(v & W2 & End) end.
destruct(header_store s u (strlit "node") n 48 (Var Local(strlit "vptr")) ptr N P W1) as(Loc1 & G1 & S1).
assert(Nu:has_word u(strlit "node")n) by(unfold has_word;rewrite Loc1;exact N).
assert(Lu:has_word u(strlit "vlen")len) by(unfold has_word;rewrite Loc1;exact L).
destruct(header_store u v (strlit "node") n 56 (Var Local(strlit "vlen")) len Nu Lu W2) as(Loc2 & G2 & S2).
assert(Nv:has_word v(strlit "node")n) by(unfold has_word;rewrite Loc2;exact Nu).
destruct(encoding_return v _ (Var Local(strlit "node"))n ret Nv End) as(-> & ->).
split;[reflexivity|split;[exact(eq_trans G2 G1)|]].
intros a A B;change(memory v a=memory s a);rewrite S2,S1;repeat destruct(decide _);congruence.
Qed.
End Qz97c.

Module Qz97d.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Definition leaf_probe:=match function_body guestFn__insert_into_leaf with Dec _ _ _ (Dec _ _ _ (Seq p _))=>p|_=>panLang.Skip end.
Lemma returned_if_yes {F} g p(s t:state 64 F) ret:
evaluate(If g p panLang.Skip,s)=(Some(panSem.Return ret),t) ->evaluate(p,s)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g) as[[[w]| |]|];try discriminate;destruct(negb _);[auto|rewrite(evaluate_eqn panLang.Skip);discriminate].
Qed.
Theorem returning_leaf_probe {F}(s t:state 64 F) limit kinds live n ptr len ret:
code s=guest_table ->limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=leaf_block ->
holds(trie_graph_assertion kinds live)(memory s) ->has_word s(strlit "node")n ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros C Lim Blocks In K Graph Nd P L Run;apply returned_if_yes in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Tail & ->).
apply returned_if_yes in Tail;rewrite C in Look.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Compare) as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Gz:memory entry=memory s) by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(matched_leaf_preserves_graph entry u limit kinds live n ptr len ret Lim Blocks In K ltac:(rewrite Gz;exact Graph)
(V (strlit "node") n ltac:(discriminate) Nd)(V (strlit "vptr") ptr ltac:(discriminate) P)(V (strlit "vlen") len ltac:(discriminate) L) Tail) as(R & G & Post).
split;[exact R|split;[exact(eq_trans G(f_equal snd Obs))|exact Post]].
Qed.
End Qz97d.

Module Qz97e.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.
Import Qz440.
Import Qz973 Qz3a2 Qz4d Qz389 Qz1c6.
Import Qz974 Qz89 Qz67 Qz40.
Import Qz97c Qz97d.
Theorem returning_leaf_frame {F}(s t:state 64 F) n ptr len ret:
code s=guest_table ->has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\globals t=globals s /\forall a,a<>(n+n2w 48)%w ->a<>(n+n2w 56)%w ->memory t a=memory s a.
Proof.
intros C Nd P L Run;apply returned_if_yes in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Tail & ->).
apply returned_if_yes in Tail;rewrite C in Look.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Compare) as Obs.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Gz:memory entry=memory s) by(exact(f_equal fst Obs)).
assert(V:forall k w,k<>strlit "eq" ->has_word s k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(matched_leaf_frames entry u n ptr len ret
(V (strlit "node") n ltac:(discriminate) Nd)(V (strlit "vptr") ptr ltac:(discriminate) P)(V (strlit "vlen") len ltac:(discriminate) L) Tail) as(R & G & Post).
split;[exact R|split;[exact(eq_trans G(f_equal snd Obs))|]].
intros a A B;change(memory u a=memory s a);rewrite(Post a A B),Gz;reflexivity.
Qed.
End Qz97e.

Module Qz97f.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz950 Qz933 Qz67 Qz932 Qz935 Qz3ab Qz927.
Import Qz951.
Import Qz969 Qz970.

Import Qz973 Qz974 Qz971 Qz92f Qz440.
Import Qz975 Qz931 Qz972 Qz8e1 Qza1 Qz92e.
Theorem branch_constructor_graph {F}(start s t:state 64 F) base kinds live ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_branch)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base branch_block in
trie_blocks(w2n(heap_next base(n2w(trie_block_bytes branch_block))))more ks /\holds(trie_graph_assertion ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Run;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl At) as(hp & Hp & _ & Lim & Al).
rewrite Ptr in Hp;injection Hp as <-;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
destruct(new_branch_fields s t base ret C Ptr Lim Al Run) as(Tag & Kids).
apply(publish_fresh_graph s t base kinds live branch_block ret Blocks Graph (branch_fresh s t base ret C Ptr Lim Al Run));[rewrite Tag;reflexivity|].
intros i Lt;left;unfold slot_at,Qz425.slot_address;replace(32+i*8) with(8*(4+i)) by lia;rewrite Kids by lia;reflexivity.
Qed.
Theorem extension_constructor_graph {F}(start s t:state 64 F) base kinds live nib nlen child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_node_new_ext)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "child")child ->live_child live child ->evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base extension_block in
trie_blocks(w2n(heap_next base(n2w(trie_block_bytes extension_block))))more ks /\holds(trie_graph_assertion ks more)(memory t).
Proof.
intros M B At Ptr Blocks Graph Ni Nl Ch Valid Run;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl At) as(hp & Hp & _ & Lim & Al).
rewrite Ptr in Hp;injection Hp as <-;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
destruct(extension_publishes_child s t base nib nlen child ret C Ptr Ni Nl Ch Run) as(Tag & Link).
apply(publish_fresh_graph s t base kinds live extension_block ret Blocks Graph (extension_fresh s t base ret C Ptr Lim Sc Run));[rewrite Tag;reflexivity|].
cbn [stored_edges];rewrite Link;exact(old_child_published live base child Valid).
Qed.
End Qz97f.
