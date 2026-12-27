From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0015 ProofBatch0022 ProofBatch0030 ProofBatch0031 ProofBatch0047 ProofBatch0005 ProofBatch0004 ProofBatch0014 ProofBatch0049 ProofBatch0035 ProofBatch0009 ProofBatch0001 ProofBatch0040 ProofBatch0038 ProofBatch0050 ProofBatch0039 ProofBatch0034 ProofBatch0013 ProofBatch0045 ProofBatch0042 ProofBatch0029 ProofBatch0016 ProofBatch0011 ProofBatch0021 ProofBatch0012 ProofBatch0032 ProofBatch0007 ProofBatch0023 ProofBatch0043 ProofBatch0044 ProofBatch0018 ProofBatch0019 ProofBatch0024 ProofBatch0008 ProofBatch0026 ProofBatch0003 ProofBatch0037 ProofBatch0028 ProofBatch0033 ProofBatch0036 ProofBatch0025 ProofBatch0046 ProofBatch0010 ProofBatch0017.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qcuo.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafE QaeT QagX Qs9 Qtq Qap QY Qci Qgu Qa1 Qa0 Qae.
Import QaiJ Q5J QcR QaM.
Import Qd5 QeV QblJ Qa3Y QaYX QaC QaI.
Lemma indexed_descriptor_frame {F}(s t:state 64 F)arr h n:w2n arr+16*n<=dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*n ->memory t a=memory s a) ->
raw_descriptor_values s arr h n ->raw_descriptor_values t arr h n.
Proof.
intros Fit Keep Values j J;destruct(Values j J)as(p & l & A & B & V).
assert(X:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply frame_slot_offset;lia).
assert(Y:w2n(tx_length_cell arr j)=w2n arr+(16*j+8))by(unfold tx_length_cell;apply frame_slot_offset;lia).
exists p,l;split;[rewrite Keep;[exact A|lia|lia]|split;[rewrite Keep;[exact B|lia|lia]|exact V]].
Qed.
Theorem payload_transaction_values {F}(s t:state 64 F) pl arr h n out:has_word s(strlit "pl")pl ->
FLOOKUP(locals s)(strlit "txs")=Some(split_answer arr n) ->w2n pl+136<dimword 64 ->
(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->raw_descriptor_values s arr h n ->
evaluate(payload_split_tail,s)=(Some(panSem.Return out),t) ->
exists u,memory u(pl+n2w 32)%w=panSem.Word arr /\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\raw_descriptor_values u arr h n /\
(forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s /\globals u=globals s /\
evaluate(payload_nwd_call,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(return_after_store _ _ _ _ _ _ E) as(b & Put & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(u & Save & End).
destruct(store_keeps_bindings _ _ _ _ Put) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Save) as(Lu & Gu).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr)) by(cbn [eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n))) by(cbn [eval loc];rewrite Lb,Tx;reflexivity).
destruct(stored_word s b _ _ _ _ (increment_eval s (strlit "pl") pl (n2w 32) P) F0 Put) as(_ & W0 & R0).
destruct(stored_word b u _ _ _ _ (increment_eval b (strlit "pl") pl (n2w 40) Pb) F1 Save) as(_ & W1 & R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
destruct(N.eq_dec n 0)as[->|Nonzero];[intros j J;lia|].
apply(indexed_descriptor_frame s u arr h n Span);[|exact Sizes].
intros a Low High;apply Frame;intro Eq;subst a;rewrite frame_slot_offset in Low by lia;specialize(Apart ltac:(lia));lia.
Qed.
End Qcuo.

Module Qcup.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafE QaeT QagX Qs9 Qtq Qap QY Qci Qgu Qa1 Qa0 Qae.
Import QaiJ Q5J QcR QaM.
Import QaXA QRb QaYX Qd5 Qcue QbOy QSo Q9q QaN QJ Qad QblJ.
Theorem payload_split_indexed_values {F}(s t:state 64 F) hp p lo hi out:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->w2n sponge_frontier<=w2n p ->w2n p+w2n hi+8<=w2n hp ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists arr n (b last:state 64 F),n<1073741824 /\raw_descriptor_values b arr hp n /\(0<n ->arr=hp) /\
allocated_through(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(split_answer arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached QG.entry_call start payload_split_binding s ->8<=w2n hp ->
below_split_array s b hp) /\
evaluate(payload_split_tail,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap LowRaw UpperRaw E;rewrite payload_split_instruction in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s (strlit "ssz_split_var_list") [payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)] pc ls rt) by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Zero in E;discriminate E).
cbn [extra.OPT_MMAP payload_tx_start payload_tx_bytes loc eval] in Args;rewrite P,L,U in Args;injection Args as <-.
rewrite(proj1 M) in Look;destruct(payload_split_lookup _ _ _ _ _ _ Look) as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32) by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
assert(Addr:w2n(p+(lo+n2w 0))%w=w2n p+w2n lo)by(rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n lo)at 1;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Size:w2n(hi-lo)%w=w2n hi-w2n lo)by(apply word_sub_w2n,WORD_LS;exact Ord).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(installed_split_indexed_values en z hp (p+(lo+n2w 0))%w (hi-lo)%w val M H Fit ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) B ltac:(lia) ltac:(lia) Call) as(arr & n & -> & Small & Sizes & Where & Heap) end.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(mapped_preserved _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start split_ssz_body st) by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(installed_split_prefix start st z _ hp Ms M R H ltac:(lia) Call) end.
Qed.
End Qcup.

Module QcLB.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafE QaeT QagX Qs9 Qtq Qap QY Qci Qgu Qa1 Qa0 Qae.
Import QaiJ Q5J QcR QaM.
Import Qcuo Qd5 Qcup QaYX QaXA Qa3Y QbUu QeV Qad QaN QblJ.
Theorem returned_split_indexed_values {F}(s t:state 64 F) pl hp base lo wd bal len out:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n pl+136<=w2n hp ->w2n sponge_frontier<=w2n base ->w2n base+w2n wd+8<=w2n hp ->
has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=2^32 ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\exists arr n top,memory t(pl+n2w 32)%w=Word arr /\memory t(pl+n2w 40)%w=Word(n2w n) /\
n<1073741824 /\(0<n ->arr=hp) /\heap_ptr_at t top /\w2n arr+16*n<=w2n top<=w2n heap_limit /\raw_descriptor_values t arr hp n.
Proof.
intros M H Fit Room Low Top P Base Lo W B L O Cap Run.
destruct(payload_split_indexed_values s t hp base lo wd out M H Fit Base Lo W O Cap Low Top Run)
as(arr & n & b & last & Small & Values & Where & (top & Htop & Span) & Tx & Local & Mb & _ & Body & Mem & Gl).
assert(Dim:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
assert(Pb:has_word b(strlit "pl")pl)by(unfold has_word;rewrite Local by discriminate;exact P).
destruct(payload_transaction_values b last pl arr hp n out Pb Tx Dim Sep ltac:(pose proof(w2n_lt top);lia) Values Body)
as(u & Ptr & Cnt & V & _ & Lu & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->has_word s k w ->has_word u k w)by(intros k w Ne;unfold has_word;rewrite Lu,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Body)as C2.
assert(C:code u=guest_table)by(rewrite <-C1,C2;exact(proj1 Mb)).
destruct(payload_withdrawal_result u last pl len bal wd out C (Inherit (strlit "pl") pl ltac:(discriminate) P)(Inherit (strlit "len") len ltac:(discriminate) L)
(Inherit (strlit "o_bal") bal ltac:(discriminate) B)(Inherit (strlit "o_wd") wd ltac:(discriminate) W) Dim End)as(Out & G & _ & _ & Keep).
split;[exact Out|exists arr,n,top;rewrite <-Mem].
split;[rewrite Keep;[exact Ptr|left;rewrite frame_slot_offset by lia;lia]|split;[rewrite Keep;[exact Cnt|left;rewrite frame_slot_offset by lia;lia]|]].
split;[exact Small|split;[exact Where|split;[unfold heap_ptr_at;rewrite <-Gl,G,Gu;exact Htop|split;[exact Span|]]]].
destruct(N.eq_dec n 0)as[->|Pos];[intros j J;lia|].
apply(indexed_descriptor_frame u t arr hp n ltac:(pose proof(w2n_lt top);lia));[|exact V].
intros a A Z;rewrite <-Mem,Keep;[reflexivity|right;specialize(Sep ltac:(lia));lia].
Qed.
End QcLB.

Module QcLC.
Import Qb7U.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe5 QblV Qbe1 Qkm QVS QJ Qbs Qa5 QZ Qcs Qa0.
Import QblW QbgW Qbor Qae QaM.
Import Qbrd QarY Qbdb Qa9P QaB QbQ QgB QbiS Qat.
Import Qbux.
Import QbxO Qj6 QacK QgZ Qau QaT Q2E QaA QlC Qng Qag.
Import Qc9 QbBw QUd QGn Qci.
Import QaM8 QjD.
Lemma from_bounded_fields {F} cmd lo hi a:@bounded_fields F cmd lo hi ->a+hi+56<dimword 64 ->
@anchored_cursor F cmd a (a+hi).
Proof.
intros H Room s t base top p M P Pos Hp Range E;set(off:=w2n p-w2n base).
assert(Sum:w2n base+off=w2n p) by (unfold off;lia).
assert(Ptr:(base+n2w off)%w=p) by (rewrite <-(n2w_w2n base) at 1;rewrite word_add_n2w,Sum,n2w_w2n;reflexivity).
assert(Inputs:field_inputs s base top off) by (split;[apply M|split;[rewrite Ptr;exact P|auto]]).
destruct(H s t base top off Inputs ltac:(lia) E) as (j & Bound & Q & G & Mem).
exists(base+n2w j)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|auto]].
Qed.
Lemma anchored_recipient {F} a:a+21+56<dimword 64 ->@anchored_cursor F (Seq put_recipient cursor_advance) a (a+21).
Proof.
intro Room;apply(from_bounded_fields _ 1);[|exact Room].
intros s t base top offset I Fit E;destruct(seq_done _ _ _ _ E) as (u & C & A);exact(recipient_frame_pair _ _ _ _ _ _ I Fit C A).
Qed.
Lemma anchored_calldata {F}:@anchored_cursor F (Seq put_calldata cursor_advance)(w2n heap_limit+181)(heapEnd+31).
Proof.
apply anchor_field_cursor;intros s t p M P Fit E;destruct(seq_done _ _ _ _ E) as (u & Call & Advance).
destruct(width_call_result _ _ _ _ Call) as (vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(tx_field 192)) as [src|] in Args;[|discriminate Args];destruct(eval s(tx_field 200)) as [num|] eqn:Nn in Args;[injection Args as <-|discriminate Args].
destruct(scalar_load_word _ _ _ Nn) as (len & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn':has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room:w2n heap_limit+512<heapEnd /\heapEnd+512<dimword 64) by (split;vm_compute;reflexivity).
destruct(completed_bytes_output entry z p len val M D Nn' ltac:(lia) Run) as (k & Bound & End & -> & G & Mem).
destruct(advance_by_width _ _ _ _ k P Advance) as (Q & G' & Mc).
unfold string_frontier in End;exists(p+n2w k)%w;split;[exact Q|rewrite frame_slot_offset by lia;split;[lia|split;[exact(eq_trans G' G)|intros addr H;rewrite Mc;apply Mem;left;exact H]]].
Qed.
Definition all_encoder_fields:=match encoding_writes with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ q)))=>q|_=>Skip end.
Theorem encoder_fields_frame {F}:@encoder_tail F all_encoder_fields (w2n heap_limit+10).
Proof.
apply(prepend_ordinary chain_word _ _ (w2n heap_limit+19));[reflexivity|reflexivity|apply anchored_optional;[lia|apply anchored_word;vm_compute;reflexivity]|].
apply(prepend_pair (put_scalar _) _ _ (w2n heap_limit+52));[reflexivity|reflexivity|apply anchored_scalar;vm_compute;reflexivity|].
apply(prepend_ordinary fee_fields _ _ (w2n heap_limit+118));[reflexivity|reflexivity|apply(from_bounded_fields _ 1 66 (w2n heap_limit+52) fee_field_bounds);vm_compute;reflexivity|].
apply(prepend_pair gas_limit_field _ _ (w2n heap_limit+127));[reflexivity|reflexivity|apply anchored_word;vm_compute;reflexivity|].
apply(prepend_pair put_recipient _ _ (w2n heap_limit+148));[reflexivity|reflexivity|apply anchored_recipient;vm_compute;reflexivity|].
apply(prepend_pair (put_scalar _) _ _ (w2n heap_limit+181));[reflexivity|reflexivity|apply anchored_scalar;vm_compute;reflexivity|].
apply(prepend_pair put_calldata _ _ (heapEnd+31));[reflexivity|reflexivity|apply anchored_calldata|apply encoder_after_calldata].
Qed.

Theorem encoding_writes_result {F} (s t:state 64 F) base top ret:
mapped s ->has_word s(strlit "buf")base ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n heap_limit ->evaluate(encoding_writes,s)=(Some(panSem.Return ret),t) ->
(256<=w2n base ->encoded_transaction_result base ret) /\
(globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr).
Proof.
intros M Buf Hp Range E;destruct(returned_decl _ _ _ _ _ _ _ E) as (body & u & B & R1 & ->).
change(eval s(increment(strlit "buf")(n2w 10))=Some body) in B;rewrite(increment_eval _ _ _ _ Buf) in B;injection B as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (ptr & v & V & R2 & ->);cbn [eval set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V;injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ R2) as (tag & z & _ & R3 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R3) as (w & last & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st) in * end.
assert(B:has_word first(strlit "body")(base+n2w 10)%w /\has_word first(strlit "p")(base+n2w 10)%w) by
(unfold first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
assert(Room:w2n heap_limit+10<dimword 64) by (vm_compute;reflexivity).
destruct(encoder_fields_frame first last base top _ ret M (proj1 B)(proj2 B) ltac:(rewrite frame_slot_offset by lia;lia) Hp Range Tail)as[Result Frame].
split;[intros Low;apply Result;[exact Low|rewrite frame_slot_offset by lia;lia]|exact Frame].
Qed.

Theorem encoding_writes_frame {F} (s t:state 64 F) base top ret:
mapped s ->has_word s(strlit "buf")base ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n heap_limit ->evaluate(encoding_writes,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof. intros M B H Range E;exact(proj2(encoding_writes_result s t base top ret M B H Range E)). Qed.
End QcLC.

Module Qch4.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe5 QblV Qbe1 Qkm QVS QJ Qbs Qa5 QZ Qcs Qa0.
Import QblW QbgW Qbor Qae QaM.
Import Qbrd QarY Qbdb Qa9P QaB QbQ QgB QbiS Qat.
Import Qbux.
Import QbxO Qj6 QacK QgZ Qau QaT Q2E QaA QlC Qng Qag.
Import Qc9 QbBw QUd QGn Qci.
Import QaM8 QjD.
Import QcLC QgO Q3c Qax QkO QbV QaL Qao Qaa.
Import Qad QbP.
Theorem generic_encoder_heap_frame {F} (s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(encoding_program,s)=(Some(panSem.Return ret),t) ->
exists next,globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\w2n hp<=w2n next<=w2n heap_limit /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M Ptr Ok E;rewrite encoding_allocation_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & v & mid & last & Args & L & Bound & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "tx_encode_bound")=Some([(strlit "tx",One)],(function_body guestFn_tx_encode_bound,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
pose proof(encoding_bound_read_only (set_locals ls(dec_clock s)) mid _ (proj1 M) Bound) as MG.
lazymatch type of Run with evaluate(_,?st)=_=>set(staged:=st) in * end.
assert(P:heap_ptr_at staged hp) by (unfold heap_ptr_at;unfold staged;cbn [set_var set_locals globals];rewrite(f_equal snd MG:globals mid=globals s);exact Ptr).
assert(Ms:mapped staged) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Bound M).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & fn & params & shape & value & z & end_ & A & Look & Alloc & Body & ->).
rewrite(proj1 Ms) in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as(size & V & Arg & ->).
destruct(heap_alloc_return (set_locals params(dec_clock staged)) z size value (proj1 Ms) Arg Alloc)
as(base & At & Room & Limit & -> & Mem & Glob).
change(FLOOKUP(globals staged)(strlit "heap_ptr")=Some(ValWord base)) in At;unfold heap_ptr_at in P;rewrite P in At;injection At as <-.
specialize(Room Ok).
lazymatch type of Body with evaluate(_,?st)=_=>set(buf:=st) in * end.
assert(Buf:has_word buf(strlit "buf")hp) by (unfold buf,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped buf) by exact(mapped_preserved _ _ _ _ Alloc Ms).
assert(Pz:heap_ptr_at buf (heap_next hp size)) by(unfold heap_ptr_at;change(globals buf) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity).
destruct(encoding_writes_frame buf end_ hp (heap_next hp size) ret Mb Buf Pz ltac:(lia) Body) as (G & Keep).
exists(heap_next hp size);split;[change(globals end_=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp size)));rewrite G;change(globals buf) with(globals z);rewrite Glob;change(globals (set_locals params(dec_clock staged))) with(globals mid);rewrite(f_equal snd MG:globals mid=globals s);reflexivity|split;[lia|]].
intros addr Low;change(memory end_ addr=memory s addr);rewrite Keep by exact Low;change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun mg=>fst mg addr)MG).
Qed.
Theorem transaction_encoder_heap_frame {F} (s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists next,globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\w2n hp<=w2n next<=w2n heap_limit /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M Ptr Ok E;rewrite evaluate_eqn in E;cbn [function_body guestFn_encode_transaction body evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A in E;[|discriminate E];destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in E;[|discriminate E].
assert(Fn:FLOOKUP guest_table(strlit "tx_encode_generic")=Some([(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)],(encoding_program,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(encoding_program,set_locals ls(dec_clock s))) as [[r|] u] eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
exact(generic_encoder_heap_frame (set_locals ls(dec_clock s)) u hp ret M Ptr Ok Run).
Qed.
End Qch4.

Module QbUH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY Qdl QaJ QaR Qad Qae Qaj QaC QZ QQ Qch4 QT QN.
Open Scope N_scope.

Import alignment.
Lemma records_in_interval {F}(s t:state 64 F) base lo hi rows:
memaddrs t=memaddrs s ->w2n base<=w2n lo ->
(forall r,List.In r rows ->w2n base+record_offset r+8<=w2n hi) ->
(forall a,w2n base<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->
records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Dom;revert lo;induction rows as[|r rs IH];intros lo Lo Fields Cells Rows;[exact Rows|].
destruct Rows as(tab & stop & Begin & [Slot [Range Layout]] & End & Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact End|apply(IH stop);[lia|intros f InF;apply Fields;now right|exact Cells|exact Tail]]]].
split;[destruct Slot as[D C];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Cells;[exact C|pose proof(Fields r (or_introl eq_refl));rewrite frame_slot_offset by(pose proof(w2n_lt hi);lia);lia|pose proof(Fields r (or_introl eq_refl));rewrite frame_slot_offset by(pose proof(w2n_lt hi);lia);lia]]|split;[exact Range|]].
apply(empty_header_transport s t stop stop tab _ _ _ Layout (N.le_refl _) Dom);intros off H;unfold gas_cell;apply Cells;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia.
Qed.

Definition initialized_tx_record {F}(s:state 64 F) base stop hp:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord base) /\heap_ptr_at s hp /\
w2n base+72<=w2n stop /\w2n stop<=w2n hp<=w2n heap_limit /\
records_in_order s base (heap_next base(n2w 72)) stop tx_rows.

Lemma initialized_record_transfer {F}(s t:state 64 F) base stop hp next:
initialized_tx_record s base stop hp ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
heap_ptr_at t next ->w2n hp<=w2n next<=w2n heap_limit ->
(forall a,w2n base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
initialized_tx_record t base stop next.
Proof.
intros(Ts & Hp & Begin & R & Rows) Dom G Next Limit Keep.
split;[rewrite G;exact Ts|split;[exact Next|split;[exact Begin|split;[lia|]]]].
apply(records_in_interval s t _ _ _ _ Dom);[| |intros a Lo L;apply Keep;lia|exact Rows].
{ unfold heap_next;rewrite w2n_align;change(w2n base<=w2n((base+n2w 79)%w)/8*8);rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;change(w2n heap_limit) with 2952790016 in R;lia);lia. }
intros r InR;assert(B:record_offset r+8<=72).
{ unfold tx_rows in InR;cbn [List.In] in InR;repeat destruct InR as[<-|InR];try contradiction;vm_compute;discriminate. }
lia.
Qed.
Theorem encoded_tx_record {F}(s t:state 64 F) base stop hp ret:
mapped s ->initialized_tx_record s base stop hp ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists next,initialized_tx_record t base stop next.
Proof.
intros M R Run;pose proof R as(_ & Ptr & _ & Limit & _).
destruct(transaction_encoder_heap_frame s t hp ret M Ptr (proj2 Limit) Run) as(next & G & Range & Keep).
exists next;apply(initialized_record_transfer s t _ _ hp _ R (proj1(evaluate_invariants _ _ _ _ Run)));[rewrite G,FLOOKUP_UPDATE;reflexivity|unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Range|intros a _ L;exact(Keep a L)].
Qed.
End QbUH.

Module Qma.
Import Qb7U.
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
Import QN QT QU Qcy QQ Qes QL0 QLZ Qa8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters SourceSemantics.
Import QZD QblU Qbe5 QblV Qbe1 Qkm QVS QJ Qbs Qa5 QZ Qcs Qa0.
Import QblW QbgW Qbor Qae QaM.
Import Qbrd QarY Qbdb Qa9P QaB QbQ QgB QbiS Qat.
Import Qbux.
Import QbxO Qj6 QacK QgZ Qau QaT Q2E QaA QlC Qng Qag.
Import Qc9 QbBw QUd QGn Qci.
Import QaM8 QjD.
Import QcLC QgO Q3c Qax QkO QbV QaL Qao Qaa.
Theorem generic_encoding_result {F} (s t:state 64 F) hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(encoding_program,s)=(Some(panSem.Return ret),t) ->
(256<=w2n hp ->encoded_transaction_result hp ret) /\
(exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M Ptr Ok E;rewrite encoding_allocation_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & v & mid & last & Args & L & Bound & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "tx_encode_bound")=Some([(strlit "tx",One)],(function_body guestFn_tx_encode_bound,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
pose proof(encoding_bound_read_only (set_locals ls(dec_clock s)) mid _ (proj1 M) Bound) as MG.
lazymatch type of Run with evaluate(_,?st)=_=>set(staged:=st) in * end.
assert(P:arena_pointers staged hp fp sp) by (unfold arena_pointers;unfold staged;cbn [set_var set_locals globals];rewrite(f_equal snd MG:globals mid=globals s);exact Ptr).
assert(Ms:mapped staged) by exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Bound M).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & fn & params & shape & value & z & end_ & A & Look & Alloc & Body & ->).
rewrite(proj1 Ms) in Look;pose proof Look as K;unfold lookup_code in K;rewrite alloc_lookup_fields in K.
destruct(_ && _)%bool eqn:B in K;[|discriminate K];apply Bool.andb_true_iff in B as [_ Types];apply bool_decide_spec in Types.
inversion Types as [|? a ? rest Shape Tail];subst;clear Types;inversion Tail;subst;clear Tail.
destruct a as [[size]| |];try discriminate Shape.
destruct(alloc_array_call _ _ _ _ (dec_clock staged) z hp fp sp value (proj1 Ms) P Ok Look Alloc) as (-> & Fit & Pz & Oz & Mem).
lazymatch type of Body with evaluate(_,?st)=_=>set(buf:=st) in * end.
assert(Buf:has_word buf(strlit "buf")hp) by (unfold buf,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped buf) by exact(mapped_preserved _ _ _ _ Alloc Ms).
destruct(encoding_writes_result buf end_ hp (heap_next hp size) ret Mb Buf (proj1 Pz) ltac:(pose proof(proj1(proj2 Oz));split;[lia|assumption]) Body) as (Result & G & Keep);split;[exact Result|].
exists(heap_next hp size);split;[change(arena_pointers end_ (heap_next hp size) fp sp);unfold arena_pointers;rewrite G;exact Pz|split;[exact Oz|split;[lia|]]].
intros addr Low;change(memory end_ addr=memory s addr);rewrite Keep by exact Low;change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun mg=>fst mg addr)MG).
Qed.
Theorem generic_encoding_frame {F} (s t:state 64 F) hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(encoding_program,s)=(Some(panSem.Return ret),t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof. intros M Ptr Ok E;exact(proj2(generic_encoding_result s t hp fp sp ret M Ptr Ok E)). Qed.
Theorem wrapper_encoding_result {F} (s t:state 64 F) hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
(256<=w2n hp ->encoded_transaction_result hp ret) /\
(exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M Ptr Ok E;rewrite evaluate_eqn in E;cbn [function_body guestFn_encode_transaction body evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A in E;[|discriminate E];destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in E;[|discriminate E].
assert(Fn:FLOOKUP guest_table(strlit "tx_encode_generic")=Some([(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)],(encoding_program,Comb[One;One]))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(encoding_program,set_locals ls(dec_clock s))) as [[r|] u] eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|injection E as -> <-].
exact(generic_encoding_result (set_locals ls(dec_clock s)) u hp fp sp ret M Ptr Ok Run).
Qed.
Theorem wrapper_encoding_frame {F} (s t:state 64 F) hp fp sp ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(function_body guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof. intros M Ptr Ok E;exact(proj2(wrapper_encoding_result s t hp fp sp ret M Ptr Ok E)). Qed.

Definition after_transaction_encoding:=match from_encoding with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qbn.
Import ProtectedGlobal QaW.
Lemma encoding_keeps_block_pointer {F}:@global_frame (strlit "bo") F (function_body guestFn_encode_transaction).
Proof. apply(full_globals_sound _ _ (preserves_key_sound _ 16));vm_compute;reflexivity. Qed.
End Qma.

Module Qo1.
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
Import Qda QEJ Qgb QaT QU QaL Qao Qa5 Qcy QJ QtO.
Local Opaque evaluate guest_table.
Import QaB QbQ Qa0 QaA.
Import Q4q Q4r QkT QZD QZ QQ Qem Qag Qcc Qfn Ql0 QbV Qbs.
Import Qci Qgu QY Qcs.
Import Parameters SourceSemantics.

Import Qg7 QZ3 QRs Qd0 Qae Qat Qcp QgC QaW ProtectedGlobal QbV.
Import Q3c.
Import Q50 QSG Qa6 QaI QaC Q2E.
Import QgZ QgO Qqp QSm QfG Qax QLF QOp Qau QGH.
Import Q13 QYi QpF Qbn.
Import Qk0.
Import Q6q Q5t Q7c.
Import QYj QacJ.
Import QVS Qe6 Qkm.
Definition descriptor_addr_expr := gas_addr(strlit "bo")24.
Definition descriptor_terms:list(exp 64) := [panLang.Load One descriptor_addr_expr;Panop Mul [Var Local(strlit "index");Const(n2w 16)]].
Definition descriptor_write (second:bool) : prog 64 :=
Store (Op asm.Add (if second then descriptor_terms++[Const(n2w 8)] else descriptor_terms))
(RField (if second then 1 else 0) (Var Local(strlit "enc"))).
Definition descriptor_tail := match from_encoding with DecCall _ _ _ _ (Seq _ (Seq _ tail))=>tail|_=>Skip end.





Lemma descriptor_write_address {F} (s:state 64 F) bo array idx (second:bool) :
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s (bo+n2w 24)%w ->
gas_cell s bo 24=panSem.Word array ->has_word s(strlit "index")idx ->
eval s (Op asm.Add (if second then descriptor_terms++[Const(n2w 8)] else descriptor_terms))=
Some(ValWord(if second then (slice_address array idx+n2w 8)%w else slice_address array idx)).
Proof.
intros B Dom Cell Ix;pose proof(read_stored_scalar s descriptor_addr_expr _ _ (gas_address_eval _ _ _ _ B) Dom Cell) as Read.
unfold descriptor_terms;remember (panLang.Load One descriptor_addr_expr) as ptr in *.
destruct second;cbn [List.app eval OPT_MMAP];rewrite Read,Ix.
- change (Some(ValWord(array+((idx*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((array+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change (Some(ValWord(array+((idx*n2w 16)+n2w 0))%w)=Some(ValWord(array+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.




Import Qma.
End Qo1.

Module QHR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qqp QaI QbUH Qo1 Qma Qkm QaZ QJ QG QU QZ Qad QY Qae QgO QaT QaC Q3c Qab QQ QN QT.
Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.








Lemma descriptor_stores_frame {F}(s u v:state 64 F) bo array i bytes len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
gas_cell s bo 24=Word array ->has_word s(strlit "index")(n2w i) ->
(bo+n2w 24)%w<>slice_address array(n2w i) ->
FLOOKUP(locals s)(strlit "enc")=Some(panSem.RStruct[ValWord bytes;ValWord len]) ->
evaluate(descriptor_write false,s)=(None,u) ->evaluate(descriptor_write true,u)=(None,v) ->
globals v=globals s /\memaddrs v=memaddrs s /\be v=be s /\
forall a,a<>slice_address array(n2w i) ->a<>(slice_address array(n2w i)+n2w 8)%w ->
memory v a=memory s a.
Proof.
intros Bo D Cell Id Sep Enc First Second.
pose proof(descriptor_write_address s bo array (n2w i) false Bo D Cell Id)as Addr.
assert(V0:eval s (RField 0(Var Local(strlit "enc")))=Some(ValWord bytes)) by(cbn [eval];rewrite Enc;reflexivity).
destruct(stored_word _ _ _ _ _ _ Addr V0 First) as (_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ First) as (Lu & Gu).
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)) by(rewrite Gu;exact Bo).
assert(Du:memaddrs u (bo+n2w 24)%w) by(rewrite(proj1(evaluate_invariants _ _ _ _ First));exact D).
assert(Cu:gas_cell u bo 24=panSem.Word array) by(unfold gas_cell;rewrite Keep by exact Sep;exact Cell).
assert(Iu:has_word u(strlit "index")(n2w i)) by(unfold has_word;rewrite Lu;exact Id).
pose proof(descriptor_write_address u bo array (n2w i) true Bu Du Cu Iu) as Addr2.
assert(V1:eval u (RField 1(Var Local(strlit "enc")))=Some(ValWord len)) by(cbn [eval];rewrite Lu,Enc;reflexivity).
destruct(stored_word _ _ _ _ _ _ Addr2 V1 Second) as (_ & _ & Keep2).
destruct(store_keeps_bindings _ _ _ _ Second) as (Lv & Gv).
destruct(evaluate_invariants _ _ _ _ First)as(Du' & _ & Bu' & _).
destruct(evaluate_invariants _ _ _ _ Second)as(Dv' & _ & Bv' & _).
split;[exact(eq_trans Gv Gu)|split;[exact(eq_trans Dv' Du')|split;[exact(eq_trans Bv' Bu')|]]].
intros a A B;rewrite Keep2,Keep by assumption;reflexivity.
Qed.
End QHR.

Module QbOR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb3 QkO QaZ Qbq.
Import lemmas.
Import asm.
Import QaL Qcy Qbi3 QRb QeV QZ.
Definition transaction_spans (mem:word 64->word_lab 64)(arr p:word 64) limit n :=
forall j,j<n ->exists lo hi,lo<=hi<=limit /\
mem(arr+n2w(16*j))%w=panSem.Word(p+n2w lo)%w /\mem(tx_length_cell arr j)=panSem.Word(n2w(hi-lo)).
Lemma close_transaction_span {F}(s t:state 64 F) key high low arr p j hi lo limit:
has_word s(strlit "arr")arr ->has_word s key(n2w(j+1)) ->has_word s(strlit high)hi ->has_word s(strlit low)lo ->
w2n lo<=w2n hi<=limit ->w2n arr+16*(j+1)<=dimword 64 ->
transaction_spans(memory s)arr p limit j ->
memory s(arr+n2w(16*j))%w=panSem.Word(p+lo)%w ->
evaluate(panLang.Store(prior_length_address key)(Op Sub[loc high;loc low]),s)=(None,t) ->
transaction_spans(memory t)arr p limit(j+1).
Proof.
intros A J H L R Fit Old Open Run.
destruct(write_descriptor_length s t key high low arr j hi lo A J H L (proj1 R) Run)as(W & Frame).
intros k Bound;assert(Pointer:(arr+n2w(16*k))%w<>tx_length_cell arr j).
{ intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite Frame by exact Pointer.
destruct(N.eq_dec k j)as[->|Different].
- exists(w2n lo),(w2n hi);rewrite n2w_w2n;auto.
- destruct(Old k ltac:(lia))as(a & b & Size & P & Len);exists a,b;split;[exact Size|split;[exact P|]].
rewrite Frame;[exact Len|];intro Eq;apply(f_equal w2n)in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End QbOR.

Module Qcuq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qaj QY Qad QN QT QU QQ Qab QG QJ Qkm Qao Qau QaT Qax Qjb QHR Qqp.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qb3 QkO QaZ Qbq.
Import lemmas.
Import asm.
Import QaL Qcy Qbi3 QRb QeV QZ.
Import QbOR.
Lemma transaction_span_end {F}(s:state 64 F) arr p limit n k (h:word 64):
transaction_spans(memory s)arr p limit n ->k<n ->w2n p+limit<=w2n h ->
exists ptr len,memory s(arr+n2w(16*k))%w=panSem.Word ptr /\
memory s(tx_length_cell arr k)=panSem.Word len /\w2n p<=w2n ptr /\w2n ptr+w2n len<=w2n p+limit.
Proof.
intros Rows K Fit;destruct(Rows k K)as(a & b & Bounds & P & L).
exists(p+n2w a)%w,(n2w(b-a));split;[exact P|split;[exact L|]].
pose proof(w2n_lt h);rewrite frame_slot_offset by lia;rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
Lemma transaction_spans_frame {F}(s t:state 64 F)arr p limit n:
w2n arr+16*n<=dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*n ->memory t a=memory s a) ->
transaction_spans(memory s)arr p limit n ->transaction_spans(memory t)arr p limit n.
Proof.
intros Room Keep Old k K;destruct(Old k K)as(a & b & Size & P & L);exists a,b;split;[exact Size|].
unfold tx_length_cell in *;rewrite !Keep by(rewrite frame_slot_offset by lia;lia);auto.
Qed.
End Qcuq.

Module QcLD.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafE QaeT QagX Qs9 Qtq Qap QY Qci Qa1 Qa0 Qae.
Import QaiJ Q5J QcR.
Import QaI QaB QiY QgZ QbFr Qbi3 QQg QeV Qba QaM Qgu QaC.
Import QbOR.
Lemma guarded_span_store {F}(s t:state 64 F) arr p len prev curr j:
has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "o")curr ->has_word s(strlit "prev")prev ->
w2n prev<=w2n curr<=len ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->
transaction_spans(memory s)arr p len(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->
evaluate(if_previous,s)=(None,t) ->transaction_spans(memory t)arr p len j.
Proof.
intros A I O P Mono Small Fit Old Open E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia);rewrite J in I.
unfold if_previous in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(signed_positive_index s k ltac:(lia) I)in E.
rewrite J;apply(close_transaction_span s t (strlit "i") "o" "prev" arr p k curr prev len);try assumption;try lia;apply Open;lia.
Qed.
Theorem split_row_spans {F}(s t:state 64 F) arr p len first prev j:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "prev")prev ->has_word s(strlit "i")(n2w j) ->
w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->transaction_spans(memory s)arr p (w2n len)(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->
evaluate(split_row,s)=(None,t) ->transaction_spans(memory t)arr p (w2n len) j /\exists curr,has_word t(strlit "prev")curr /\w2n curr<=w2n len /\memory t(arr+n2w(16*j))%w=Word(p+curr)%w.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old Open E;rewrite split_row_shape in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Body & ->);destruct(op_returns_word _ _ _ _ Read) as(curr & ->).
set(b:=set_var(strlit "o")(ValWord curr)s) in *.
assert(O:has_word b(strlit "o")curr) by apply bind_same.
assert(K:forall key w,key<>strlit "o" ->has_word s key w ->has_word b key w) by(intros;apply bind_other;congruence).
destruct(seq_done _ _ _ _ Body) as(u & Check & Next).
destruct(split_order_normal b u curr first len prev C O (K (strlit "first") _ ltac:(discriminate) Fst) (K (strlit "len") _ ltac:(discriminate) L)
(K (strlit "prev") _ ltac:(discriminate) Pr) Check) as(Range & Same);subst u.
destruct(seq_done _ _ _ _ Next) as(z & Maybe & Rest).
pose proof(guarded_span_store b z arr p (w2n len) prev curr j (K (strlit "arr") _ ltac:(discriminate) A) (K (strlit "i") _ ltac:(discriminate) I) O
(K (strlit "prev") _ ltac:(discriminate) Pr) Range Limit ltac:(lia) Old Open Maybe)as Prior.
assert(Kept:forall key w,QaM.framed key if_previous=true ->has_word b key w ->has_word z key w)
by(intros key w Test V;unfold has_word;rewrite(QaM.framed_sound _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(seq_done _ _ _ _ Rest) as(y & Ptr & Bumps).
assert(Oz:has_word z(strlit "o")curr) by(exact(Kept _ _ eq_refl O)).
assert(Pz:has_word z(strlit "p")p) by(exact(Kept _ _ eq_refl(K (strlit "p") _ ltac:(discriminate) P))).
pose proof(indexed_eval z (strlit "arr")(strlit "i") arr (n2w j) 16
(Kept _ _ eq_refl(K (strlit "arr") _ ltac:(discriminate) A)) (Kept _ _ eq_refl(K (strlit "i") _ ltac:(discriminate) I))) as Addr.
destruct(stored_word _ _ _ _ _ _ Addr (add_locals_eval z "p" "o" p curr Pz Oz) Ptr) as(_ & Written & Frame).
destruct(seq_done _ _ _ _ Bumps) as(f & Prev & Inc);destruct(assignment_state _ _ _ _ Prev) as(pv & V & ->).
change(eval y(loc "o")=Some pv) in V;assert(Oy:has_word y(strlit "o")curr) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr)) in Oy;rewrite Oy in V;injection V as <-.
destruct(assignment_state _ _ _ _ Inc) as(iv & _ & ->);split.
- intros k B;destruct(Prior k B)as(a & d & Range0 & Pk & Lk);exists a,d;split;[exact Range0|].
unfold indexed_word in Frame;rewrite word_mul_n2w in Frame.
change(memory y(arr+n2w(16*k))%w=Word(p+n2w a)%w /\memory y(tx_length_cell arr k)=Word(n2w(d-a))).
split;rewrite Frame;try assumption;intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- exists curr;split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]]|split;[lia|]].
unfold indexed_word in Written;rewrite word_mul_n2w in Written;replace(16*j)with(j*16)by lia;exact Written.
Qed.
End QcLD.

Module Qdar.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafE QaeT QagX Qs9 Qtq Qap QY Qci Qa1 Qa0 Qae.
Import QaiJ Q5J QcR.
Import QaI QaB QiY QgZ QbFr Qbi3 QQg QeV Qba QaM Qgu QaC.
Import QbOR.
Import QbxL QcLD QdQ Qd0.
Theorem split_loop_spans {F} arr p len first n:forall (s t:state 64 F) j prev,
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->has_word s(strlit "first")first ->
has_word s(strlit "count")(n2w n) ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "prev")prev ->
j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->transaction_spans(memory s)arr p (w2n len)(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->
evaluate(While split_loop_test split_row,s)=(None,t) ->transaction_spans(memory t)arr p (w2n len)(n-1) /\exists last,has_word t(strlit "prev")last /\(0<n ->w2n last<=w2n len) /\(0<n ->memory t(arr+n2w(16*(n-1)))%w=Word(p+last)%w).
Proof.
intros s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old Open E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(split_count_guard s j n I Count Le Small) in E.
destruct(N.ltb_spec j n) as[Next|Stop].
2:{ injection E as <-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn [ValWord negb] in E;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in E;cbn [negb] in E.
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s)) as[[r|]u] eqn:Row.
- pose proof(byte_flow_sound split_row eq_refl _ _ _ Row) as Bad;destruct r;try discriminate E;contradiction.
- destruct(split_row_spans (dec_clock s) u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia) ltac:(lia) Old Open Row) as(Sizes & last & Prev & Last & OpenNext).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(K:forall key w,QaM.framed key split_row=true ->has_word s key w ->has_word u key w)
by(intros key w Good V;unfold has_word;rewrite(QaM.framed_sound _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(nested_stride_sound(strlit "i")split_row 1 eq_refl (dec_clock s)(n2w j) I) as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u) ltac:(lia) u eq_refl t (j+1) last (eq_trans(evaluate_code_invariant _ _ _ _ Row) C)
(K (strlit "arr") _ eq_refl A)(K (strlit "p") _ eq_refl P)(K (strlit "len") _ eq_refl L)(K (strlit "first") _ eq_refl Fst)(K (strlit "count") _ eq_refl Count) Inc Prev ltac:(lia) Small Cap Fit
(fun _=>Last) ltac:(replace(j+1-1) with j by lia;exact Sizes) ltac:(intros _;replace(j+1-1) with j by lia;exact OpenNext) E).
Qed.
End Qdar.

Module Qdas.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafE QaeT QagX Qs9 Qtq Qap QY Qci Qa1 Qa0 Qae.
Import QaiJ Q5J QcR.
Import QaI QaB QiY QgZ QbFr Qbi3 QQg QeV Qba QaM Qgu QaC.
Import QbOR.
Import QbxL QcLD QdQ Qd0.
Import Qaj QaT Qdar QblJ Qbq6 Qau.
Theorem split_written_spans {F}(s t:state 64 F) arr p len first n ret:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->
w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->
ret=split_answer arr n /\transaction_spans(memory t)arr p (w2n len)n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite split_after_reserve_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(i & z & [= <-] & Init & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init) as(v & fin & Read & Body & ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first)) by(apply bind_other;[discriminate|exact Fst]).
rewrite V in Read;injection Read as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->has_word s key w ->has_word b key w)
by(intros;unfold b;apply bind_other;[congruence|apply bind_other;congruence]).
destruct(Qau.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r X=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin _ X) Body) as(u & Loop & Tail).
assert(Ib:has_word b(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
assert(Ab:has_word b(strlit "arr")arr) by(apply K;congruence || discriminate).
assert(Lb:has_word b(strlit "len")len) by(apply K;congruence || discriminate).
assert(Nb:has_word b(strlit "count")(n2w n)) by(apply K;congruence || discriminate).
destruct(split_loop_spans arr p len first n b u 0 first C Ab (K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)
Lb (K (strlit "first") _ ltac:(discriminate) ltac:(discriminate) Fst) Nb Ib ltac:(apply bind_same)
ltac:(lia) Small Cap Fit ltac:(lia) ltac:(intros j B;lia) ltac:(lia) Loop) as(Sizes & last & Prev & Bound & Open).
assert(Ku:forall key w,QaM.framed key(While split_loop_test split_row)=true ->has_word b key w ->has_word u key w)
by(intros key w Good H;unfold has_word;rewrite(QaM.framed_sound _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku (strlit "arr") _ eq_refl Ab) as Au;pose proof(Ku (strlit "count") _ eq_refl Nb) as Nu;pose proof(Ku (strlit "len") _ eq_refl Lb) as Lu.
destruct(return_after_store _ _ _ _ _ _ Tail) as(y & Put & End).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Ly.
assert(Ay:has_word y(strlit "arr")arr) by(unfold has_word;rewrite Ly;exact Au).
assert(Ny:has_word y(strlit "count")(n2w n)) by(unfold has_word;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn [split_result evaluate_body eval loc extra.OPT_MMAP] in End;rewrite Ay,Ny in End;cbn [option.OPTION_BIND option_map] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|];change(transaction_spans(memory y)arr p (w2n len)n);destruct(N.eq_dec n 0) as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1) by(unfold k;lia);rewrite Eq in Nu.
rewrite Eq;apply(close_transaction_span u y (strlit "count") "len" "prev" arr p k len last (w2n len));try assumption;try lia;try(apply Open;lia).
Qed.
End Qdas.

Module Qdat.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafE QaeT QagX Qs9 Qtq Qap QY Qci Qgu Qa1 Qa0 Qae.
Import QaiJ Q5J QcR QaM.
Import QSo Q9q QSb QbOy QcLm Qb8o QblJ Qbi3 QbxL Qbq6 Qad Qba QaN ProtectedGlobal QaT QQg QaB.
Import ast.
Import Qdas QbOR.
Theorem allocated_split_spans {F}(s t:state 64 F) hp p len first n ret:mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->
evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
ret=split_answer hp n /\transaction_spans(memory t)hp p (w2n len)n /\allocated_through(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nw in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val (proj1 M) eq_refl Run) as(arr & Ptr & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s arr) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(heap_next hp(n2w n*n2w 16)%w)) in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64) with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end;pose proof(mapped_preserved _ _ _ _ Run M) as Mb.
assert(C:code b=guest_table) by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->has_word s k w ->has_word b k w) by(intros k w Ne V;unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact V).
pose proof(w2n_lt(heap_next hp(n2w n*n2w 16)%w)) as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(split_written_spans b fin hp p len first n ret C (bind_same _ _ _) (K (strlit "p") _ ltac:(discriminate) P)
(K (strlit "len") _ ltac:(discriminate) L)(K (strlit "first") _ ltac:(discriminate) Fst)(K (strlit "count") _ ltac:(discriminate) Nw) Small Cap ltac:(lia) Tail) as(Answer & Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(heap_next hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound (strlit "heap_ptr") _ (@routine_keeps_global_sound F (strlit "heap_ptr") 4) split_after_reserve eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma split_nonempty_spans {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_nonempty,s)=(Some(panSem.Return ret),t) ->
exists n,n<1073741824 /\ret=split_answer hp n /\transaction_spans(memory t)hp p (w2n len)n /\allocated_through(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(returning_sequence (ssz_check_at_head split_nonempty) split_first_decl _ _ _ eq_refl E) as(u & Low & Decl).
destruct(passed_ssz_guard_state s u _ (n2w 20)(proj1 M) Low) as(_ & ->).
destruct(returned_decl (strlit "first") One split_first_value split_first_tail _ _ _ Decl) as(v & z & R & Body & ->).
destruct(installed_split_first F s v R) as(first & -> & FirstFit);set(b:=set_var(strlit "first")(ValWord first)s) in *.
destruct(returning_sequence (ssz_check_at_head split_first_tail) (Dec(strlit "count")One split_shift_count split_count_tail) _ _ _ eq_refl Body) as(w & Checked & Counted).
destruct(passed_ssz_guard_state b w _ (n2w 21)(proj1 M) Checked) as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted) as(v & fin & Count & More & ->).
assert(Fb:has_word b(strlit "first")first) by apply bind_same.
cbn [split_shift_count loc eval] in Count;rewrite Fb in Count;injection Count as <-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b) in *.
destruct(returning_sequence (ssz_check_at_head split_count_tail) split_array_site _ _ _ eq_refl More) as(y & Lim & Alloc).
destruct(passed_ssz_guard_state c y _ (n2w 22)(proj1 M) Lim) as(_ & ->).
assert(Small:w2n cnt<1073741824) by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296) in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->has_word s k w ->has_word c k w) by(intros;unfold c,b;apply bind_other;[congruence|apply bind_other;congruence]).
exists(w2n cnt);split;[exact Small|];exact(allocated_split_spans c fin hp p len first (w2n cnt) ret M H Hi
(K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)(K (strlit "len") _ ltac:(discriminate) ltac:(discriminate) L)
ltac:(apply bind_other;[discriminate|exact Fb]) ltac:(rewrite n2w_w2n;apply bind_same) Small Cap Alloc).
Qed.
Theorem installed_split_spans {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=split_answer arr n /\n<1073741824 /\transaction_spans(memory t)arr p (w2n len)n /\(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq split_first_guard split_nonempty,s)=(Some(panSem.Return ret),t)) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0) then n2w 1 else n2w 0))) by(cbn [loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn split_first_guard s) in E;change split_first_guard with (If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip) in E;cbn [evaluate_body] in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s) with
|(None,u)=>evaluate(split_nonempty,u)|(Some _ as r,u)=>(r,u) end=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map] in E;destruct(_<=?_) in E;[injection E as <- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n heap_limit);lia]].
- change(match evaluate(panLang.Skip,s) with |(None,u)=>evaluate(split_nonempty,u)|(Some _ as r,u)=>(r,u) end=(Some(panSem.Return ret),t)) in E.
rewrite(evaluate_eqn panLang.Skip s) in E;destruct(split_nonempty_spans s t hp p len ret M H Hi P L Cap E) as(n & Small & Answer & Sizes & Heap).
exists hp,n;auto.
Qed.
End Qdat.

Module Qdau.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafE QaeT QagX Qs9 Qtq Qap QY Qci Qgu Qa1 Qa0 Qae.
Import QaiJ Q5J QcR QaM.
Import QaXA QRb QaYX Qd5 Qcue QbOy QSo Q9q QaN QJ Qad QblJ.
Import Qdat QbOR.
Lemma split_answer_unique a b n m: n<1073741824 ->m<1073741824 ->split_answer a n=split_answer b m -> a=b /\n=m.
Proof. intros N M E;unfold split_answer in E;injection E as A B;rewrite !N.mod_small in B by(change(dimword 64)with 18446744073709551616;lia);auto. Qed.
Theorem payload_split_spans {F}(s t:state 64 F) hp p lo hi out:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->w2n sponge_frontier<=w2n p ->w2n p+w2n hi+8<=w2n hp ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists arr n (b last:state 64 F),n<1073741824 /\(raw_descriptor_values b arr hp n /\transaction_spans(memory b)arr (p+lo)%w (w2n hi-w2n lo)n) /\(0<n ->arr=hp) /\
allocated_through(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(split_answer arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached QG.entry_call start payload_split_binding s ->8<=w2n hp ->
below_split_array s b hp) /\
evaluate(payload_split_tail,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap LowRaw UpperRaw E;rewrite payload_split_instruction in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s (strlit "ssz_split_var_list") [payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)] pc ls rt) by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Zero in E;discriminate E).
cbn [extra.OPT_MMAP payload_tx_start payload_tx_bytes loc eval] in Args;rewrite P,L,U in Args;injection Args as <-.
rewrite(proj1 M) in Look;destruct(payload_split_lookup _ _ _ _ _ _ Look) as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32) by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
assert(Addr:w2n(p+(lo+n2w 0))%w=w2n p+w2n lo)by(rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n lo)at 1;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Size:w2n(hi-lo)%w=w2n hi-w2n lo)by(apply word_sub_w2n,WORD_LS;exact Ord).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(installed_split_indexed_values en z hp (p+(lo+n2w 0))%w (hi-lo)%w val M H Fit ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) B ltac:(lia) ltac:(lia) Call) as(arr & n & Ans & Small & Sizes & Where & Heap) end.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(installed_split_spans en z hp (p+(lo+n2w 0))%w (hi-lo)%w val M H Fit ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) B Call)as(arr2 & n2 & Ans2 & Sm2 & Spans & _) end.
destruct(split_answer_unique _ _ _ _ Small Sm2 (eq_trans(eq_sym Ans)Ans2))as[<- <-];subst val;rewrite(proj1 WORD_ADD_0),Size in Spans.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact(conj Sizes Spans)|];split;[exact Where|];split;[exact Heap|].
split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(mapped_preserved _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start split_ssz_body st) by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(installed_split_prefix start st z _ hp Ms M R H ltac:(lia) Call) end.
Qed.
End Qdau.

Module Qdav.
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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QafE QaeT QagX Qs9 Qtq Qap QY Qci Qgu Qa1 Qa0 Qae.
Import QaiJ Q5J QcR QaM.
Import Qcuo Qd5 Qcup QaYX QaXA Qa3Y QbUu QeV Qad QaN QblJ.
Import QbOR Qdau Qcuq.
Theorem returned_split_spans {F}(s t:state 64 F) pl hp base lo wd bal len out:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n pl+136<=w2n hp ->w2n sponge_frontier<=w2n base ->w2n base+w2n wd+8<=w2n hp ->
has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=2^32 ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\exists arr n top,memory t(pl+n2w 32)%w=Word arr /\memory t(pl+n2w 40)%w=Word(n2w n) /\
n<1073741824 /\(0<n ->arr=hp) /\heap_ptr_at t top /\w2n arr+16*n<=w2n top<=w2n heap_limit /\transaction_spans(memory t)arr (base+lo)%w (w2n wd-w2n lo)n.
Proof.
intros M H Fit Room Low Top P Base Lo W B L O Cap Run.
destruct(payload_split_spans s t hp base lo wd out M H Fit Base Lo W O Cap Low Top Run)
as(arr & n & b & last & Small & (Values & Spans) & Where & (top & Htop & Span) & Tx & Local & Mb & _ & Body & Mem & Gl).
assert(Dim:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
assert(Pb:has_word b(strlit "pl")pl)by(unfold has_word;rewrite Local by discriminate;exact P).
destruct(payload_transaction_values b last pl arr hp n out Pb Tx Dim Sep ltac:(pose proof(w2n_lt top);lia) Values Body)
as(u & Ptr & Cnt & V & Pub & Lu & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->has_word s k w ->has_word u k w)by(intros k w Ne;unfold has_word;rewrite Lu,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Body)as C2.
assert(C:code u=guest_table)by(rewrite <-C1,C2;exact(proj1 Mb)).
destruct(payload_withdrawal_result u last pl len bal wd out C (Inherit (strlit "pl") pl ltac:(discriminate) P)(Inherit (strlit "len") len ltac:(discriminate) L)
(Inherit (strlit "o_bal") bal ltac:(discriminate) B)(Inherit (strlit "o_wd") wd ltac:(discriminate) W) Dim End)as(Out & G & _ & _ & Keep).
split;[exact Out|exists arr,n,top;rewrite <-Mem].
split;[rewrite Keep;[exact Ptr|left;rewrite frame_slot_offset by lia;lia]|split;[rewrite Keep;[exact Cnt|left;rewrite frame_slot_offset by lia;lia]|]].
split;[exact Small|split;[exact Where|split;[unfold heap_ptr_at;rewrite <-Gl,G,Gu;exact Htop|split;[exact Span|]]]].
destruct(N.eq_dec n 0)as[->|Pos];[intros j J;lia|].
apply(transaction_spans_frame b last arr (base+lo)%w (w2n wd-w2n lo)n ltac:(pose proof(w2n_lt top);lia));[|exact Spans].
intros a A Z;rewrite Keep;[apply Pub;intro Eq;subst a;rewrite frame_slot_offset in A by lia;specialize(Sep ltac:(lia));lia|right;specialize(Sep ltac:(lia));lia].
Qed.
End Qdav.

Module QaDb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgZ QaI Qcy QaC Qba QaM Qhf Qaj Q7T QaVh.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QaBB QQO Qa3Y QaYX.
Import QaT Qau Qco.
Import QaEg QaDa Qgu QawB Q3d.
Import Q6t Qboo QaJb QJ Qaa.
Import QblK QaA Qbp Qgt Qag QQ.
Import QbxP QbxQ Qad Qae Qatq QSb QiY QaXA QG.
Import lemmas.
Import QeV Qap QbxR QcLB Qd5 QfA.
Import QbOR Qcuq Qdav.
Definition descriptors_below_payload {F}(s:state 64 F) arr n (pl:word 64):=forall j,j<n ->exists ptr len,
memory s(arr+n2w(16*j))%w=Word ptr /\memory s(tx_length_cell arr j)=Word len /\
w2n sponge_frontier<=w2n ptr /\w2n ptr+w2n len+8<=w2n pl.
Definition decoded_tx_spans {F}(s:state 64 F)pl (hp:word 64):=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\descriptors_below_payload s arr n pl.
Lemma transport_decoded_spans {F}(s t:state 64 F)pl hp next:
decoded_tx_spans s pl hp ->w2n hp<=w2n next ->
(forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->decoded_tx_spans t pl next.
Proof.
intros(Room & arr & n & P & L & Bound & After & Size & V) Grow W;split;[lia|exists arr,n].
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[lia|]]]]].
intros j J;destruct(V j J)as(ptr & len & A & B & Good);exists ptr,len;specialize(After ltac:(lia));unfold tx_length_cell in *.
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);exact(conj A(conj B Good)).
Qed.
Definition decoded_span_result {F}(t:state 64 F)pl out:=exists top,heap_ptr_at t top /\w2n top<=w2n heap_limit /\out=ValWord pl /\decoded_tx_spans t pl top.
Theorem checked_span_tail_result {F}(start s t:state 64 F) hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached QG.entry_call start payload_checked_tail s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->
has_word s(strlit "o_extra")extra ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->has_word s(strlit "o_bal")bal ->
has_word s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
evaluate(payload_checked_tail,s)=(Some(panSem.Return out),t) ->decoded_span_result t pl out.
Proof.
intros Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E.
destruct(returning_sequence checked_extra_guard _ _ _ _ eq_refl E) as(u & Check & Stores).
destruct(passed_ssz_guard_state s u _ (n2w 51)(proj1 M) Check) as(_ & ->).
destruct(return_after_store _ _ _ _ _ _ Stores) as(b & Ptr & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(z & Count & Run).
destruct(store_keeps_bindings _ _ _ _ Ptr) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Count) as(Lz & Gz).
assert(T:forall k w,has_word s k w ->has_word z k w) by(intros k w;unfold has_word;rewrite Lz,Lb;auto).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(stored_word b z _ _ _ _ (increment_eval b _ _ (n2w 24) Pb) V Count) as(_ & Written & _).
assert(R:reached QG.entry_call start payload_split_binding z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
destruct(returned_split_spans z t pl hp base lo wd bal len out (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(unfold heap_ptr_at;rewrite Gz,Gb;exact H) Hi Room Low ltac:(lia) (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L) C ltac:(lia) Run)as(Out & arr & n & top & Pa & Nn & Bound & Where & Ht & Span & Values).
assert(Grow:w2n hp<=w2n top).
{ pose proof(split_payload_floor (w2n hp) z t _ (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(exists hp;split;[unfold heap_ptr_at;rewrite Gz,Gb;exact H|lia]) Run Logic.I)as(fin & Hf & FitF).
unfold heap_ptr_at in Ht;rewrite Ht in Hf;injection Hf as <-;lia. }
exists top;split;[exact Ht|split;[lia|split;[exact Out|split;[lia|exists arr,n]]]].
split;[exact Pa|split;[exact Nn|split;[exact Bound|split;[intros Pos;rewrite Where by exact Pos;lia|split;[lia|]]]]].
assert(Start:w2n(base+lo)%w=w2n base+w2n lo)by(rewrite <-(n2w_w2n lo)at 1;apply frame_slot_offset;pose proof(w2n_lt pl);lia).
intros j J;destruct(transaction_span_end t arr (base+lo)%w (w2n wd-w2n lo)n j pl Values J ltac:(rewrite Start;lia))as(ptr & bytes & PtrCell & LenCell & Bounds).
exists ptr,bytes;split;[exact PtrCell|split;[exact LenCell|]];rewrite Start in Bounds;lia.
Qed.
End QaDb.

Module QaY3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgZ QaI Qcy QaC Qba QaM Qhf Qaj Q7T QaVh.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QaBB QQO Qa3Y QaYX.
Import QaT Qau Qco.
Import QaEg QaDa Qgu QawB Q3d.
Import Q6t Qboo QaJb QJ Qaa.
Import QblK QaA Qbp Qgt Qag QQ.
Import QbxP QbxQ Qad Qae Qatq QSb QiY QaXA QG.
Import lemmas.
Import QeV Qap QbxR QcLB Qd5 QfA.
Import QaDb.
Definition payload_value_rows (mem:word 64->word_lab 64) arr hp n:=forall j,j<n ->exists ptr len,
mem(arr+n2w(16*j))%w=Word ptr /\mem(tx_length_cell arr j)=Word len /\QeA.indexed_value_range hp ptr len.
Record payload_row_evidence (mem:word 64->word_lab 64) arr hp n (pl:word 64) : Prop := {
payload_row_values :> payload_value_rows mem arr hp n;
payload_row_bounds : forall j,j<n ->exists ptr len,mem(arr+n2w(16*j))%w=Word ptr /\mem(tx_length_cell arr j)=Word len /\w2n sponge_frontier<=w2n ptr /\w2n ptr+w2n len+8<=w2n pl
}.
Definition decoded_tx_descriptors {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\payload_row_evidence (memory s) arr hp n pl.
Lemma transport_decoded_descriptors {F}(s t:state 64 F)pl hp next:
decoded_tx_descriptors s pl hp ->w2n hp<=w2n next ->
(forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->decoded_tx_descriptors t pl next.
Proof.
intros(Room & arr & n & P & L & Bound & After & Size & V) Grow W;split;[lia|exists arr,n].
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[lia|]]]]].
destruct V as[V Ranges];constructor.
2:{ intros j J;destruct(Ranges j J)as(ptr & len & A & B & Good);exists ptr,len;specialize(After ltac:(lia));unfold tx_length_cell in *;rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);auto. }
intros j J;destruct(V j J)as(ptr & len & A & B & Good);exists ptr,len;specialize(After ltac:(lia));unfold tx_length_cell in *.
rewrite !W by(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia);exact(conj A(conj B(indexed_values_raise hp next ptr len Grow Good))).
Qed.
Definition decoded_descriptor_result {F}(t:state 64 F)pl out:=exists top,heap_ptr_at t top /\w2n top<=w2n heap_limit /\out=ValWord pl /\decoded_tx_descriptors t pl top.
Theorem checked_descriptor_tail_result {F}(start s t:state 64 F) hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached QG.entry_call start payload_checked_tail s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->
has_word s(strlit "o_extra")extra ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->has_word s(strlit "o_bal")bal ->
has_word s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
evaluate(payload_checked_tail,s)=(Some(panSem.Return out),t) ->decoded_descriptor_result t pl out.
Proof.
intros Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E.
destruct(returning_sequence checked_extra_guard _ _ _ _ eq_refl E) as(u & Check & Stores).
destruct(passed_ssz_guard_state s u _ (n2w 51)(proj1 M) Check) as(_ & ->).
destruct(return_after_store _ _ _ _ _ _ Stores) as(b & Ptr & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(z & Count & Run).
destruct(store_keeps_bindings _ _ _ _ Ptr) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Count) as(Lz & Gz).
assert(T:forall k w,has_word s k w ->has_word z k w) by(intros k w;unfold has_word;rewrite Lz,Lb;auto).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(stored_word b z _ _ _ _ (increment_eval b _ _ (n2w 24) Pb) V Count) as(_ & Written & _).
assert(R:reached QG.entry_call start payload_split_binding z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
destruct(returned_split_indexed_values z t pl hp base lo wd bal len out (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(unfold heap_ptr_at;rewrite Gz,Gb;exact H) Hi Room Low ltac:(lia) (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L) C ltac:(lia) Run)as(Out & arr & n & top & Pa & Nn & Bound & Where & Ht & Span & Values).
assert(Grow:w2n hp<=w2n top).
{ pose proof(split_payload_floor (w2n hp) z t _ (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) ltac:(exists hp;split;[unfold heap_ptr_at;rewrite Gz,Gb;exact H|lia]) Run Logic.I)as(fin & Hf & FitF).
unfold heap_ptr_at in Ht;rewrite Ht in Hf;injection Hf as <-;lia. }
exists top;split;[exact Ht|split;[lia|split;[exact Out|split;[lia|exists arr,n]]]].
split;[exact Pa|split;[exact Nn|split;[exact Bound|split;[intros Pos;rewrite Where by exact Pos;lia|split;[lia|]]]]].
constructor.
2:{ destruct(checked_span_tail_result start s t hp pl base extra lo wd bal len out Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E)as(top2 & H2 & _ & _ & _ & arr2 & n2 & P2 & N2 & B2 & _ & _ & Ranges).
rewrite Pa in P2;injection P2 as <-;rewrite Nn in N2;injection N2 as Eq;rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);subst n2;exact Ranges. }
intros j J;destruct(Values j J)as(ptr & vl & A0 & L0 & V0);exists ptr,vl;exact(conj A0(conj L0(indexed_values_raise hp top ptr vl Grow V0))).
Qed.
End QaY3.

Module Qdaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgZ QaI Qcy QaC Qba QaM Qhf Qaj Q7T QaVh.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QaBB QQO Qa3Y QaYX.
Import QaT Qau Qco.
Import QaEg QaDa Qgu QawB Q3d.
Import Q6t Qboo QaJb QJ Qaa.
Import QblK QaA Qbp Qgt Qag QQ.
Import QbxP QbxQ Qad Qae Qatq QSb QiY QaXA QG.
Import lemmas.
Import QbxR.
Import QbJ9 Qez.
Import QbUv QaY3 Qap.
Definition descriptor_stage_result keys(p:prog 64):=forall F(start s t:state 64 F) hp scratch pl base len out,
mapped start ->mapped s ->reached QG.entry_call start p s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "len")len ->
w2n len<=2^32 ->offset_locals_ready s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->decoded_descriptor_result t pl out.
Lemma descriptor_offsets_result:descriptor_stage_result payload_offset_names payload_offset_stage.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(ready_offset s payload_offset_names Vars) as Ready.
destruct(reached_payload_offsets start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u & R & Mu & Loc & Gl & A & B & C & D & Run).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
refine(checked_descriptor_tail_result start u t hp pl base (v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold heap_ptr_at;rewrite Gl;exact H) Hi Low Bound Room (T _ _ P)(T _ _ Base) _ _ _ _ (T _ _ L) A B (conj C D) Cap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma declare_descriptor_offset keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
descriptor_stage_result(key::keys)p ->descriptor_stage_result keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & V & Tail & ->);destruct(op_returns_word _ _ _ _ V) as(w & ->).
set(b:=set_var(strlit key)(ValWord w)s) in *.
assert(R:reached QG.entry_call start p b) by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:offset_locals_ready b(key::keys)).
{ intros nm [<-|K];[exists w;apply bind_same|];destruct(decide(key=nm)) as[->|Ne];[exists w;apply bind_same|].
destruct(Vars nm K) as(old & W);exists old;apply bind_other;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Low Bound Room Sc Fit
(bind_other _ _ _ _ _ Npl P)(bind_other _ _ _ _ _ Np Base)(bind_other _ _ _ _ _ Nlen L) Cap New Tail).
Qed.
Theorem bound_descriptor_offsets:descriptor_stage_result [] payload_offset_decls.
Proof.
do 4 (apply declare_descriptor_offset;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
apply(descriptor_offsets_result F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn [payload_offset_names List.In] in *;tauto.
Qed.
Lemma descriptor_setup_store a e p:descriptor_stage_result [] p ->descriptor_stage_result [](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap _ E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run);destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached QG.entry_call start p u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms (mapped_preserved _ _ _ _ Put M) R ltac:(unfold heap_ptr_at;rewrite Gl;exact H)
Hi Low Bound Room ltac:(rewrite Gl;exact Sc) Fit (T _ _ P)(T _ _ Base)(T _ _ L) Cap ltac:(intros k Bad;contradiction) Run).
Qed.
Lemma descriptor_record_setup:descriptor_stage_result [] payload_record_setup.
Proof. apply descriptor_setup_store,descriptor_setup_store,bound_descriptor_offsets. Qed.
Theorem installed_payload_descriptor_layout {F}(start s t:state 64 F) hp scratch base len out:
mapped start ->mapped s ->reached QG.entry_call start payload_body s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n base ->w2n base+w2n len+8<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(payload_body,s)=(Some(panSem.Return out),t) ->decoded_descriptor_result t hp out.
Proof.
intros Ms M Site H Hi Low Bound Sc Fit P L Cap E.
destruct(returning_sequence payload_entry_guard payload_alloc_stage _ _ _ eq_refl E) as(u & Guard & Alloc).
destruct(passed_ssz_guard_state s u _ (n2w 50)(proj1 M) Guard) as(_ & ->).
assert(R:reached QG.entry_call start payload_alloc_stage s) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s (strlit "alloc")[panLang.Const(n2w 136)] pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(returned_bind_has_clock _ _ _ _ _ _ _ _ Alloc). }
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 136) val (proj1 M) eq_refl Call) as(ptr & Hp & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s ptr) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
set(top:=heap_next hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start payload_record_setup b) by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s |+ (strlit "heap_ptr",ValWord top)) by exact Gl.
apply(descriptor_record_setup F start b last top scratch hp base len out Ms (mapped_preserved _ _ _ _ Call M) Rb);
[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact Bound|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
End Qdaw.

Module Qdax.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgZ QaI Qcy QaC Qba QaM Qhf Qaj Q7T QaVh.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QaBB QQO Qa3Y QaYX.
Import QaT Qau Qco.
Import QaEg QaDa Qgu QawB Q3d.
Import Q6t Qboo QaJb QJ Qaa.
Import QblK QaA Qbp Qgt Qag QQ.
Import QbxP QbxQ Qad Qae Qatq QSb QiY QaXA QG.
Import lemmas.
Import QbxR.
Import QbJ9 Qez.
Import QbUv QbUw Qadn QAw QbJY Qab QaW Qah ProtectedGlobal.
Import Qb0x Qdaw QaY3 Qap.
Theorem input_decodes_descriptor_payload {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached QG.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->w2n sponge_frontier<=w2n raw ->w2n raw+w2n n+8<=w2n pl ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists u last hp,reached QG.entry_call start input_fields u /\evaluate(input_fields,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\globals t=globals last /\heap_ptr_at u hp /\w2n hp<=w2n heap_limit /\has_word u(strlit "si")si /\
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl /\decoded_tx_descriptors u pl hp /\
(forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap Raw FitRaw A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(input_payload_lookup _ _ _ _ _ Look) as[-> ->].
assert(Before:w2n(before_payload pl)+32=w2n pl) by(apply before_payload_end;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(installed_payload_descriptor_layout start entry z pl scratch raw n val M Ms Visit H Hi Raw FitRaw Sc
ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap Call) as(hp & Hz & Bound & -> & Layout).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b) in * end.
assert(Sib:has_word inst(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
pose proof(increment_eval inst(strlit "si")si(n2w 0) Sib) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word inst u _ (loc "pl") si pl Dest (bind_same _ _ _) Put) as(_ & W & Rest).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) payload_body eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold heap_ptr_at;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold has_word;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(transport_decoded_descriptors z u pl hp hp Layout ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n) in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Import QaT Qad Qae QeV Qatq QbUw Qb0x Qadn QbJY Qbe4 Qbe3 QaN QbV QaUl QdS Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem returned_outer_descriptors {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached QG.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->w2n sponge_frontier<=w2n raw ->w2n raw+w2n n+8<=w2n pl ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\memory t si=panSem.Word pl /\decoded_tx_descriptors t pl fin.
Proof.
intros M Site Si H Sc Low Room Hi Cap Raw FitRaw A E.
destruct(input_decodes_descriptor_payload start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap Raw FitRaw A E)
as(u & last & hp & At & Run & Mem & Gl & Hu & Bound & Siu & Su & Word & Layout & _).
pose proof(path_mapped _ _ _ _ M At) as Mu.
assert(Floor:allocated_through(w2n hp)(globals last)).
{ exact(credit_check_sound _ (unrelated_heap_floor (w2n hp)) _ (decoder_heap_sound (w2n hp)) input_fields ltac:(vm_compute;reflexivity)
u last _ Mu ltac:(exists hp;split;[exact Hu|lia]) Run Logic.I). }
destruct Floor as(fin & Hfin & Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(input_fields_frame F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1 Layout) as PlRoom.
exists fin;split;[unfold heap_ptr_at;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(input_fields_return_value start u last si ret At Siu Run)|].
split;[rewrite Mem,Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(transport_decoded_descriptors u t pl hp fin Layout ltac:(lia)).
intros a Above Fit;rewrite Mem;apply Keep;[lia|exact Fit|right;lia].
Qed.
End Qdax.

Module Qday.
Import Qadn Q5J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9g Qag QaON Qabq QaOO QaL QgZ Qau QaT QaB.
Import Qat Q9h Qaag Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabp Q8d Q9f Qaf Qe6 Q4F QQO.
Import QbQ QSb.
Import QaQI Qa31 Qa1r QaNP QaSB Qa32 QaK8.
Import Qdax QaY3 QZ Qap.
Theorem stateless_input_descriptors {F}(start s t:state 64 F) scratch si p len (limit:word 64) ret:
mapped start ->reached QG.entry_call start stateless_decoder_body s ->heap_ptr_at s si ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n sponge_frontier<=w2n p ->w2n limit<=w2n si ->w2n si<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin.
Proof.
intros M Site H Sc Gap Low Lim Hi P L Fit Cap E.
destruct(outer_decoder_context start s t scratch p len si limit ret M Site Sc H P L Fit E)
as(u & R1 & E1 & G1 & P1 & L1 & Fit1).
destruct(outer_allocation_context start u t scratch (p+n2w 2)%w (len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G1;exact H) P1 L1 Gap Hi Fit1 E1)
as(a & t2 & wit & R2 & E2 & D2 & G2 & Pa & O & W & Fit2).
destruct(allocated_request_header start a t2 scratch (p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact H) Pa O W Gap Hi E2)
as(b & t3 & R3 & E3 & D3 & G3 & Room & Top & Sib & Np & NL).
destruct(payload_offset_context start b t3 si ((p+n2w 2)+n2w 16)%w (wit-n2w 16)%w ret R3 Sib Np NL E3)
as(o & t4 & lo & vh & rq & R4 & E4 & D4 & G4 & Sio & Npo & NLo & Lo & Vh & Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(checked_request_binding start o t4 scratch lo vh rq (wit-n2w 16)%w ret M R4 So
ltac:(pose proof(w2n_lt si);lia) Lo Vh Rq NLo E4) as(c & R5 & E5 & L5 & G5 & A & B & C).
assert(K:forall k w,has_word o k w ->has_word c k w) by(intros k w;unfold has_word;rewrite L5;auto).
set(pl:=heap_next si(n2w 96)) in *.
set(np:=((p+n2w 2)+n2w 16)%w)in *;set(raw:=(np+lo)%w);set(bytes:=(vh-lo)%w).
assert(Wnp:w2n np=w2n p+18).
{ unfold np;rewrite !frame_slot_offset;change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia. }
assert(Wraw:w2n raw=w2n np+w2n lo).
{ unfold raw;rewrite <-(n2w_w2n lo)at 1;apply frame_slot_offset;pose proof(w2n_lt limit);lia. }
assert(Wlen:w2n bytes=w2n vh-w2n lo)by(unfold bytes;rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(Args:extra.OPT_MMAP(eval c)payload_args=Some[ValWord raw;ValWord bytes]).
{ cbn [payload_args extra.OPT_MMAP loc eval];rewrite(K _ _ Npo),(K _ _ Lo),(K _ _ Vh);unfold raw,bytes;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(returned_outer_descriptors start c t4 si pl scratch raw bytes ret M R5 (K _ _ Sio)
ltac:(unfold heap_ptr_at;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity) ltac:(rewrite G5;exact So) Gap Room Top ltac:(lia) ltac:(lia) ltac:(lia) Args E5)as(fin & Hp & CapF & Out & Ptr & Layout).
pose proof(eq_trans D2(eq_trans D3 D4))as Final;assert(Mem:memory t=memory t4)by exact(f_equal fst Final).
exists fin;split;[unfold heap_ptr_at;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|split;[exact CapF|split;[exact Out|split;[rewrite Mem;exact Ptr|]]]].
apply(transport_decoded_descriptors t4 t pl fin fin Layout (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qday.

Module Qdaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9g Qag QaON Qabq QaOO QaL QgZ Qau QaT QaB.
Import Qat Q9h Qaag Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabp Q8d Q9f Qaf QZ Qe6 Q4F QQO.
Import QbQ QSb.
Import QaQI Qa31 Qa1r QaNP QaSB Qa32 QaK8.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qa6F Qahy QafD QlN Qabn Qagc QAw Qo7.
Import QaEi Qday QaY3 Qap.
Theorem host_blob_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached QG.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n sponge_frontier<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin.
Proof.
intros M R Hp Sc Low Frontier Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qo7.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_data _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(stateless_input_descriptors start en end_ scratch si base (n2w(LENGTH input)) si ret M EndR Hnew
(eq_trans Snew Sc) ltac:(lia) Frontier (N.le_refl _) Limit eq_refl eq_refl ltac:(unfold guest_input_length in Space;lia) ltac:(change(w2n heap_limit) with 2952790016 in Limit;lia) Run)
as(fin & HpFin & Bound & Out & Obj & Layout) end.
exists fin;split;[change(heap_ptr_at last fin);unfold heap_ptr_at;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
assert(W:memory last=memory end_)by exact(f_equal fst Mem).
split;[exact Bound|split;[exact Out|split;[change(memory last si=Word(heap_next si(n2w 96)));rewrite W;exact Obj|]]].
apply(transport_decoded_descriptors end_ last (heap_next si(n2w 96))fin fin Layout (N.le_refl _));intros;rewrite W;reflexivity.
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9g Qag QaON Qabq QaOO QaL QgZ Qau QaT QaB.
Import Qat Q9h Qaag Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabp Q8d Q9f Qaf QZ Qe6 Q4F QQO.
Import QbQ QSb.
Import QaQI Qa31 Qa1r QaNP QaSB Qa32 QaK8.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qa6F Qahy QafD QlN Qabn Qagc QAw Qo7.
Import QaEi QaiU QahS QahR QafR Qahx Qlk Qlx Qm1 Qnt.
Theorem guest_decoder_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached QG.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n sponge_frontier<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\(memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin).
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached QG.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(host_blob_descriptors input start a t base scratch ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) Gap Low Fit Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoded_descriptors input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached QG.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n sponge_frontier<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\has_word t(strlit "si")si /\(memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin).
Proof.
intros M Site Hp Sc Gap Low Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qo7.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(guest_decoder_descriptors input start en u base scratch rv M At Hp Sc Gap Low Fit Al O H Dom Run) as(fin & Hz & Bound & Eq & Layout);subst rv end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply bind_same|exact Layout].
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
End Qdaz.

Module Qb8r.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB7 QaW Qa1.
Import list.
Import QaM9 QJ Qah Qie Qay Qjr Qce Qcx Qnd QcB QaN QbR QcX Qan Qao ProtectedGlobal QbH QaL Qau.
Import extra.
Import Parameters.
Import QhY Qit Qkr QbV Qax Qp1 Qbc QG Qa1 Qlk Qao.
Import QcJ QxL Qap QbU.
Import QgU QtF Qjl Qnd.
Import QbBx.
Import QbON Qad3.
Example input_key_checks:
List.forallb(excluded_entry decode_mark before_database_calls)(functions guestAst)=true /\
List.forallb(excluded_entry decode_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_input_key {F} a b(s u:state 64 F)p:code s=guest_table ->excludes_site decode_mark before_database_calls a=true ->
decode_mark p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 input_key_checks) _ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem input_key_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->decode_mark p=true ->reached QG.entry_call start p u ->
exists out,w2n sponge_frontier<=w2n out /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ allocated_through(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_input_key first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_input_key sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_input_key sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_input_key mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_input_key mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(runtime_mpt_index d e hp (proj1 Md) Ptr Hi Mpt) as(out & HpOut & Stable).
destruct(Stable decode_mark (proj2 input_key_checks) p u T5 Mark) as(Val & Span).
destruct(ssz_initial_floor c d _ Mc (post_sponge_cursor entry a b c M0 Base Mem Sha Sponge) SSZ)as(cur & Cursor & Bound & _).
unfold heap_ptr_at in Cursor;rewrite Ptr in Cursor;injection Cursor as <-.
exists out;split;[lia|split;[|exact(conj Val Span)]].
unfold startup_mpt_state;cbn [List.fold_left];fold entry;rewrite Mem;cbn [snd];rewrite Sha;cbn [snd];rewrite Sponge;cbn [snd];rewrite SSZ;cbn [snd];rewrite Mpt;cbn [snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Mpt Md)) Safe T5));exact Val.
Qed.
End Qb8r.

Module Qbha.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9g Qag QaON Qabq QaOO QaL QgZ Qau QaT QaB.
Import Qat Q9h Qaag Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabp Q8d Q9f Qaf QZ Qe6 Q4F QQO.
Import QbQ QSb.
Import QaQI Qa31 Qa1r QaNP QaSB Qa32 QaK8.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahy QafD QlN Qabn Qagc QAw Qo7.
Import QaEi QaiU QahS QahR QafR Qahx Qlk Qlx Qm1 Qnt.
Import Qbdk Qamy Qajr QajS Qad3 Qaii Qahd Qak Qav QN1 Qxl QMu Qbc QasE Qata Qah QaW Qa0.
Local Opaque guestAst evaluate_decls.
Import Qdaz Qb8r QcJ QaY3 Qap.
Theorem installed_decoder_descriptors input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base key fin,heap_ptr_at s base /\FLOOKUP(globals(startup_mpt_state(set_clock k s0)))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n base /\heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in has_word t(strlit "si")si /\memory t si=Word(heap_next si(n2w 96)) /\decoded_tx_descriptors t (heap_next si(n2w 96)) fin.
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qav.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
destruct(input_key_workspace start s input_call M Base eq_refl At)as(key & Above & Startup & _ & high & Hp1 & Span).
unfold heap_ptr_at in Hp;rewrite Hp in Hp1;injection Hp1 as <-.
destruct(main_decoded_descriptors input start s t base scratch M At Hp Sc Low ltac:(lia) Fit Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D))Run)as(fin & Ht & Hcap & Si & Obj & Layout).
exists base,key,fin;cbn zeta;split;[exact Hp|split;[exact Startup|split;[exact Above|split;[lia|split;[exact Ht|split;[exact Hcap|exact(conj Si(conj Obj Layout))]]]]]].
Qed.
End Qbha.

Module QaWp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaN Qgu.
Import QYu QhO QjB.


Import QXl Qab.
Import QsU Q2W.
Import Q3k QZE QaG QbU QdD QeF QlG QTC Qhf.
Import Q1x Qa1 Qa0 Q0j Qgb.
Import QBm Qap.
Import Qng Qfj QZ QU QbQ.
Import asm.
Import Q3H QsB QaB QOA QTU.
Import QXZ.
Import QZH Qfn.
Import Q4E.
Import QTD Qy4 QIE Qo7.
Import QaA QcD.
Import Q6s.
Import Qc9.
Import Q6d Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q8c QtO.
Import Qgt Qbp Qcc Q6Z Q8s QjY.

Import Qgu QZ QcD.
Import Qd0 QSo QRb QRl.
Import QQg QcR.
Import QTE QaT.
Import Q6t QQO Qhf QgZ.
Import Q4F Q7T Q9q.
Import QaiF.
Import Q9f Qadn.
Import Q8d.
Import QaiT.
Import Q9h Q9g.
Import Qaag.
Import Qabp Q3d.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QSb QafD QlN Qabn Q46.
Import QanE Qabq Qagc QAw.
Import Qahy QahS QahR QafR.
Import QaiU Qahx Qlk Qlx Qm1 Qnt.
Import QapC Qajr QajS Qad3 Qaii Qahd Qak Qav QN1 Qxl QMu Qbc.
Import QBm.
Import Qbr Qex Qatp.
Example setup_excluded_callers:forallb(excluded_entry tail_marker outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition setup_crosses_decoder (q:prog 64):=forall F root(start s u:state 64 F) p,
mapped start ->reached root start q s ->reached q s p u ->tail_marker p=true ->
exists d c,reached root start input_call d /\evaluate(input_call,d)=(None,c) /\reached after_decode c p u.
Lemma setup_crosses_sequence a b:tail_marker(Seq a b)=false ->excludes_site tail_marker outside_array_callers a=true ->
setup_crosses_decoder b ->setup_crosses_decoder(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) X Tail);congruence.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma setup_crosses_declaration k sh e b:setup_crosses_decoder b ->setup_crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma setup_crosses_allocation k sh args b:tail_marker(DecCall k sh(strlit "alloc")args b)=false ->
setup_crosses_decoder b ->setup_crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At)) as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C En eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma setup_crosses_input:setup_crosses_decoder(Seq input_call after_decode).
Proof.
intros F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ setup_excluded_callers input_call _ p u (proj1(path_mapped _ _ _ _ M At)) eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_setup_crosses_decoder:setup_crosses_decoder(function_body guestFn_main).
Proof. repeat first[exact setup_crosses_input|apply setup_crosses_sequence;[reflexivity|reflexivity|]|apply setup_crosses_allocation;[reflexivity|]|apply setup_crosses_declaration]. Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaN Qgu.
Import QYu QhO QjB.


Import QXl Qab.
Import QsU Q2W.
Import Q3k QZE QaG QbU QdD QeF QlG QTC Qhf.
Import Q1x Qa1 Qa0 Q0j Qgb.
Import QBm Qap.
Import Qng Qfj QZ QU QbQ.
Import asm.
Import Q3H QsB QaB QOA QTU.
Import QXZ.
Import QZH Qfn.
Import Q4E.
Import QTD Qy4 QIE Qo7.
Import QaA QcD.
Import Q6s.
Import Qc9.
Import Q6d Qci.
Import Q8c QtO.
Import Qgt Qbp Qcc Q6Z Q8s QjY.

Import Qgu QZ QcD.
Import Qd0 QSo QRb QRl.
Import QQg QcR.
Import QTE QaT.
Import Q6t QQO Qhf QgZ.
Import Q4F Q7T Q9q.
Import QaiF.
Import Q9f Qadn.
Import Q8d.
Import QaiT.
Import Q9h Q9g.
Import Qaag.
Import Qabp Q3d.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QSb QafD QlN Qabn Q46.
Import QanE Qabq Qagc QAw.
Import Qahy QahS QahR QafR.
Import QaiU Qahx Qlk Qlx Qm1 Qnt.
Import QapC Qajr QajS Qad3 Qaii Qahd Qak Qav QN1 Qxl QMu Qbc.
Import Qamy Qane Qex Qam2 QanF Qjr Qcl QgU QgY Qgg Qcx Qjl Qjs QbR.


Lemma setup_runs_payload_hash {F}(c u:state 64 F) p si low:
mapped c ->has_word c(strlit "si")si ->allocated_through low(globals c) ->
reached after_decode c p u ->tail_marker p=true ->
exists h t root,has_word h(strlit "si")si /\has_word h(strlit "root")root /\memory h=memory c /\
low<=w2n root /\heap_ptr_at h(heap_next root(n2w 32)) /\w2n root+32<=w2n(heap_next root(n2w 32)) /\
w2n(heap_next root(n2w 32))<=w2n heap_limit /\reached after_decode c payload_hash_call h /\
evaluate(payload_hash_call,h)=(None,t) /\reached verify_call t p u.
Proof.
intros M Si (root & Ptr & Low & Fit) Path Mark;pose proof(proj1 M) as C.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
unfold after_decode in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C En eq_refl) as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(excluded_reach _ _ setup_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & Tick) end.
injection Args as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as B S T;rewrite <- B,<- S in *|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 32) v C eq_refl Run) as(r & Hp & Room & Ceiling & -> & Mem & G) end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r)) in Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Fit);change(w2n root+32<=w2n(heap_next root(n2w 32))) in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st) in * end.
assert(Here:reached after_decode c hash_then_verify h) by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u) in Tail.
assert(Ch:code h=guest_table) by exact(path_code _ _ C _ _ Here).
destruct(reach_first _ _ _ _ Tail) as[(<- & _)|(q & v & Step & More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+ lazymatch type of More with reached ?body ?st _ _=>pose proof(excluded_reach _ _ setup_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+ exists h,v,root;split;[unfold h,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply bind_same|];split;[exact Mem|];split;[exact Low|];split.
* unfold h,heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
* split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QaWp.

Module Qbhb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBm Qay Qaa Qlk Qab Qo7 Qbc Qbq.
Import Qbr QaKs QaWp.
Definition setup_forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F) p si,code s=guest_table ->has_word s(strlit "si")si ->
reached q s p u ->tail_marker p=true ->
exists b,reached attempt_body b p u /\has_word b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Lemma setup_forwards_attempt_here:setup_forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma setup_forwards_decl k sh e q:k<>strlit "si" ->setup_forwards_attempt_input q ->setup_forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply bind_other;assumption) Tail Mark) end.
Qed.
Lemma setup_forwards_left q rest:tail_marker(Seq q rest)=false ->excludes_site tail_marker outside_array_callers rest=true ->
setup_forwards_attempt_input q ->setup_forwards_attempt_input(Seq q rest).
Proof.
intros Off Ex Next F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[congruence|].
assert(Cz:code z=guest_table) by(eapply child_code;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma setup_forwards_entry {F} f child sh (s u:state 64 F) si pc ls rt p:
FLOOKUP guest_table f=Some([(strlit "si",One)],(child,sh)) ->setup_forwards_attempt_input child ->
code s=guest_table ->has_word s(strlit "si")si ->QJ.entry_call s f [loc "si"] pc ls rt ->
reached pc(set_locals ls(dec_clock s))p u ->tail_marker p=true ->
exists b,reached attempt_body b p u /\has_word b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si (vs & Args & Look & _) Tail Mark;cbn [extra.OPT_MMAP loc eval] in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark) end.
Qed.
Lemma setup_forwards_handler dst tag key handler f child sh:
FLOOKUP guest_table f=Some([(strlit "si",One)],(child,sh)) ->setup_forwards_attempt_input child ->
excludes_site tail_marker outside_array_callers handler=true ->
setup_forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler)))) f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
assert(Cz:code z=guest_table) by(eapply child_code;eassumption).
inversion Edge;subst;[eapply setup_forwards_entry;eassumption|pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma setup_forwards_binding key sh f child rt q:
FLOOKUP guest_table f=Some([(strlit "si",One)],(child,rt)) ->setup_forwards_attempt_input child ->
tail_marker(DecCall key sh f [loc "si"]q)=false ->excludes_site tail_marker outside_array_callers q=true ->
setup_forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(x & z & Edge & Tail)];[congruence|].
assert(Cz:code z=guest_table) by(eapply child_code;eassumption).
inversion Edge;subst;[eapply setup_forwards_entry;eassumption|pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.

Lemma setup_forwards_attempt_l1:setup_forwards_attempt_input(function_body guestFn_attempt_l1).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_here|reflexivity].
Qed.
Lemma setup_forwards_attempt_l2:setup_forwards_attempt_input(function_body guestFn_attempt_l2).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l1|reflexivity].
Qed.
Lemma setup_forwards_attempt_l3:setup_forwards_attempt_input(function_body guestFn_attempt_l3).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l2|reflexivity].
Qed.
Lemma setup_forwards_attempt_l4:setup_forwards_attempt_input(function_body guestFn_attempt_l4).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l3|reflexivity].
Qed.
Lemma setup_forwards_attempt_l5:setup_forwards_attempt_input(function_body guestFn_attempt_l5).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l4|reflexivity].
Qed.
Lemma setup_forwards_attempt_l6:setup_forwards_attempt_input(function_body guestFn_attempt_l6).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l5|reflexivity].
Qed.
Lemma setup_forwards_attempt_l7:setup_forwards_attempt_input(function_body guestFn_attempt_l7).
Proof.
apply setup_forwards_decl;[discriminate|].
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l6|reflexivity].
Qed.
Lemma setup_forwards_verify_stateless_new_payload:setup_forwards_attempt_input(function_body guestFn_verify_stateless_new_payload).
Proof.
do 2 (apply setup_forwards_decl;[discriminate|]).
apply setup_forwards_left;[reflexivity|reflexivity|].
eapply setup_forwards_handler with (child:=function_body guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact setup_forwards_attempt_l7|reflexivity].
Qed.
Lemma setup_forwards_verify_call:setup_forwards_attempt_input verify_call.
Proof.
eapply setup_forwards_binding with(child:=function_body guestFn_verify_stateless_new_payload)(rt:=One);
[vm_compute;reflexivity|exact setup_forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End Qbhb.

Module Qcur.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q3d QaEg QaDa QQg QN QT QU Qba Qa0 QZ Qcy Qao Qbp Qag Qa1 QawB Qau.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_offset_check:prog 64:=discard "ssz_check_offsets"
[Var Global(strlit "ssz_offs");Const(n2w 3);Const(n2w 12);loc "wlen"].

Lemma checked_witness_offset_cells {F}(s t:state 64 F) scratch len:
code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "wlen")len ->
evaluate(witness_offset_check,s)=(None,t) ->
exists w1 w2,memory t scratch=panSem.Word(n2w 12) /\
memory t(scratch+n2w 8)%w=panSem.Word w1 /\
memory t(scratch+n2w 16)%w=panSem.Word w2 /\
12<=w2n w1 /\w2n w1<=w2n w2 /\w2n w2<=w2n len /\
locals t=locals s /\globals t=globals s.
Proof.
intros C Sc Len Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & pc & ls & rt & val & u & Args & Look & Call & _ & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite Sc,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ssz_check_offsets")=Some
([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;
[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(checked_first_ssz_offset entry u scratch (n2w 12)(n2w 3)val C
eq_refl eq_refl eq_refl ltac:(discriminate) Call)as First.
destruct(installed_ssz_offset_order entry u scratch (n2w 12)len 3 0 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(w0 & w1 & W0 & W1 & FirstOrder).
destruct(installed_ssz_offset_order entry u scratch (n2w 12)len 3 1 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(a & w2 & A & W2 & NextOrder).
destruct(installed_ssz_offset_range entry u scratch (n2w 12)len 3 2 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(b & B & Last).
change(memory s scratch=panSem.Word(n2w 12))in First.
change(memory s(scratch+n2w 0)%w=panSem.Word w0)in W0.
rewrite(proj1 WORD_ADD_0),First in W0;injection W0 as <-.
change(memory s(scratch+n2w 8)%w=panSem.Word w1)in W1.
change(memory s(scratch+n2w 8)%w=panSem.Word a)in A.
rewrite W1 in A;injection A as <-.
change(memory s(scratch+n2w 16)%w=panSem.Word w2)in W2.
change(memory s(scratch+n2w 16)%w=panSem.Word b)in B.
rewrite W2 in B;injection B as <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 4) offsets eq_refl entry u _ C Call)as Frame.
pose proof(f_equal fst Frame)as Mem;change(memory u=memory s)in Mem.
pose proof(f_equal snd Frame)as G;change(globals u=globals s)in G.
exists w1,w2;cbn [memory globals locals set_locals];rewrite Mem.
exact(conj First(conj W1(conj W2(conj FirstOrder(conj NextOrder(conj (proj2 Last)(conj eq_refl G))))))).
Qed.

Lemma witness_subrange (base width start stop:word 64) lo hi:
lo<=w2n base ->w2n base+w2n width<=hi ->hi<dimword 64 ->
w2n start<=w2n stop ->w2n stop<=w2n width ->
lo<=w2n(base+start)%w /\w2n(base+start)%w+w2n(stop-start)%w<=hi.
Proof.
intros L H Fit Order Bound.
assert(Sum:w2n(base+start)%w=w2n base+w2n start).
{ rewrite <-(n2w_w2n start)at 1;apply frame_slot_offset;lia. }
rewrite Sum,word_sub_w2n by(apply WORD_LS;exact Order);lia.
Qed.
End Qcur.

Module QcLE.
Import Base.
Import words.
Import extra.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qcur Qbe4 Qcp QN QT QU Qba Qa0 QZ Qcy Qa1 QawB QaT QaA Qci QY QbUm QaOM QQg Qat QJ.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_storage_binding:=match find_binding(strlit "st0")input_witness_fields with
|Some p=>p|None=>panLang.Skip end.

Definition witness_scratch_slot (off:N):exp 64:=
if off=?0 then Var Global(strlit "ssz_offs")
else Op asm.Add[Var Global(strlit "ssz_offs");Const(n2w off)].

Definition witness_offset_reads:prog 64:=
Dec(strlit "w0")One(panLang.Load One(witness_scratch_slot 0))
(Dec(strlit "w1")One(panLang.Load One(witness_scratch_slot 8))
(Dec(strlit "w2")One(panLang.Load One(witness_scratch_slot 16))witness_storage_binding)).

Definition witness_checked_tail:=Seq witness_offset_check witness_offset_reads.

Local Lemma loaded_witness_scratch_slot {F}(s:state 64 F) scratch off v w:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
memory s(scratch+n2w off)%w=panSem.Word w ->
eval s(panLang.Load One(witness_scratch_slot off))=Some v ->
v=ValWord w.
Proof.
intros Sc Cell Run.
assert(A:eval s(witness_scratch_slot off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold witness_scratch_slot;destruct(N.eqb_spec off 0) as[->|NZ].
- cbn [eval];rewrite Sc,(proj1 WORD_ADD_0);reflexivity.
- cbn [eval extra.OPT_MMAP];rewrite Sc.
change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(scalar_load_word _ _ _ Run)as(x & ->).
pose proof(read_cell_word _ _ _ _ A Run)as E;rewrite Cell in E;injection E as <-;reflexivity.
Qed.

Theorem returning_checked_witness_offsets {F}(s t:state 64 F) scratch len ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "wlen")len ->
evaluate(witness_checked_tail,s)=(Some(panSem.Return ret),t) ->
exists w1 w2 (entry final:state 64 F),
has_word entry(strlit "w0")(n2w 12) /\has_word entry(strlit "w1")w1 /\
has_word entry(strlit "w2")w2 /\12<=w2n w1 /\w2n w1<=w2n w2 /\w2n w2<=w2n len /\
(forall key w,key<>strlit "w0" ->key<>strlit "w1" ->key<>strlit "w2" ->
has_word s key w ->has_word entry key w) /\
globals entry=globals s /\code entry=guest_table /\
evaluate(witness_storage_binding,entry)=(Some(panSem.Return ret),final) /\
memory final=memory t /\globals final=globals t /\
(forall root start,reached root start witness_checked_tail s ->
reached root start witness_storage_binding entry).
Proof.
intros C Sc Len Run.
unfold witness_checked_tail in Run.
destruct(returning_sequence witness_offset_check _ _ _ _ eq_refl Run)as(u & Check & Read).
destruct(checked_witness_offset_cells s u scratch len C Sc Len Check)
as(w1 & w2 & Z & A & B & L & M & R & Local & G).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
unfold witness_offset_reads in Read.
destruct(returned_decl _ _ _ _ _ _ _ Read)as(v0 & u0 & V0 & Read0 & ->).
rewrite <-(proj1 WORD_ADD_0 scratch) in Z.
pose proof(loaded_witness_scratch_slot u scratch 0 v0 (n2w 12) Su Z V0)as ->.
set(enter0:=set_var(strlit "w0")(ValWord(n2w 12))u)in *.
destruct(returned_decl _ _ _ _ _ _ _ Read0)as(v1 & u1 & V1 & Read1 & ->).
pose proof(loaded_witness_scratch_slot enter0 scratch 8 v1 w1 Su A V1)as ->.
set(enter1:=set_var(strlit "w1")(ValWord w1)enter0)in *.
destruct(returned_decl _ _ _ _ _ _ _ Read1)as(v2 & last & V2 & Rest & ->).
pose proof(loaded_witness_scratch_slot enter1 scratch 16 v2 w2 Su B V2)as ->.
set(entry:=set_var(strlit "w2")(ValWord w2)enter1)in *.
exists w1,w2,entry,last.
split;[apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]|].
split;[apply bind_other;[discriminate|apply bind_same]|].
split;[apply bind_same|].
split;[exact L|split;[exact M|split;[exact R|]]].
split.
{ intros key w W0 W1 W2 Old;apply bind_other;[congruence|apply bind_other;[congruence|]].
apply bind_other;[congruence|unfold has_word;rewrite Local;exact Old]. }
split;[exact G|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C)|]].
split;[exact Rest|split;[reflexivity|split;[reflexivity|]]].
intros root start At.
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V2 eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V1 eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V0 eq_refl)].
eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Check)].
Qed.
End QcLE.

Module QdaA.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QcLE Qcur Qbe4 QaOM Q3d QbUm QaA QaLR QN QT QU Qba Qa0 QZ Qcy Qa1 QawB QaT QaM Qau QcR Qg7 Qgb QJ.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition scanned_witness_offsets := match input_witness_fields with
|Dec _ _ _ (Dec _ _ _ (Seq _ (Dec _ _ _ (Seq (While _ (Seq(Store _ (Op _ args))_))_))))=>args
|_=>[]end.

Local Lemma witness_fields_shape:input_witness_fields=
Dec(strlit "wp")One(Op Add[loc "p";loc "o_wit"])
(Dec(strlit "wlen")One(Op Sub[loc "len";loc "o_wit"])
(Seq(If(Cmp Lower(loc "wlen")(Const(n2w 12)))(discard "ssz_fail"[Const(n2w 82)])panLang.Skip)
(Dec(strlit "i")One(Const(n2w 0))(Seq(witness_scan scanned_witness_offsets)witness_checked_tail)))).
Proof. reflexivity. Qed.

Theorem returning_witness_storage_entry {F}(s t:state 64 F) (data bytes offset scratch hp:word 64) lo hi ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+24<=w2n hp ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<dimword 64 ->
w2n offset<=w2n bytes ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->
has_word s(strlit "o_wit")offset ->
evaluate(input_witness_fields,s)=(Some(panSem.Return ret),t) ->
exists wp wlen w1 w2 (entry final:state 64 F),
has_word entry(strlit "wp")wp /\has_word entry(strlit "wlen")wlen /\
has_word entry(strlit "w0")(n2w 12) /\has_word entry(strlit "w1")w1 /\
has_word entry(strlit "w2")w2 /\12<=w2n w1 /\w2n w1<=w2n w2 /\w2n w2<=w2n wlen /\
lo<=w2n wp /\w2n wp+w2n wlen<=hi /\
(forall key w,key<>strlit "wp" ->key<>strlit "wlen" ->key<>strlit "i" ->
key<>strlit "w0" ->key<>strlit "w1" ->key<>strlit "w2" ->
has_word s key w ->has_word entry key w) /\
globals entry=globals s /\code entry=guest_table /\
evaluate(witness_storage_binding,entry)=(Some(panSem.Return ret),final) /\
memory final=memory t /\globals final=globals t /\
(forall root start,reached root start input_witness_fields s ->
reached root start witness_storage_binding entry).
Proof.
intros C Sc Gap L R Fit Bound P Len Offset Run;rewrite witness_fields_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vp & up & VP & RP & ->).
pose proof VP as VPtr.
cbn [loc eval extra.OPT_MMAP]in VP;rewrite P,Offset in VP.
change(Some(ValWord(data+(offset+n2w 0))%w)=Some vp)in VP.
rewrite(proj1 WORD_ADD_0)in VP;injection VP as <-.
set(p_entry:=set_var(strlit "wp")(ValWord(data+offset)%w)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ RP)as(vl & ul & VL & RL & ->).
assert(P_Local:forall k w,k<>strlit "wp" ->has_word s k w ->has_word p_entry k w)
by(intros k w Different W;apply bind_other;[congruence|exact W]).
pose proof VL as VLen.
cbn [loc eval extra.OPT_MMAP]in VL.
rewrite(P_Local (strlit "len") bytes ltac:(discriminate) Len),
(P_Local (strlit "o_wit") offset ltac:(discriminate) Offset)in VL.
change(Some(ValWord(bytes-offset)%w)=Some vl)in VL;injection VL as <-.
set(l_entry:=set_var(strlit "wlen")(ValWord(bytes-offset)%w)p_entry)in *.
destruct(returning_sequence (If(Cmp Lower(loc "wlen")(Const(n2w 12)))
(discard "ssz_fail"[Const(n2w 82)])panLang.Skip) _ l_entry ul ret eq_refl RL)
as(checked & Guard & Scan).
pose proof Guard as Passed.
pose proof(normal_ssz_failure_guard l_entry checked _ _ C Guard)as Zero.
rewrite(if_zero _ _ _ _ Zero),evaluate_eqn in Guard;injection Guard as <-.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(v & whole & [= <-] & LoopTail & ->).
set(init:=set_var(strlit "i")(ValWord(n2w 0))l_entry)in *.
assert(No:@return_spec F (fun _=>False)(witness_scan scanned_witness_offsets)).
{ apply while_return_spec;intros x y w Bad.
exact(ordinary_or_raise_sound (scratch_row scanned_witness_offsets) eq_refl _ _ _ Bad). }
destruct(seq_return_after _ _ _ _ _ No LoopTail)as(checked & Loop & Tail).
destruct(scratch_scan_frame scanned_witness_offsets 3 scratch hp 0 init checked Sc
ltac:(apply bind_same) ltac:(lia) ltac:(lia) Gap Loop)as(_ & G).
assert(Frame:forall k w,k<>strlit "i" ->has_word l_entry k w ->has_word checked k w).
{ intros k w Ne W.
assert(Q:QaM.framed k(witness_scan scanned_witness_offsets)=true).
{ change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity. }
unfold has_word;rewrite(QaM.framed_sound k _ Q _ _ _ Loop Logic.I).
apply bind_other;[congruence|exact W]. }
assert(Wp:has_word checked(strlit "wp")(data+offset)%w)
by(apply Frame;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(Wl:has_word checked(strlit "wlen")(bytes-offset)%w)
by(apply Frame;[discriminate|apply bind_same]).
assert(ScG:FLOOKUP(globals checked)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
destruct(returning_checked_witness_offsets checked whole scratch (bytes-offset)%w ret
(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) ScG Wl Tail)
as(w1 & w2 & entry & final & W0 & W1 & W2 & E1 & E2 & E3 & Keeps & G' & C' & Site & Mem & GEnd & Reaches).
exists(data+offset)%w,(bytes-offset)%w,w1,w2,entry,final.
split;[apply Keeps;[discriminate|discriminate|discriminate|exact Wp]|].
split;[apply Keeps;[discriminate|discriminate|discriminate|exact Wl]|].
split;[exact W0|split;[exact W1|split;[exact W2|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
destruct(witness_subrange data bytes offset bytes lo hi L R Fit Bound (N.le_refl _))as(Left & Right).
split;[exact Left|split;[exact Right|]].
split.
{ intros k w WP WL I O0 O1 O2 W;apply Keeps;[exact O0|exact O1|exact O2|].
apply Frame;[exact I|apply bind_other;[congruence|exact(P_Local k w WP W)]]. }
split;[exact(eq_trans G' G)|split;[exact C'|split;[exact Site|split;[exact Mem|split;[exact GEnd|]]]]].
intros root start At;apply Reaches.
rewrite witness_fields_shape in At.
eapply reached_child;[|exact(seq_right_run _ _ _ _ Loop)].
eapply reached_child;[|exact(dec_run (strlit "i") One(Const(n2w 0))
(Seq(witness_scan scanned_witness_offsets)witness_checked_tail)l_entry(ValWord(n2w 0))eq_refl eq_refl)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Passed)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ VLen eq_refl)].
eapply reached_child;[exact At|exact(dec_run _ _ _ _ _ _ VPtr eq_refl)].
Qed.
End QdaA.

Module Qa2V.
Import Base.
Import words.
Import lemmas.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QU QY QaC QlS Qci QEB QT QN Qcv Qbn QJ Qao Qac.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition storage_root_body:=function_body guestFn_ws_storage_root_of.
Definition optional_account_body:=function_body guestFn_ws_get_account_optional.
Definition account_root_address:exp 64:=Op Add[Var Local(strlit "a");Const(n2w 40)].
Definition storage_root_tail:prog 64:=
Seq(If(Cmp Equal(Var Local(strlit "a"))(Const(n2w 1)))
(panLang.Return(Var Global(strlit "empty_trie_root"))) Skip)
(panLang.Return(panLang.Load One account_root_address)).

Local Example storage_root_binding:storage_root_body=
DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")]storage_root_tail.
Proof. reflexivity. Qed.

Local Lemma scalar_return_eval {F}(s t:state 64 F)e ret:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->eval s e=Some ret.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|];[destruct(_<=?_)|];intro E;try discriminate E;congruence.
Qed.

Lemma returning_storage_root_tail {F}(s t:state 64 F)a out:
has_word s(strlit "a")a ->
evaluate(storage_root_tail,s)=(Some(panSem.Return out),t) ->
memory t=memory s /\
(a=n2w 1 /\eval s(Var Global(strlit "empty_trie_root"))=Some out \/
a<>n2w 1 /\exists root,out=ValWord root /\gas_cell s a 40=panSem.Word root).
Proof.
intros Account E.
assert(G:eval s(Cmp Equal(Var Local(strlit "a"))(Const(n2w 1)))=
Some(ValWord(if bool_decide(a=n2w 1)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Account;reflexivity. }
unfold storage_root_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite G in E.
destruct(bool_decide(a=n2w 1))eqn:C;cbn[ValWord]in E.
- apply bool_decide_spec in C.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in E;cbn[negb]in E.
destruct(evaluate(panLang.Return(Var Global(strlit "empty_trie_root")),s))as[[r|]u]eqn:R.
+ rewrite E in R.
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ R))as Mem.
exact(conj Mem(or_introl(conj C(scalar_return_eval _ _ _ _ R)))).
+ rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval s(Var Global(strlit "empty_trie_root")));try destruct(_<=?_);discriminate R.
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite(evaluate_eqn Skip)in E.
pose proof(scalar_return_eval _ _ _ _ E)as Value.
destruct(scalar_load_word _ _ _ Value)as(root & ->).
destruct(loaded_value_address _ _ _ Value)as(addr & Addr & _ & Word).
assert(At:eval s account_root_address=Some(ValWord(a+n2w 40)%w)).
{ unfold account_root_address;cbn[eval extra.OPT_MMAP];rewrite Account.
change(Some(ValWord(a+(n2w 40+n2w 0))%w)=Some(ValWord(a+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite At in Addr;injection Addr as <-.
split;[exact(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ E))|right].
split;[intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence|].
exists root;exact(conj eq_refl Word).
Qed.

Local Transparent guest_table.
Local Example optional_account_lookup:
FLOOKUP guest_table(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(optional_account_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem returned_storage_root_from_account {F}(s t:state 64 F) out:
code s=guest_table ->
evaluate(storage_root_body,s)=(Some(panSem.Return out),t) ->
exists (entry done:state 64 F)a,
state_frame entry=state_frame s /\
evaluate(optional_account_body,entry)=(Some(panSem.Return(ValWord a)),done) /\
memory t=memory done /\
(a=n2w 1 /\FLOOKUP(globals done)(strlit "empty_trie_root")=Some out \/
a<>n2w 1 /\exists root,out=ValWord root /\gas_cell done a 40=panSem.Word root).
Proof.
intros C E;rewrite storage_root_binding in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)
as(args & body & ls & rt & val & done & last & Args & Look & Exec & Next & ->).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E Args Look Exec))as(a & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C optional_account_lookup Look)as ->.
set(in_tail:=set_var(strlit "a")(ValWord a)(set_locals(locals s)done))in Next.
assert(A:has_word in_tail(strlit "a")a)
by(unfold in_tail,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_storage_root_tail in_tail last a out A Next)as(Mem & Choice).
exists(set_locals ls(dec_clock s)),done,a;exact(conj eq_refl(conj Exec(conj Mem Choice))).
Qed.
End Qa2V.

Module Qa78.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa2V QrF Qsh Qab6 QEB Qat QU Qdj Qae Qao Qbn Qes QT QN Qac.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition witness_leaf_value present ptr len:panSem.v 64:=
panSem.RStruct[ValWord present;ValWord ptr;ValWord len].
Definition missing_account_guard:exp 64:=Cmp Equal(RField 0(Var Local(strlit "leaf")))(Const(n2w 0)).
Definition optional_account_tail:prog 64:=Seq(If missing_account_guard(panLang.Return(Const(n2w 1)))Skip)decode_bind.
Local Example optional_account_binding:optional_account_body=
DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[Var Local(strlit "addr")]optional_account_tail.
Proof. reflexivity. Qed.

Local Lemma account_leaf_binding_shape {F}(s t z:state 64 F) out args p ls rt rv:
evaluate(optional_account_body,s)=(Some(panSem.Return out),t) ->
OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->
lookup_code(code s)(strlit "ws_account_leaf")args=Some(p,(ls,rt)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
exists present ptr len,rv=witness_leaf_value present ptr len.
Proof.
intros Run Args Look Exec;rewrite optional_account_binding,evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Args,Look in Run;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Exec in Run.
destruct(_&&_)%bool eqn:Shape in Run;[|discriminate Run].
apply Bool.andb_true_iff in Shape as(Typed & _);apply bool_decide_spec in Typed.
destruct rv as[scalar|fields|tag fields];try discriminate Typed.
destruct fields as[|a[|b[|c[|d more]]]];try discriminate Typed.
cbn[shape_of]in Typed;injection Typed as X Y Z.
destruct(shaped_one a X)as(present & ->);destruct(shaped_one b Y)as(ptr & ->);destruct(shaped_one c Z)as(len & ->).
exists present,ptr,len;reflexivity.
Qed.

Local Lemma optional_guard_return {F}(s t:state 64 F) present ptr len out:
FLOOKUP(locals s)(strlit "leaf")=Some(witness_leaf_value present ptr len) ->
evaluate(optional_account_tail,s)=(Some(panSem.Return out),t) ->
present=n2w 0 /\out=ValWord(n2w 1) /\memory t=memory s \/
present<>n2w 0 /\evaluate(decode_bind,s)=(Some(panSem.Return out),t).
Proof.
intros Leaf E.
assert(G:eval s missing_account_guard=Some(ValWord(if bool_decide(present=n2w 0)then n2w 1 else n2w 0))).
{ unfold missing_account_guard;cbn[eval];rewrite Leaf;reflexivity. }
unfold optional_account_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite G in E;destruct(bool_decide(present=n2w 0))eqn:C;cbn[ValWord]in E.
- apply bool_decide_spec in C.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in E;cbn[negb]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;[|discriminate E].
injection E as <- <-;left;exact(conj C(conj eq_refl eq_refl)).
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite(evaluate_eqn Skip)in E.
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|exact E].
Qed.

Local Transparent guest_table.
Local Example account_leaf_lookup:FLOOKUP guest_table(strlit "ws_account_leaf")=
Some([(strlit "addr",One)],(leaf_heap_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem returned_optional_account_uses_leaf {F}(s t:state 64 F)out:
code s=guest_table ->
evaluate(optional_account_body,s)=(Some(panSem.Return out),t) ->
exists (entry done:state 64 F) present ptr len,
state_frame entry=state_frame s /\
evaluate(leaf_heap_body,entry)=(Some(panSem.Return(witness_leaf_value present ptr len)),done) /\
(present=n2w 0 /\out=ValWord(n2w 1) /\memory t=memory done \/
present<>n2w 0 /\exists (cut last:state 64 F),
FLOOKUP(locals cut)(strlit "leaf")=Some(witness_leaf_value present ptr len) /\
state_frame cut=state_frame done /\
evaluate(decode_bind,cut)=(Some(panSem.Return out),last) /\memory t=memory last).
Proof.
intros C E;pose proof E as Run;rewrite optional_account_binding in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)
as(args & body & ls & rt & val & done & last & Args & Look & Exec & Next & ->).
destruct(account_leaf_binding_shape s _ done out args body ls rt val Run Args Look Exec)as(present & ptr & len & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C account_leaf_lookup Look)as ->.
set(cut:=set_var(strlit "leaf")(witness_leaf_value present ptr len)(set_locals(locals s)done))in Next.
assert(L:FLOOKUP(locals cut)(strlit "leaf")=Some(witness_leaf_value present ptr len))
by(unfold cut;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(optional_guard_return cut last present ptr len out L Next)as[Missing|(Present & Rest)].
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;exact(conj eq_refl(conj Exec(or_introl Missing))).
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;split;[reflexivity|split;[exact Exec|right;split;[exact Present|]]].
exists cut,last;exact(conj L(conj eq_refl(conj Rest eq_refl))).
Qed.

Theorem returning_decode_bound_leaf {F}(s t:state 64 F) present ptr len out:
code s=guest_table ->
FLOOKUP(locals s)(strlit "leaf")=Some(witness_leaf_value present ptr len) ->
evaluate(decode_bind,s)=(Some(panSem.Return out),t) ->
exists (entry done:state 64 F) dst value,
out=ValWord dst /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst) /\
globals entry=globals s |+ (strlit "heap_ptr",ValWord(heap_next dst(n2w 56))) /\
memory entry=memory s /\code entry=guest_table /\memaddrs entry=memaddrs s /\
(w2n dst<=w2n heap_limit ->w2n dst+56<=w2n(heap_next dst(n2w 56))) /\
w2n(heap_next dst(n2w 56))<=w2n heap_limit /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\has_word entry account_output_key dst /\
evaluate(decoder_body,entry)=(Some(panSem.Return value),done) /\memory t=memory done.
Proof.
intros C Leaf Bind;unfold decode_bind in Bind.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)
as(args & body & ls & rt & val & after & last & Args & Look & Alloc & Next & ->).
change(Some[ValWord(n2w 56:word 64)]=Some args)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?u)=_=>set(allocate_entry:=u)in Alloc end.
destruct(heap_alloc_return allocate_entry after (n2w 56) val C eq_refl Alloc)as(dst & Hp & Room & Limit & -> & Mem & G).
set(at_call:=set_var(strlit "a")(ValWord dst)(set_locals(locals s)after))in Next.
assert(Ca:code at_call=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
assert(A:has_word at_call(strlit "a")dst)
by(unfold at_call,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(L:FLOOKUP(locals at_call)(strlit "leaf")=Some(witness_leaf_value present ptr len))
by(unfold at_call;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
unfold decode_seq,decode_call in Next.
destruct(call_then_return _ _ _ _ _ _ Next)
as(vals & dec & env & sh & value & done & Vals & Lookup & Run & Return).
unfold decode_args in Vals;cbn[extra.OPT_MMAP eval]in Vals;rewrite L,A in Vals;
change(Some[ValWord ptr;ValWord len;ValWord dst]=Some vals)in Vals;injection Vals as <-.
unfold lookup_code in Lookup;rewrite Ca,decoder_code in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
assert(Keep:has_word(set_locals(locals at_call)done)(strlit "a")dst)by exact A.
destruct(encoding_return _ _ (Var Local(strlit "a")) dst out Keep Return)as(-> & ->).
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u)in * end.
set(fields:=FEMPTY |+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len)
|+ (account_output_key,ValWord dst)).
assert(Env:locals entry=fields)by reflexivity.
assert(P:has_word entry(strlit "p")ptr)
by(unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:has_word entry(strlit "n")len)
by(unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(D:has_word entry account_output_key dst)
by(unfold has_word;rewrite Env;unfold fields;rewrite FLOOKUP_UPDATE;reflexivity).
assert(Domain:memaddrs entry=memaddrs s)
by exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
exists entry,done,dst,value.
exact(conj eq_refl (conj Hp (conj G (conj Mem (conj Ca (conj Domain (conj Room (conj Limit (conj P (conj N (conj D (conj Run eq_refl)))))))))))).
Qed.
End Qa78.

Module QaFv.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeA Qs4 QaG QlS Qci QaV Qa78 QT QN QU.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition trie_witness_span lo hi off (ptr len:word 64):Prop:=
off=160 /\len=n2w 0 \/lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Definition witness_value_slices (lo hi:N)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=trie_value_cells kinds live;
holds:=fun m=>forall n off,live n ->trie_value_offset(kinds n)=Some off ->
trie_witness_span lo hi off (theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' Keep H n off In At.
rewrite(Keep(n+n2w off)%w),(Keep(n+n2w(off+8))%w).
- exact(H n off In At).
- exists n,off;exact(conj In(conj At(or_intror eq_refl))).
- exists n,off;exact(conj In(conj At(or_introl eq_refl))).
Defined.

Definition trie_node_address off:exp 64:=Op Add[Var Local(strlit "node");Const(n2w off)].
Definition trie_node_read off:=panLang.Load One(trie_node_address off).
Definition trie_leaf_result:exp 64:=panLang.RStruct[Const(n2w 1);trie_node_read 48;trie_node_read 56].
Definition trie_branch_result:exp 64:=panLang.RStruct[Const(n2w 1);trie_node_read 160;Var Local(strlit "vl")].
Definition trie_miss_result:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].


Definition trie_walk_body:=function_body guestFn_trie_walk.




Local Lemma node_read_from_heap {F}(s:state 64 F) n off w:
has_word s(strlit "node")n ->
eval s(trie_node_read off)=Some(ValWord w) ->
memory s(n+n2w off)%w=panSem.Word w.
Proof.
intros LocalNode Read;destruct(loaded_value_address _ _ _ Read)as(addr & Value & _ & Word).
assert(A:eval s(trie_node_address off)=Some(ValWord(n+n2w off)%w)).
{ unfold trie_node_address;cbn[eval extra.OPT_MMAP];rewrite LocalNode.
change(Some(ValWord(n+(n2w off+n2w 0))%w)=Some(ValWord(n+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite A in Value;injection Value as <-;exact Word.
Qed.

Lemma trie_value_matches_heap {F}(s:state 64 F)lo hi kinds live n off ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live n ->trie_value_offset(kinds n)=Some off ->has_word s(strlit "node")n ->
eval s(trie_node_read off)=Some(ValWord ptr) ->
eval s(trie_node_read(off+8))=Some(ValWord len) ->
(off<>160 \/len<>n2w 0) ->
lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L At N Key Len Nonempty;pose proof(Own n off L At)as Span.
change(trie_witness_span lo hi off (theWord(memory s(n+n2w off)%w))
(theWord(memory s(n+n2w(off+8))%w)))in Span.
rewrite(node_read_from_heap s n off ptr N Key),(node_read_from_heap s n (off+8) len N Len)in Span.
cbn[theWord]in Span.
destruct Span as[(Bad & Zero)|Fit];[tauto|exact Fit].
Qed.

Lemma evaluated_trie_value {F}(s:state 64 F) x y present ptr len:
eval s(panLang.RStruct[Const(n2w 1);x;y])=Some(witness_leaf_value present ptr len) ->
present=n2w 1 /\eval s x=Some(ValWord ptr) /\eval s y=Some(ValWord len).
Proof.
intro E;cbn[eval extra.OPT_MMAP]in E.
destruct(eval s x)as[a|]eqn:X;[|discriminate E].
destruct(eval s y)as[b|]eqn:Y;[|discriminate E].
change(Some(panSem.RStruct[ValWord(n2w 1);a;b])=Some(witness_leaf_value present ptr len))in E.
injection E as Tag P N;subst;repeat split;reflexivity.
Qed.

Theorem returned_trie_leaf_value {F}(s:state 64 F)lo hi kinds live n present ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live n ->kinds n=leaf_block ->has_word s(strlit "node")n ->
eval s trie_leaf_result=Some(witness_leaf_value present ptr len) ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N Read.
destruct(evaluated_trie_value s (trie_node_read 48) (trie_node_read 56) present ptr len Read)
as(Tag & Ptr & Len).
assert(Offset:trie_value_offset(kinds n)=Some 48)by(rewrite Kind;reflexivity).
assert(Nonempty:48<>160 \/len<>n2w 0)by(left;discriminate).
split;[exact Tag|].
exact(trie_value_matches_heap s lo hi kinds live n 48 ptr len Own L Offset N Ptr Len Nonempty).
Qed.

Theorem returned_trie_branch_value {F}(s:state 64 F)lo hi kinds live n present ptr len:
holds(witness_value_slices lo hi kinds live)(memory s) ->
live n ->kinds n=branch_block ->has_word s(strlit "node")n ->
eval s(trie_node_read 168)=eval s(Var Local(strlit "vl")) ->len<>n2w 0 ->
eval s trie_branch_result=Some(witness_leaf_value present ptr len) ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N LenCell Nonzero Read.
destruct(evaluated_trie_value s (trie_node_read 160) (Var Local(strlit "vl")) present ptr len Read)
as(Tag & Ptr & Len).
assert(Offset:trie_value_offset(kinds n)=Some 160)by(rewrite Kind;reflexivity).
split;[exact Tag|].
exact(trie_value_matches_heap s lo hi kinds live n 160 ptr len Own L Offset N Ptr
(eq_trans LenCell Len) (or_intror Nonzero)).
Qed.
End QaFv.

Module Qb8s.
Import Base.
Import words.
Import extra.
Import panLang.
Import panSem panProps.
Import QJ Qbo Qaa.

Open Scope N_scope.
Local Opaque evaluate.

Fixpoint records_lexical_returns(p:prog 64):bool:=
match p with
| Seq x y|If _ x y=>records_lexical_returns x&&records_lexical_returns y
| While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>records_lexical_returns q
| Skip|Assign _ _ _|Store _ _|panLang.Return _|Call(Some(None,None)) _ _=>true
| _=>false
end.

Fixpoint lexical_returns(p:prog 64):list(exp 64):=
match p with
| Seq x y|If _ x y=>lexical_returns x++lexical_returns y
| While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>lexical_returns q
| panLang.Return e=>[e]
| _=>[]
end.

Theorem reaches_lexical_return {F}(p:prog 64)(s t:state 64 F)out:
records_lexical_returns p=true ->
evaluate(p,s)=(Some(panSem.Return out),t) ->
exists e current,List.In e(lexical_returns p) /\
reached p s (panLang.Return e) current /\eval current e=Some out.
Proof.
revert t out;change (forall t out,records_lexical_returns(fst(p,s))=true ->
evaluate(p,s)=(Some(panSem.Return out),t) ->
exists e current,List.In e(lexical_returns(fst(p,s))) /\
reached(fst(p,s))(snd(p,s))(panLang.Return e)current /\eval current e=Some out).
pattern(p,s);apply(well_founded_induction eval_lt_wf).
clear p s;intros[p s] IH t out Check Run;cbn[fst snd]in *.
assert(Desc:forall q en,child_run p s q en ->records_lexical_returns q=true ->
(forall e,List.In e(lexical_returns q) ->List.In e(lexical_returns p)) ->
forall last,evaluate(q,en)=(Some(panSem.Return out),last) ->
exists e current,List.In e(lexical_returns p) /\
reached p s (panLang.Return e) current /\eval current e=Some out).
{ intros q en Step C In last E.
destruct(IH(q,en)(child_decreases _ _ _ _ Step)last out C E)as(e & current & Member & At & Value).
exists e,current;split;[exact(In e Member)|split;[|exact Value]].
eapply reached_trans;[exact(reached_child _ _ _ _ _ _ (reached_root p s) Step)|exact At]. }
clear IH;destruct p;cbn[records_lexical_returns]in Check;try discriminate Check.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval s e)as[val|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate Run].
lazymatch type of Run with context[evaluate(p,?u)]=>set(entry:=u)in Run end.
destruct(evaluate(p,entry))as[r u]eqn:Tail;injection Run as Code _.
rewrite Code in Tail.
eapply Desc;[exact(dec_run _ _ _ _ _ _ V S)|exact Check|simpl;auto|exact Tail].
- destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e)as[[[w]| |]|],(eval s e0)as[value|];try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- apply Bool.andb_true_iff in Check as[A B].
destruct(evaluate(p1,s))as[[code|]u]eqn:L.
+ injection Run as Code _;rewrite Code in L.
eapply Desc;[exact(seq_left_run p1 p2 s)|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact L].
+ eapply Desc;[exact(seq_right_run _ _ _ _ L)|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- apply Bool.andb_true_iff in Check as[A B].
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run e p1 p2 s w V)as Step.
destruct(negb _).
+ eapply Desc;[exact Step|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact Run].
+ eapply Desc;[exact Step|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
destruct(negb _)eqn:Z;[|discriminate Run].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
destruct(evaluate(p,dec_clock s))as[[code|]u]eqn:B.
+ destruct code;try discriminate Run.
* eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
* injection Run as <- _.
eapply Desc;[exact(while_body_run _ _ _ _ V Nz Clock)|exact Check|simpl;auto|exact B].
+ eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
- destruct o as[[[dest|][handler|]]|];try discriminate Check.
destruct(OPT_MMAP _ _);[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|];[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u];[destruct code|];try discriminate Run.
destruct(negb _)in Run;discriminate Run.
- destruct(OPT_MMAP _ _)as[args|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u]eqn:B;[destruct code|];try discriminate Run.
destruct(_&&_)%bool eqn:S;[|discriminate Run].
apply Bool.andb_true_iff in S as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(p,_))as[o next]eqn:Tail;injection Run as -> _.
eapply Desc;[eapply continuation_run;[exists args;eauto|exact B|exact X|exact Y]|exact Check|simpl;auto|exact Tail].
- destruct(eval s e)as[val|]eqn:E;[|discriminate Run].
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-.
exists e,s;split;[simpl;auto|split;[apply reached_root|exact E]].
Qed.
End Qb8s.

Module QaSF.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qat Qnt Qqp QlS QaFv Qa78 QqN QCn Qac.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition bounded_witness_rows {F}(s:state 64 F) arr (count lo hi:N):Prop:=
forall i,i<count ->exists ptr len,descriptor s arr(n2w i)ptr len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Definition witness_database_rows {F}(s:state 64 F) db arr count lo hi :=
outer_values s db (fun row=>exists i,i<count /\row=slice_address arr(n2w i)) /\
bounded_witness_rows s arr count lo hi.

Local Lemma return_expression_value {F}(s t:state 64 F)e out:
evaluate(panLang.Return e,s)=(Some(panSem.Return out),t) ->eval s e=Some out.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|]eqn:E;[|discriminate].
destruct(_<=?_);[intros [= <- _];reflexivity|discriminate].
Qed.

Local Example database_get_decl:
FLOOKUP guest_table(strlit "htab_get")=
Some([(strlit "t",One);(strlit "key",One)],
(function_body guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_witness_database_hit {F}(s t:state 64 F) db hash arr count lo hi ptr len:
code s=guest_table ->has_word s(strlit "db")db ->has_word s(strlit "hash")hash ->
witness_database_rows s db arr count lo hi ->
evaluate(function_body guestFn_nodedb_lookup,s)=
(Some(panSem.Return(witness_leaf_value(n2w 1)ptr len)),t) ->
exists i,i<count /\descriptor s arr (n2w i) ptr len /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C DB Hash [Values Rows] Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & result & found & final & Args & Code & Get & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite DB,Hash in Args;injection Args as <-.
unfold lookup_code in Code;rewrite C,database_get_decl in Code.
destruct(_ && _)%bool;[injection Code as <- <- <-|discriminate Code].
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(get_return_frame entry found result C Get)as Frame.
destruct(lookup_return_value entry found result Get)
as[Miss|(at_hit & value & _ & _ & Hit)].
{ subst result.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail.
rewrite FLOOKUP_UPDATE in Tail.
change(evaluate(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]),
set_var(strlit "r")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals s)found))=
(Some(panSem.Return(witness_leaf_value(n2w 1)ptr len)),final))in Tail.
pose proof(return_expression_value _ _ _ _ Tail)as Read;discriminate Read. }
subst result.
apply return_path_split in Tail;[|reflexivity];destruct Tail as[NoneFound|Yes].
{ pose proof(return_expression_value _ _ _ _ NoneFound)as Read;discriminate Read. }
lazymatch type of Yes with evaluate(_,?st)=_=>set(current:=st) in * end.
pose proof(return_expression_value _ _ _ _ Yes)as Read.
destruct(evaluated_trie_value current _ _ _ _ _ Read)as(_ & P & N).
destruct(loaded_value_address _ _ _ P)as(row & Address & _ & WordP).
assert(Binding:FLOOKUP(locals current)(strlit "r")=
Some(panSem.RStruct[ValWord(n2w 1);value]))by
(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in Address;rewrite Binding in Address;injection Address as Pointer;subst value.
destruct(loaded_value_address _ _ _ N)as(pos & AddrN & _ & WordN).
cbn[eval extra.OPT_MMAP]in AddrN;rewrite Binding in AddrN.
change(Some(ValWord(row+(n2w 8+n2w 0))%w)=Some(ValWord pos))in AddrN.
rewrite(proj1 WORD_ADD_0)in AddrN;injection AddrN as LenCell;subst pos.
assert(Own:outer_values entry db(fun address=>exists i,i<count /\address=slice_address arr(n2w i)))by exact Values.
destruct(outer_hit_owned entry found db hash row _ C eq_refl eq_refl Own Get)as(i & I & ->).
destruct(Rows i I)as(p0 & n0 & [P0 N0] & Low & High).
change(memory(state_frame found)(slice_address arr(n2w i))=panSem.Word ptr)in WordP.
change(memory(state_frame found)(slice_address arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
rewrite Frame in WordP,WordN.
change(memory s(slice_address arr(n2w i))=panSem.Word ptr)in WordP.
change(memory s(slice_address arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
change(memory s(slice_address arr(n2w i))=panSem.Word p0)in P0.
change(memory s(slice_address arr(n2w i)+n2w 8)%w=panSem.Word n0)in N0.
rewrite WordP in P0;rewrite WordN in N0;injection P0 as <-;injection N0 as <-.
exists i;repeat split;assumption.
Qed.

Import Qb8s.
Local Definition database_miss:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition database_hit:exp 64:=panLang.RStruct[Const(n2w 1);
panLang.Load One(RField 1(Var Local(strlit "r")));
panLang.Load One(Op asm.Add[RField 1(Var Local(strlit "r"));Const(n2w 8)])].

Lemma witness_database_result_shape {F}(s t:state 64 F) out:
evaluate(function_body guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->
out=witness_leaf_value(n2w 0)(n2w 0)(n2w 0) \/
exists p n,out=panSem.RStruct[ValWord(n2w 1);p;n].
Proof.
intro Run.
destruct(reaches_lexical_return (function_body guestFn_nodedb_lookup) s t out eq_refl Run)
as(e & entry & In & _ & Value).
change(List.In e[database_miss;database_hit])in In.
destruct In as[<-|[<-|[]]].
- left;injection Value as <-;reflexivity.
- right;unfold database_hit in Value.
lazymatch type of Value with eval _ (panLang.RStruct[_;?p;?n])=_=>
remember p as ptr_expr in Value;remember n as len_expr in Value end.
cbn[eval extra.OPT_MMAP]in Value.
destruct(eval entry ptr_expr)as[p|],(eval entry len_expr)as[n|];try discriminate Value.
exists p,n;injection Value as <-;reflexivity.
Qed.
End QaSF.

Module QcLF.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaSF Qqp QZ.

Open Scope N_scope.

Local Lemma descriptor_cells_before_slot {F}(s t:state 64 F) arr count lo hi slot:
w2n arr+16*count<=w2n slot ->
bounded_witness_rows s arr count lo hi ->
(forall a,a<>slot ->memory t a=memory s a) ->
bounded_witness_rows t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
unfold descriptor in *;rewrite !Keep;[exact Cell| |].
- intro E;apply(f_equal w2n)in E.
rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset in E by(pose proof(w2n_lt slot);lia);lia.
- intro E;apply(f_equal w2n)in E.
rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset in E by(pose proof(w2n_lt slot);lia);lia.
Qed.

Lemma ssz_pointer_store_keeps_rows {F}(s t:state 64 F) arr i lo hi:
w2n arr+16*(i+1)<=dimword 64 ->
bounded_witness_rows s arr i lo hi ->
(forall a,a<>slice_address arr(n2w i) ->memory t a=memory s a) ->
bounded_witness_rows t arr i lo hi.
Proof.
intros Fit Rows Keep;apply(descriptor_cells_before_slot s t arr i lo hi (slice_address arr(n2w i)));
[|exact Rows|exact Keep].
rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset by lia;lia.
Qed.

Theorem ssz_close_witness_row {F}(s t:state 64 F) arr p i begin finish lo hi:
w2n arr+16*(i+1)<=dimword 64 ->hi<dimword 64 ->
lo<=w2n p ->begin<=finish ->w2n p+finish<=hi ->
bounded_witness_rows s arr i lo hi ->
memory s(slice_address arr(n2w i))=panSem.Word(p+n2w begin)%w ->
memory t(slice_address arr(n2w i)+n2w 8)%w=panSem.Word(n2w(finish-begin)) ->
(forall a,a<>(slice_address arr(n2w i)+n2w 8)%w ->memory t a=memory s a) ->
bounded_witness_rows t arr(i+1)lo hi.
Proof.
intros Fit Limit L Sorted R Rows Pending Length Keep.
assert(LengthAddress:w2n(slice_address arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by lia;lia. }
assert(Older:bounded_witness_rows t arr i lo hi)
by(apply(descriptor_cells_before_slot s t arr i lo hi (slice_address arr(n2w i)+n2w 8)%w);
[rewrite LengthAddress;lia|exact Rows|exact Keep]).
intros j J;destruct(N.eq_dec j i)as[->|Different];[|apply Older;lia].
exists(p+n2w begin)%w,(n2w(finish-begin));split.
- unfold descriptor;split;[rewrite Keep;[exact Pending|]|exact Length].
intro E;apply(f_equal w2n)in E;rewrite LengthAddress in E.
rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset in E by lia;lia.
- rewrite frame_slot_offset,w2n_n2w,N.mod_small by lia;lia.
Qed.

Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.

Import QU QaC QRb Qgu QQg Qbq6 Qcy.

Definition write_previous_length i finish:prog 64:=
Store(prior_length_address(strlit i))(Op asm.Sub[loc finish;loc "prev"]).




Theorem completing_ssz_descriptor {F}(s t:state 64 F) i_key finish_key arr i data previous limit lo hi:
0<i ->w2n arr+16*i<=dimword 64 ->hi<dimword 64 ->
lo<=w2n data ->w2n previous<=w2n limit ->w2n data+w2n limit<=hi ->
has_word s(strlit "arr")arr ->has_word s(strlit i_key)(n2w i) ->
has_word s(strlit finish_key)limit ->has_word s(strlit "prev")previous ->
bounded_witness_rows s arr(i-1)lo hi ->
memory s(slice_address arr(n2w(i-1)))=panSem.Word(data+previous)%w ->
evaluate(write_previous_length i_key finish_key,s)=(None,t) ->
bounded_witness_rows t arr i lo hi /\
forall a,a<>(slice_address arr(n2w(i-1))+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Positive Fit Limit L Sorted R A I Fin Prev Rows Pending Run.
assert(Addr:eval s(prior_length_address(strlit i_key))=
Some(ValWord(slice_address arr(n2w(i-1))+n2w 8)%w)).
{ rewrite(prior_length_eval s _ _ _ A I),(proj2(descriptor_offset arr(i-1)8)).
assert(Shift:i*16=(i-1)*16+16)by lia.
rewrite Shift,<-!word_add_n2w.
f_equal;f_equal;stack_removeProof.wring. }
assert(Val:eval s(Op asm.Sub[loc finish_key;loc "prev"])=
Some(ValWord(n2w(w2n limit-w2n previous)))).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite Fin,Prev.
change(Some(ValWord(limit-previous)%w)=Some(ValWord(n2w(w2n limit-w2n previous)))).
rewrite <-(n2w_w2n(limit-previous)%w)at 1;rewrite word_sub_w2n by(apply WORD_LS;exact Sorted);reflexivity. }
destruct(stored_word s t _ _ _ _ Addr Val Run)as(_ & Written & Keep).
split;[|exact Keep].
assert(Width:w2n arr+16*(i-1+1)<=dimword 64)by lia.
pose proof(ssz_close_witness_row s t arr data (i-1)(w2n previous)(w2n limit)lo hi
Width Limit L Sorted R Rows ltac:(rewrite n2w_w2n;exact Pending) Written Keep)as After.
replace(i-1+1)with i in After by lia;exact After.
Qed.

Theorem ssz_pointer_store {F}(s t:state 64 F) arr i data offset lo hi:
w2n arr+16*(i+1)<=dimword 64 ->
has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "p")data ->has_word s(strlit "o")offset ->
bounded_witness_rows s arr i lo hi ->
evaluate(put_split_pointer,s)=(None,t) ->
bounded_witness_rows t arr i lo hi /\
memory t(slice_address arr(n2w i))=panSem.Word(data+offset)%w.
Proof.
intros Fit A I P Off Rows Run.
assert(Addr:eval s(indexed_address(strlit "arr")(strlit "i")16)=
Some(ValWord(slice_address arr(n2w i))))by exact(indexed_eval _ _ _ _ _ _ A I).
assert(Val:eval s(Op asm.Add[loc "p";loc "o"])=Some(ValWord(data+offset)%w)).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite P,Off.
change(Some(ValWord(data+(offset+n2w 0))%w)=Some(ValWord(data+offset)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(stored_word s t _ _ _ _ Addr Val Run)as(_ & Ptr & Keep).
exact(conj(ssz_pointer_store_keeps_rows s t arr i lo hi Fit Rows Keep)Ptr).
Qed.
End QcLF.

Module QdaB.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import QQg QTE Q3d QcLF QaSF Qqp QN QT QU QaB Qba Qa0 QaC QbQ Q0X QZ QaI QaLR Qcy Qa1 QgZ Qd0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition ssz_offset_test:exp 64:=
Cmp asm.NotEqual(Const(n2w 0))
(Op asm.Or[Cmp asm.Lower(loc "o")(loc "first");Cmp asm.Lower(loc "len")(loc "o");
Cmp asm.Lower(loc "o")(loc "prev")]).

Local Lemma checked_ssz_row_offsets {F}(s t:state 64 F) first last next len:
code s=guest_table ->has_word s(strlit "first")first ->
has_word s(strlit "prev")last ->has_word s(strlit "o")next ->has_word s(strlit "len")len ->
evaluate(split_guard,s)=(None,t) ->
t=s /\w2n first<=w2n next /\w2n next<=w2n len /\w2n last<=w2n next.
Proof.
intros C Fst Prev Next Len Run.
change(evaluate(If ssz_offset_test(discard "ssz_fail"[Const(n2w 23)])panLang.Skip,s)=(None,t))in Run.
pose proof(normal_ssz_failure_guard s t _ _ C Run)as Guard.
rewrite(if_zero _ _ _ _ Guard),evaluate_eqn in Run;injection Run as <-.
split;[reflexivity|].
unfold ssz_offset_test,loc in Guard;cbn[eval extra.OPT_MMAP]in Guard;rewrite Fst,Prev,Next,Len in Guard.
cbn[ValWord asm.word_cmp]in Guard;rewrite !word_lo_w2n in Guard.
destruct(N.ltb_spec(w2n next)(w2n first)),(N.ltb_spec(w2n len)(w2n next)),
(N.ltb_spec(w2n next)(w2n last));try discriminate Guard;lia.
Qed.

Local Lemma ssz_previous_test {F}(s:state 64 F) i:
i<1073741824 ->has_word s(strlit "i")(n2w i) ->
eval s(Cmp asm.Less(Const(n2w 0))(loc "i"))=Some(ValWord(if 0<?i then n2w 1 else n2w 0)).
Proof.
intros Small I;cbn[loc eval];rewrite I;cbn[ValWord asm.word_cmp];rewrite word_lt_Zs.
unfold Zs;change(INT_MIN 64)with 9223372036854775808.
rewrite word_0_n2w,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|].
change((9223372036854775808<=?0)%N)with false.
assert(Same:((Z.of_N 0<?Z.of_N i)%Z)=(0<?i)%N).
{ destruct(Z.ltb_spec(Z.of_N 0)(Z.of_N i)),(N.ltb_spec 0 i);try lia;reflexivity. }
change (Some(ValWord(if (Z.of_N 0 <? Z.of_N i)%Z then (n2w 1:word 64) else n2w 0)) =
Some(ValWord(if (0 <? i)%N then (n2w 1:word 64) else n2w 0))).
rewrite Same;reflexivity.
Qed.

Definition partial_witness_rows {F}(s:state 64 F) arr data i previous lo hi:Prop:=
bounded_witness_rows s arr(i-1)lo hi /\
(i=0 \/memory s(slice_address arr(n2w(i-1)))=panSem.Word(data+previous)%w).

Theorem checked_ssz_row_iteration {F}(s t:state 64 F) arr data len first j previous lo hi:
code s=guest_table ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "i")(n2w j) ->
has_word s(strlit "prev")previous ->partial_witness_rows s arr data j previous lo hi ->
evaluate(split_row,s)=(None,t) ->
exists next,has_word t(strlit "i")(n2w(j+1)) /\has_word t(strlit "prev")next /\
w2n next<=w2n len /\partial_witness_rows t arr data (j+1)next lo hi.
Proof.
intros C Small Fit L R Limit A P Len First I Prev [Rows Pending] Run.
pose proof Run as Whole.
rewrite split_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & final & Value & Body & ->).
destruct(op_returns_word _ _ _ _ Value)as(next & ->).
set(entry:=set_var(strlit "o")(ValWord next)s)in *.
assert(LoadLocal:forall k w,k<>strlit "o" ->has_word s k w ->has_word entry k w)
by(intros k w Different W;apply bind_other;[congruence|exact W]).
assert(Ae:has_word entry(strlit "arr")arr)by(apply LoadLocal;[discriminate|exact A]).
assert(Pe:has_word entry(strlit "p")data)by(apply LoadLocal;[discriminate|exact P]).
assert(Ie:has_word entry(strlit "i")(n2w j))by(apply LoadLocal;[discriminate|exact I]).
assert(Oe:has_word entry(strlit "o")next)by apply bind_same.
destruct(seq_done _ _ _ _ Body)as(checked & Check & Tail).
destruct(checked_ssz_row_offsets entry checked first previous next len C
(LoadLocal (strlit "first") first ltac:(discriminate) First)
(LoadLocal (strlit "prev") previous ltac:(discriminate) Prev)Oe
(LoadLocal (strlit "len") len ltac:(discriminate) Len)Check)as(-> & Starts & Bounds & Increasing).
destruct(seq_done _ _ _ _ Tail)as(mid & Maybe & Rest).
assert(BeforePointer:bounded_witness_rows mid arr j lo hi /\locals mid=locals entry).
{ unfold if_previous in Maybe;rewrite(evaluate_eqn(If _ _ _))in Maybe;cbn[evaluate_body]in Maybe.
rewrite(ssz_previous_test _ _ Small Ie)in Maybe.
destruct(N.ltb_spec 0 j)as[Pos|Zero]in Maybe.
- change(evaluate(previous_length_store,entry)=(None,mid))in Maybe.
split.
+ apply(proj1(completing_ssz_descriptor entry mid "i" "o" arr j data previous next lo hi
Pos ltac:(lia) Limit L Increasing ltac:(lia) Ae Ie Oe
(LoadLocal (strlit "prev") previous ltac:(discriminate) Prev) Rows ltac:(destruct Pending;[lia|assumption]) Maybe)).
+ exact(proj1(store_keeps_bindings _ _ _ _ Maybe)).
- change(evaluate(panLang.Skip,entry)=(None,mid))in Maybe;rewrite evaluate_eqn in Maybe.
injection Maybe as <-;split;[intros i Earlier;lia|reflexivity]. }
destruct BeforePointer as(PreviousRows & Loc).
destruct(seq_done _ _ _ _ Rest)as(u & Put & Advance).
assert(Fixed:forall k w,has_word entry k w ->has_word mid k w)
by(intros k w W;unfold has_word;rewrite Loc;exact W).
destruct(ssz_pointer_store mid u arr j data next lo hi Fit (Fixed _ _ Ae)
(Fixed _ _ Ie)(Fixed _ _ Pe)(Fixed _ _ Oe)PreviousRows Put)as(Completed & Pointer).
destruct(seq_done _ _ _ _ Advance)as(moved & MovePrev & Bump).
destruct(assignment_state _ _ _ _ MovePrev)as(o & Read & ->).
cbn[loc eval]in Read;rewrite(proj1(store_keeps_bindings _ _ _ _ Put)),Loc,Oe in Read;injection Read as <-.
destruct(assignment_state _ _ _ _ Bump)as(idx & _ & ->).
exists next;split.
- pose proof(nested_stride_sound(strlit "i")split_row 1 eq_refl s _ I)as Step.
rewrite Whole,word_add_n2w in Step;exact Step.
- split.
+ apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]].
+ split;[exact Bounds|split;rewrite N.add_sub;[exact Completed|right;exact Pointer]].
Qed.
End QdaB.

Module QdaC.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QQg QTE Qbq6 QcLF QdaB QaSF Qqp QN QT QU Qba Qa0 QaC QaI Qaj QaT Qau QcR QaM Qcy.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma split_keeps_witness_inputs k:
List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->
QaM.framed k split_row=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.

Theorem checked_ssz_rows_loop {F}(s t:state 64 F) arr data len first n i prev lo hi:
code s=guest_table ->n<1073741824 ->i<=n ->w2n arr+16*n<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "prev")prev ->w2n prev<=w2n len ->
partial_witness_rows s arr data i prev lo hi ->
evaluate(While split_loop_test split_row,s)=(None,t) ->
exists last,has_word t(strlit "prev")last /\w2n last<=w2n len /\partial_witness_rows t arr data n last lo hi.
Proof.
intros C Small Le Fits L R Limit A P Len First Count I Prev PrevLen Rows Run.
revert C i Le A P Len First Count I prev Prev PrevLen Rows Run.
remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Code i Le Arr Data Len First Count I prev Prev PrevLen Rows Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(split_guard_value s i n I Count Le Small)in Run.
destruct(N.ltb_spec i n)as[More|Done]in Run.
2:{ injection Run as <-;assert(Same:i=n)by lia;subst i;exists prev;auto. }
cbn [ValWord negb] in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn [negb] in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[ret|]u]eqn:E in Run.
{ pose proof(byte_flow_sound split_row eq_refl _ _ _ E)as Flow.
destruct ret;try exact(ltac:(contradiction)).
all:discriminate Run. }
destruct(checked_ssz_row_iteration (dec_clock s)u arr data len first i prev lo hi Code
ltac:(lia)ltac:(lia) L R Limit Arr Data Len First I Prev Rows E)as(next & Ix & Previous & NextLen & Filled).
assert(Keep:forall k w,List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->
has_word s k w ->has_word u k w).
{ intros k w Member Old;unfold has_word;rewrite(QaM.framed_sound k split_row
(split_keeps_witness_inputs k Member)(dec_clock s)u None E Logic.I);exact Old. }
pose proof(panSem.evaluate_clock _ _ _ _ E)as Bound;change(clock u<=clock s-1)in Bound.
refine(IH (clock u)ltac:(lia)u eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ E)Code)
(i+1) _ _ _ _ _ _ Ix next Previous NextLen Filled Run).
- lia.
- exact(Keep (strlit "arr") arr ltac:(cbn;auto) Arr).
- exact(Keep (strlit "p") data ltac:(cbn;auto) Data).
- exact(Keep (strlit "len") len ltac:(cbn;auto) Len).
- exact(Keep (strlit "first") first ltac:(cbn;auto) First).
- exact(Keep (strlit "count") (n2w n) ltac:(cbn;auto 8) Count).
Qed.

Theorem returning_ssz_allocated_witness_rows {F}(s t:state 64 F) arr data len first n lo hi ret:
code s=guest_table ->0<n<1073741824 ->w2n arr+16*n<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n first<=w2n len ->
has_word s(strlit "arr")arr ->has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->
evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\bounded_witness_rows t arr n lo hi.
Proof.
intros C CountFit Fits L R Limit Range A P Len Fst Count Run.
rewrite split_after_reserve_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i & u & [= <-] & Body & ->).
set(init:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(value & z & V & Tail & ->).
assert(F0:has_word init(strlit "first")first)by(apply bind_other;[discriminate|exact Fst]).
cbn[loc eval]in V;rewrite F0 in V;injection V as <-.
set(entry:=set_var(strlit "prev")(ValWord first)init)in *.
destruct(Qau.seq_return_after (While split_loop_test split_row) _ _ _ _
(fun st fin r E=>byte_flow_sound (While split_loop_test split_row)eq_refl st fin(Some(panSem.Return r))E)
Tail)as(loop_end & Loop & Finish).
assert(Fixed:forall k w,k<>strlit "i" ->k<>strlit "prev" ->has_word s k w ->has_word entry k w).
{ intros k w I Prev W;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]. }
assert(Ae:has_word entry(strlit "arr")arr)by(apply Fixed;[discriminate|discriminate|exact A]).
assert(Le:has_word entry(strlit "len")len)by(apply Fixed;[discriminate|discriminate|exact Len]).
assert(Ce:has_word entry(strlit "count")(n2w n))by(apply Fixed;[discriminate|discriminate|exact Count]).
destruct(checked_ssz_rows_loop entry loop_end arr data len first n 0 first lo hi C
(proj2 CountFit)ltac:(lia)Fits L R Limit Ae
ltac:(apply Fixed;[discriminate|discriminate|exact P])Le
ltac:(apply Fixed;[discriminate|discriminate|exact Fst])Ce
ltac:(apply bind_other;[discriminate|apply bind_same])ltac:(apply bind_same) Range
ltac:(split;[intros j J;lia|auto])Loop)as(last_offset & Saved & Below & [Rows Pending]).
assert(AtEnd:forall key w, QaM.framed key (While split_loop_test split_row)=true ->
has_word entry key w ->has_word loop_end key w).
{ intros key w Checked Old;unfold has_word;rewrite(QaM.framed_sound key (While split_loop_test split_row)
Checked entry loop_end None Loop Logic.I);exact Old. }
assert(Az:has_word loop_end(strlit "arr")arr)by exact(AtEnd (strlit "arr") arr eq_refl Ae).
assert(Nz:has_word loop_end(strlit "count")(n2w n))by exact(AtEnd (strlit "count") (n2w n) eq_refl Ce).
destruct(return_after_store _ _ _ _ _ _ Finish)as(closed & Store & Exit).
destruct(completing_ssz_descriptor loop_end closed "count" "len" arr n data last_offset len lo hi
(proj1 CountFit)Fits Limit L Below R Az Nz (AtEnd (strlit "len") len eq_refl Le)Saved Rows
ltac:(destruct Pending;[lia|assumption])Store)as(AllRows & _).
destruct(store_keeps_bindings _ _ _ _ Store)as(Loc & _).
unfold split_result in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body eval extra.OPT_MMAP loc]in Exit.
rewrite Loc,Az,Nz in Exit;cbn [option.OPTION_BIND] in Exit.
destruct(_<=?_)in Exit;[injection Exit as <- <-|discriminate Exit].
exact(conj eq_refl AllRows).
Qed.
End QdaC.

Module QdaD.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import Ast.
Import panSem panProps.
Import QSo QctF QQg Q3d Qbq6 QdaC QRb QQ QaSF Qqp QN QT QU Qat Qba QaLR QaA Qnt Qcy Qa1 Qad Qae QaT.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma return_after_ssz_check {F}(s t:state 64 F) g error next ret:
code s=guest_table ->
evaluate(Seq(If g(discard "ssz_fail"[Const error])panLang.Skip)next,s)=
(Some(panSem.Return ret),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(next,s)=(Some(panSem.Return ret),t).
Proof.
intros C Run.
destruct(returning_sequence (If g(discard "ssz_fail"[Const error])panLang.Skip)next s t ret eq_refl Run)
as(u & Guard & Rest).
pose proof(normal_ssz_failure_guard s u g error C Guard)as No.
rewrite(if_zero _ _ _ _ No),evaluate_eqn in Guard;injection Guard as <-.
exact(conj No Rest).
Qed.

Local Definition first_offset_test:exp 64:=
Cmp asm.NotEqual(Const(n2w 0))
(Op asm.Or[Cmp asm.Equal(loc "first")(Const(n2w 0));
Cmp asm.NotEqual(Op asm.And[loc "first";Const(n2w 3)])(Const(n2w 0));
Cmp asm.Lower(loc "len")(loc "first")]).

Lemma checked_first_witness_offset {F}(s:state 64 F) first len:
has_word s(strlit "first")first ->has_word s(strlit "len")len ->
eval s first_offset_test=Some(ValWord(n2w 0)) ->
4<=w2n first /\w2n first<=w2n len.
Proof.
intros First Len Check.
unfold first_offset_test,loc in Check;cbn[eval extra.OPT_MMAP]in Check;rewrite First,Len in Check.
cbn[ValWord asm.word_cmp]in Check;rewrite word_lo_w2n in Check.
assert(MaskWord:(first && (n2w 3 && word_1comp(n2w 0)))%w=(first && n2w 3)%w).
{ apply(f_equal(fun x=>word_and first x));vm_compute;reflexivity. }
change(Some(ValWord(if negb(bool_decide((n2w 0:word 64)=
((if bool_decide(first=n2w 0)then n2w 1 else n2w 0) ||
((if negb(bool_decide((first && (n2w 3 && word_1comp(n2w 0)))%w=(n2w 0:word 64)))then n2w 1 else n2w 0) ||
((if w2n len<?w2n first then n2w 1 else n2w 0) || n2w 0)))%w))
then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Check.
rewrite MaskWord in Check.
destruct(bool_decide(first=n2w 0))eqn:Zero,
(bool_decide((first && n2w 3)%w=(n2w 0:word 64)))eqn:Aligned,
(N.ltb_spec(w2n len)(w2n first))as[Large|Fit];try discriminate Check.
assert(Nonzero:first<>n2w 0).
{ intro H;pose proof(proj2(bool_decide_spec _) H)as Eq;congruence. }
apply bool_decide_spec in Aligned.
assert(A:aligned 2 first).
{ apply aligned_bitwise_and;change((first && n2w 3)%w=n2w 0);exact Aligned. }
apply aligned_iff in A;change(w2n first mod 4=0)in A.
split;[|exact Fit].
destruct(N.lt_ge_cases(w2n first)4)as[H|H];[|exact H].
rewrite N.mod_small in A by exact H.
exfalso;apply Nonzero;exact(proj1(w2n_11 first(n2w 0)) A).
Qed.

Local Lemma witness_split_allocation {F}(s t:state 64 F) data len first n lo hi base ret:
mapped s ->heap_ptr_at s base ->8<=w2n base<=w2n heap_limit ->
0<n<1073741824 ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
w2n first<=w2n len ->
has_word s(strlit "p")data ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->
evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w n)] /\
bounded_witness_rows t base n lo hi /\below_split_array s t base.
Proof.
intros M Hp Base CountFit L R Limit FirstBound P Len First Count Run.
pose proof(split_allocation_prefix s t ret base n M Hp Base Count (proj2 CountFit) Run)as Keep.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & Args & Look & Call & Rest & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u _ val (proj1 M)
eq_refl Call)as(arr & H & Fit & Frontier & -> & Mem & G)end.
change(heap_ptr_at s arr) in H;unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
assert(Extent:w2n base+16*n<=dimword 64).
{ specialize(Fit(proj2 Base)).
change(w2n base+w2n((n2w n:word 64)*n2w 16)%w<=
w2n(heap_next base((n2w n:word 64)*n2w 16)%w))in Fit.
assert(Bytes:w2n((n2w n:word 64)*n2w 16)%w=16*n).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small by
(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Bytes in Fit.
pose proof(w2n_lt(heap_next base((n2w n:word 64)*n2w 16)%w));lia. }
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st) in Rest end.
assert(Context:forall key w,key<>strlit "arr" ->has_word s key w ->has_word entry key w).
{ intros key w Different W;apply bind_other;[congruence|exact W]. }
destruct(returning_ssz_allocated_witness_rows entry final base data len first n lo hi ret
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) CountFit Extent L R Limit FirstBound
(bind_same _ _ _)
(Context (strlit "p") data ltac:(discriminate) P)
(Context (strlit "len") len ltac:(discriminate) Len)
(Context (strlit "first") first ltac:(discriminate) First)
(Context (strlit "count") (n2w n) ltac:(discriminate) Count) Rest)as(Result & Rows).
exact(conj Result(conj Rows Keep)).
Qed.

Theorem returning_witness_split {F}(s t:state 64 F) data len lo hi base ret:
mapped s ->heap_ptr_at s base ->8<=w2n base<=w2n heap_limit ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
has_word s(strlit "p")data ->has_word s(strlit "len")len ->
evaluate(witness_split,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\
n<1073741824 /\bounded_witness_rows t arr n lo hi /\below_split_array s t base.
Proof.
intros M Hp Base L R Limit P Len Run.
change(evaluate(Seq (If(Cmp asm.Equal(loc "len")(Const(n2w 0)))
(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0)]))panLang.Skip)nonempty_witness,s)=
(Some(panSem.Return ret),t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn [evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn [evaluate_body eval loc]in Run.
rewrite Len in Run;cbn [ValWord asm.word_cmp]in Run.
destruct(bool_decide(len=n2w 0))eqn:Empty in Run.
{ cbn [ValWord negb] in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn [negb]in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn [evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND]in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists(n2w 0),0;split;[reflexivity|split;[lia|split;[intros i Below;lia|intros a _;reflexivity]]]. }
cbn [ValWord negb]in Run.
change(bool_decide((n2w 0:word 64)=n2w 0))with true in Run;cbn [negb]in Run.
rewrite(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq(If(Cmp asm.Lower(loc "len")(Const(n2w 4)))
(discard "ssz_fail"[Const(n2w 20)])panLang.Skip)offset_binding,s)=
(Some(panSem.Return ret),t))in Run.
destruct(return_after_ssz_check s t _ _ _ _ (proj1 M) Run)as(_ & Offset).
destruct(returned_decl (strlit "first") One offset_read offset_tail s t ret Offset)
as(raw & after_first & Raw & Body & ->).
destruct(installed_split_first F s raw Raw)as(first & -> & Width).
set(first_entry:=set_var(strlit "first")(ValWord first)s)in *.
change(evaluate(Seq(If first_offset_test(discard "ssz_fail"[Const(n2w 21)])panLang.Skip)
count_binding,first_entry)=(Some(panSem.Return ret),after_first))in Body.
destruct(return_after_ssz_check first_entry after_first _ _ _ _ (proj1 M) Body)as(Check & BindCount).
assert(LenFirst:has_word first_entry(strlit "len")len)by(apply bind_other;[discriminate|exact Len]).
destruct(checked_first_witness_offset first_entry first len (bind_same _ _ _) LenFirst Check)
as(FirstMin & FirstBound).
destruct(returned_decl (strlit "count") One count_read count_body first_entry after_first ret BindCount)
as(count & after_count & Read & Tail & ->).
cbn [count_read count_binding nonempty_witness witness_split function_body guestFn_ssz_split_var_list
panLang.body eval]in Read.
unfold first_entry in Read.
rewrite(bind_same s (strlit "first") first)in Read;injection Read as <-.
set(n:=w2n first/4)in *.
assert(CountFit:0<n<1073741824).
{ change(w2n first<4294967296) in Width;unfold n;lia. }
assert(CountWord:word_lsr first 2=n2w n).
{ apply w2n_11;rewrite w2n_lsr,w2n_n2w,N.mod_small by
(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
change(evaluate(count_body,set_var(strlit "count")(ValWord(word_lsr first 2))first_entry)=
(Some(panSem.Return ret),after_count))in Tail.
rewrite CountWord in Tail.
set(entry:=set_var(strlit "count")(ValWord(n2w n))first_entry)in *.
change(evaluate(Seq(If(Cmp asm.Lower(loc "lim")(loc "count"))
(discard "ssz_fail"[Const(n2w 22)])panLang.Skip)split_array_site,entry)=
(Some(panSem.Return ret),after_count))in Tail.
destruct(return_after_ssz_check entry after_count _ _ _ _ (proj1 M) Tail)as(_ & Alloc).
assert(Context:forall key w,key<>strlit "count" ->key<>strlit "first" ->
has_word s key w ->has_word entry key w).
{ intros key w Count First W;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]. }
destruct(witness_split_allocation entry after_count data len first n lo hi base ret
M Hp Base CountFit L R Limit FirstBound
(Context (strlit "p") data ltac:(discriminate) ltac:(discriminate) P)
(Context (strlit "len") len ltac:(discriminate) ltac:(discriminate) Len)
ltac:(apply bind_other;[discriminate|apply bind_same]) (bind_same _ _ _) Alloc)
as(Result & Rows & Keep).
exists base,n;exact(conj Result(conj (proj2 CountFit)(conj Rows Keep))).
Qed.
End QdaD.

Module QdaE.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdaD Qbl0 QaSF Qad QRb QctF QQ QN QT QU Qba Qat QaYX Qbp Qag QQg Qae Qcy QbOy QblJ QaN Qqp.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returning_witness_bytes_list {F}(s t:state 64 F) data len lim lo hi base ret:
mapped s ->heap_ptr_at s base ->8<=w2n base<=w2n heap_limit ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n len<=2^32 ->
has_word s(strlit "p")data ->has_word s(strlit "len")len ->has_word s(strlit "lim")lim ->
evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\
n<1073741824 /\bounded_witness_rows t arr n lo hi /\(0<n ->arr=base) /\
allocated_through(w2n arr+16*n)(globals t) /\below_split_array s t base.
Proof.
intros M Hp Base L R Limit Width P Len Lim Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One])(strlit "ssz_split_var_list")
[loc "p";loc "len";loc "lim"]bytes_validation,s)=(Some(panSem.Return ret),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & Args & Look & Call & Rest & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite P,Len,Lim in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(payload_split_lookup _ _ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Pe:has_word entry(strlit "p")data)
by(unfold has_word,entry;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Le:has_word entry(strlit "len")len)
by(unfold has_word,entry;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(returning_witness_split entry u data len lo hi base val M Hp Base L R Limit Pe Le Call)
as(arr & n & Result & Count & Rows & Keep).
lazymatch type of Rest with evaluate(_,?st)=_=>set(tail_entry:=st) in Rest end.
assert(Val:FLOOKUP(locals tail_entry)(strlit "r")=Some val)
by(unfold tail_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(bytes_validation_returns_split tail_entry final val ret Val Rest)as ->.
destruct(installed_split_lengths entry u base data len val M Hp (proj2 Base) Pe Le Width Call)
as(a & cnt & Answer & CntFit & _ & Origin & Allocated).
unfold split_answer in Answer;rewrite Result in Answer.
injection Answer as PtrEq CountEq;subst a.
rewrite !N.mod_small in CountEq by(change(dimword 64)with 18446744073709551616;lia).
subst cnt.
assert(C:code tail_entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3)
bytes_validation eq_refl tail_entry final _ C Rest)as Frame.
pose proof(f_equal fst Frame)as Mem;change(memory final=memory u)in Mem.
pose proof(f_equal snd Frame)as Global;change(globals final=globals u)in Global.
exists arr,n;split;[exact Result|split;[exact Count|split]].
- change(bounded_witness_rows final arr n lo hi);intros i Below.
destruct(Rows i Below)as(q & sz & Ptr & Size & Bounds).
exists q,sz;unfold descriptor;rewrite Mem;exact(conj Ptr(conj Size Bounds)).
- split;[exact Origin|split].
+ change(allocated_through(w2n arr+16*n)(globals final));rewrite Global;exact Allocated.
+ intros a Before;change(memory final a=memory s a);rewrite Mem;exact(Keep a Before).
Qed.
End QdaE.

Module QdaF.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcLE Qcur QdaE QaSF Qbe4 Qbe3 QAw QaVh QaUl QaW QaN QQ QG QJ Qad Qab QN QT QU Qba Qa0 QZ Qcy Qaj QaC QaI QbQ Qqp Qae QQg QdS QbV.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition witness_later_fields:=match witness_storage_binding with
|DecCall _ _ _ _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.

Local Definition witness_pair_store off index:prog 64:=
panLang.Store(increment(strlit "si")(n2w off))(RField index(loc "st0")).

Local Definition witness_storage_puts:prog 64:=
Seq(witness_pair_store 40 0)(Seq(witness_pair_store 48 1)witness_later_fields).

Local Definition witness_db_pointer:=Op Add[loc "wp";loc "w0"].
Local Definition witness_db_size:=Op Sub[loc "w1";loc "w0"].

Local Lemma witness_storage_shape:witness_storage_binding=
DecCall(strlit "st0")(Comb[One;One])(strlit "decode_bytes_list")
[witness_db_pointer;witness_db_size;Const(n2w 9223372036854775807);Const(n2w 1024)]
witness_storage_puts.
Proof. reflexivity. Qed.

Local Lemma witness_later_frame:input_tail_frame 56 [] witness_later_fields.
Proof. verify_input_tail. Qed.

Local Lemma storage_bytes_lookup (data len:word 64) pc ls rt:
lookup_code guest_table(strlit "decode_bytes_list")
[ValWord data;ValWord len;ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some(pc,(ls,rt)) ->
pc=function_body guestFn_decode_bytes_list /\
ls=(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len)
|+ (strlit "lim",ValWord(n2w 9223372036854775807)) |+ (strlit "maxb",ValWord(n2w 1024))).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_bytes_list")=Some
([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],
(function_body guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate].
Qed.

Local Lemma written_storage_fields {F}(s t:state 64 F) si arr n:
w2n si+96<dimword 64 ->has_word s(strlit "si")si ->
FLOOKUP(locals s)(strlit "st0")=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]) ->
evaluate(Seq(witness_pair_store 40 0)(witness_pair_store 48 1),s)=(None,t) ->
memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\
locals t=locals s /\globals t=globals s /\
(forall a,a<>(si+n2w 40)%w ->a<>(si+n2w 48)%w ->memory t a=memory s a).
Proof.
intros Fit Si Pair Run;destruct(seq_done _ _ _ _ Run)as(u & Put40 & Put48).
destruct(store_keeps_bindings _ _ _ _ Put40)as(L & G).
destruct(store_keeps_bindings _ _ _ _ Put48)as(L' & G').
assert(V40:eval s(RField 0(loc "st0"))=Some(ValWord arr))
by(cbn [eval loc];rewrite Pair;reflexivity).
assert(V48:eval u(RField 1(loc "st0"))=Some(ValWord(n2w n)))
by(cbn [eval loc];rewrite L,Pair;reflexivity).
assert(Siu:has_word u(strlit "si")si)by(unfold has_word;rewrite L;exact Si).
destruct(stored_word s u _ _ _ _ (increment_eval _ _ _ _ Si)V40 Put40)as(_ & A & Frame1).
destruct(stored_word u t _ _ _ _ (increment_eval _ _ _ _ Siu)V48 Put48)as(_ & B & Frame2).
split.
{ rewrite Frame2;[exact A|].
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
split;[exact B|split;[congruence|split;[congruence|]]].
intros a N1 N2;rewrite Frame2,Frame1 by assumption;reflexivity.
Qed.

Theorem returned_witness_database_fields {F}(start s t:state 64 F) (wp wlen w1 si hp scratch:word 64) lo hi ret:
mapped start ->reached QG.entry_call start witness_storage_binding s ->
heap_ptr_at s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n wp ->w2n wp+w2n wlen<=hi ->hi<=2^32 ->12<=w2n w1<=w2n wlen ->
has_word s(strlit "wp")wp ->has_word s(strlit "w0")(n2w 12) ->has_word s(strlit "w1")w1 ->
has_word s(strlit "si")si ->
evaluate(witness_storage_binding,s)=(Some(panSem.Return ret),t) ->
exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo hi /\
(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Order Wp W0 W1 Si Run.
rewrite witness_storage_shape in At,Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)
as(args & pc & ls & rt & val & u & final & Args & Look & _ & Call & _ & StoresAt & Stores & ->).
set(p:=(wp+n2w 12)%w);set(len:=(w1-n2w 12)%w).
cbn [extra.OPT_MMAP witness_db_pointer witness_db_size loc eval]in Args;rewrite Wp,W0,W1 in Args.
change(Some[ValWord(wp+(n2w 12+n2w 0))%w;ValWord len;
ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some args)in Args.
rewrite(proj1 WORD_ADD_0)in Args;change(wp+n2w 12)%w with p in Args;injection Args as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite(proj1 Ms)in Look.
destruct(storage_bytes_lookup _ _ _ _ _ Look)as[-> ->].
assert(Limit64:hi<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Limit;lia).
destruct(witness_subrange wp wlen (n2w 12) w1 lo hi L R Limit64 (proj1 Order)(proj2 Order))as(Plo & Phi).
change(lo<=w2n p)in Plo;change(w2n p+w2n len<=hi)in Phi.
assert(LenFit:w2n len<=2^32)by(pose proof(N.le_0_l(w2n p));lia).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(returning_witness_bytes_list entry u p len (n2w 9223372036854775807) lo hi hp val
Ms Hp ltac:(lia) Plo Phi Limit64 LenFit ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) Call)
as(arr & n & -> & Count & Rows & Origin & Allocated & _).
assert(HPu:allocated_through(w2n hp)(globals u)).
{ exact(QaUl.decoder_heap_sound (w2n hp)(strlit "decode_bytes_list")eq_refl
_ _ _ _ Look (dec_clock s)u _ Ms ltac:(exists hp;split;[exact Hp|lia]) Call). }
pose proof(preserves_key_sound(strlit "ssz_offs")6(strlit "decode_bytes_list")eq_refl
_ _ _ _ Look entry u _ (proj1 Ms) Call)as Scu.
lazymatch type of Stores with evaluate(_,?st)=_=>set(put_entry:=st) in * end.
assert(Sie:has_word put_entry(strlit "si")si)by(apply bind_other;[discriminate|exact Si]).
assert(Pair:FLOOKUP(locals put_entry)(strlit "st0")=
Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]))
by(unfold put_entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold witness_storage_puts in Stores,StoresAt.
destruct(return_after_store _ _ _ _ _ _ Stores)as(half & S40 & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(done & S48 & Tail).
assert(Both:evaluate(Seq(witness_pair_store 40 0)(witness_pair_store 48 1),put_entry)=(None,done))
by(unfold witness_pair_store;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,S40;exact S48).
destruct(written_storage_fields put_entry done si arr n ltac:(pose proof(w2n_lt hp);lia) Sie Pair Both)as(A & B & Loc & G & Keep).
assert(Done:reached QG.entry_call start witness_later_fields done).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ S48)].
eapply reached_child;[exact StoresAt|exact(seq_right_run _ _ _ _ S40)]. }
assert(Frame:forall a,w2n scratch+40<=w2n a ->
(w2n a<w2n si+56 \/w2n si+96<=w2n a) ->
allocated_through(w2n a+8)(globals u) ->memory final a=memory done a).
{ intros a Low Sep H.
apply(witness_later_frame F start done final si a scratch ret M Done);[|pose proof(w2n_lt hp);lia|exact Low|exact Sep|exact Tail].
split;[unfold has_word;rewrite Loc;exact Sie|split;[intros k sh Bad;discriminate Bad|]].
rewrite G;split;[exact(eq_trans Scu Sc)|exact H]. }
assert(Fields:forall off,40<=off<=48 ->memory final(si+n2w off)%w=memory done(si+n2w off)%w).
{ intros off Bound;apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia).
- lia.
- left;lia.
- destruct HPu as(h & H & Range);exists h;split;[exact H|lia]. }
exists arr,n;split;[exact Count|split].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Fields by lia;exact A.
- split.
+ change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Fields by lia;exact B.
+ split;[|split;[exact Origin|]].
2:{ change(allocated_through(w2n arr+16*n)(globals final)).
exact(credit_check_sound _ (unrelated_heap_floor(w2n arr+16*n)) _
(QaUl.decoder_heap_sound(w2n arr+16*n)) witness_later_fields
ltac:(vm_compute;reflexivity) done final _ (path_mapped _ _ _ _ M Done)
ltac:(rewrite G;exact Allocated) Tail Logic.I). }
change(bounded_witness_rows final arr n lo hi).
intros i Below;destruct(Rows i Below)as(q & sz & (Cell & Size) & Lower & Upper).
specialize(Origin ltac:(lia));subst arr.
destruct Allocated as(frontier & HFront & Range).
assert(CellFrame:forall k,k+8<=16 ->
memory final(hp+n2w(i*16+k))%w=memory u(hp+n2w(i*16+k))%w).
{ intros k K;rewrite Frame.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt frontier);pose proof(w2n_lt hp);lia);lia.
- rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia.
- right;rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia.
- exists frontier;split;[exact HFront|rewrite frame_slot_offset by(pose proof(w2n_lt frontier);lia);lia]. }
exists q,sz;split;[|auto].
unfold descriptor;rewrite(proj2(descriptor_offset hp i 8)),(proj1(descriptor_offset hp i 8)).
replace(i*16)with(i*16+0)at 1 by lia.
rewrite !CellFrame by lia.
rewrite N.add_0_r;rewrite(proj1(descriptor_offset hp i 8))in Cell.
rewrite(proj2(descriptor_offset hp i 8))in Size;exact(conj Cell Size).
Qed.
End QdaF.

Module QdaG.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdaA QdaF QaSF Qbe4 Qad QaN QQ QG QJ QN QT QU Qba Qa0 QZ Qcy Qab Qae Qqp.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem decoded_input_witness_rows {F}(start s t:state 64 F) data bytes offset si hp scratch lo hi ret:
mapped start ->reached QG.entry_call start input_witness_fields s ->
heap_ptr_at s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->
has_word s(strlit "o_wit")offset ->has_word s(strlit "si")si ->
evaluate(input_witness_fields,s)=(Some(panSem.Return ret),t) ->
exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo hi /\
(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Offset P Len Wit Rec Run.
assert(Fit:hi<dimword 64).
{ change(2^32)with 4294967296 in Limit;change(dimword 64)with 18446744073709551616;lia. }
destruct(returning_witness_storage_entry s t data bytes offset scratch hp lo hi ret
(proj1(path_mapped _ _ _ _ M At))Sc ltac:(lia)L R Fit Offset P Len Wit Run)
as(wp & wlen & w1 & w2 & entry & final & Wp & Wlen & W0 & W1 & W2 & O1 & O2 & O3 &
Lo & Hi & Keeps & G & C & Call & Mem & GEnd & Reaches).
assert(Si:has_word entry(strlit "si")si).
{ apply Keeps;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|exact Rec]. }
destruct(returned_witness_database_fields start entry final wp wlen w1 si hp scratch lo hi ret M
(Reaches _ _ At) ltac:(unfold heap_ptr_at;rewrite G;exact Hp)ScSi SiHp Heap
ltac:(rewrite G;exact Sc) Lo Hi Limit ltac:(lia) Wp W0 W1 Si Call)
as(arr & n & Count & A & B & Rows & Origin & Extent).
exists arr,n;rewrite <-Mem,<-GEnd;split;[exact Count|split;[exact A|split;[exact B|]]].
split;[unfold bounded_witness_rows,Qqp.descriptor in *;rewrite <-Mem;exact Rows|auto].
Qed.
End QdaG.

Module QdaH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaQI QcKs Qabp Qaag Qbe4 QdaG QaSF Qqp QG QSb QZ Qab Qad QaL Qem Qb7 Qbu QN QT QU Qba Qa0 QaC Qcy QQ QaUl QdS QaN QbV QaW Qae Qat QAw Qag QJ QtO Qda.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition input_record_tail:=match input_record_allocation with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.

Local Definition witness_begin(p:prog 64):bool:=match p with
|Dec k _ _ _=>bool_decide(k=strlit "wp")|_=>false end.

Local Definition witness_input_slots:=List.map strlit["p";"len";"o_wit";"si"].

Local Lemma allocated_witness_input_rows {F}(start s t:state 64 F)
(data bytes offset si scratch:word 64) lo hi ret:
mapped start ->reached QG.entry_call start input_record_allocation s ->
heap_ptr_at s si ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->has_word s(strlit "o_wit")offset ->
evaluate(input_record_allocation,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo hi /\
(0<n ->w2n si+96<=w2n arr) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi Heap Sc L R Limit Offset P Len Wit Run.
change(reached QG.entry_call start
(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]input_record_tail)s)in At.
change(evaluate(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]input_record_tail,s)=
(Some(panSem.Return ret),t))in Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)
as(args & pc & ls & rt & val & u & final & Args & Look & _ & Alloc & _ & BodyAt & Body & ->).
injection Args as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold lookup_code in Look;rewrite(proj1 Ms),alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 96) val
(proj1 Ms) eq_refl Alloc)as(ptr & H & Room & Top & -> & _ & G)end.
change(heap_ptr_at s ptr)in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Si:has_word entry(strlit "si")si)by apply bind_same.
assert(Initial:forall key w,key<>strlit "si" ->has_word s key w ->has_word entry key w)
by(intros k w Different W;apply bind_other;[congruence|exact W]).
assert(Site:prefix_target witness_begin witness_input_slots input_record_tail=Some input_witness_fields)
by reflexivity.
destruct(checked_prefix_path _ _ _ _ Site _ _ _ _ _ BodyAt Body)
as(witness_entry & witness_exit & Path & WitnessAt & Slots & Witness).
assert(Keep:forall k w,List.In k witness_input_slots ->has_word entry k w ->
has_word witness_entry k w)by(intros k w K W;unfold has_word;rewrite(Slots k K);exact W).
destruct(before_mark_state _ _ _ _ _ Path)as(cut & Cut & CutState).
pose proof(f_equal snd CutState)as CutGlobals.
assert(Floor:allocated_through(w2n si+96)(globals entry)).
{ exists(heap_next si(n2w 96));change(globals entry)with(globals u);rewrite G,FLOOKUP_UPDATE.
split;[reflexivity|exact(conj (Room Heap) Top)]. }
assert(Mentry:mapped entry)by exact(path_mapped _ _ _ _ M BodyAt).
assert(Extent:allocated_through(w2n si+96)(globals witness_entry)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite <-CutGlobals.
exact(credit_check_sound _ (unrelated_heap_floor(w2n si+96)) _
(QaUl.decoder_heap_sound(w2n si+96)) (before_mark witness_begin input_record_tail)
ltac:(vm_compute;reflexivity) entry cut _ Mentry Floor Cut Logic.I). }
assert(ScEnd:FLOOKUP(globals witness_entry)(strlit "ssz_offs")=Some(ValWord scratch)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite <-CutGlobals.
rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound(strlit "ssz_offs")6)
(before_mark witness_begin input_record_tail)eq_refl entry cut _ (proj1 Mentry)Cut).
change(FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)).
rewrite G,FLOOKUP_UPDATE;exact Sc. }
destruct Extent as(base & Base & Bounds).
destruct(decoded_input_witness_rows start witness_entry witness_exit data bytes offset si base scratch lo hi ret
M WitnessAt Base ScSi (proj1 Bounds)(proj2 Bounds)ScEnd L R Limit Offset
(Keep (strlit "p") data ltac:(cbn;auto) (Initial (strlit "p") data ltac:(discriminate) P))
(Keep (strlit "len") bytes ltac:(cbn;auto) (Initial (strlit "len") bytes ltac:(discriminate) Len))
(Keep (strlit "o_wit") offset ltac:(cbn;auto 8) (Initial (strlit "o_wit") offset ltac:(discriminate) Wit))
(Keep (strlit "si") si ltac:(cbn;auto 8) Si) Witness)
as(arr & n & Count & A & B & Rows & Origin & Allocated).
assert(Answer:ret=ValWord si).
{ assert(Last:prefix_target return_mark [strlit "si"] input_record_tail=Some(panLang.Return(loc "si")))
by reflexivity.
destruct(checked_prefix _ _ _ _ Last _ _ _ _ _ BodyAt Body)as(last & r & _ & RSlots & Return).
apply returned_expression in Return;change(FLOOKUP(locals last)(strlit "si")=Some ret)in Return.
rewrite(RSlots _ (or_introl eq_refl)),Si in Return;congruence. }
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Witness)as(exit & Return & Data).
rewrite Body in Return;injection Return as <-.
pose proof(f_equal fst Data)as Mem;change(memory final=memory witness_exit)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals final=globals witness_exit)in Gl.
split;[exact Answer|exists arr,n;split;[exact Count|split]].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Mem;exact A.
- split.
+ change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Mem;exact B.
+ split.
* change(bounded_witness_rows final arr n lo hi);unfold bounded_witness_rows,descriptor in *.
rewrite Mem;exact Rows.
* split;[intros Positive;rewrite(Origin Positive);exact(proj1 Bounds)|].
change(allocated_through(w2n arr+16*n)(globals final));rewrite Gl;exact Allocated.
Qed.

Theorem decoded_stateless_witness_rows {F}(start s t:state 64 F)
(data bytes si scratch limit:word 64) lo ret:
mapped start ->reached QG.entry_call start stateless_decoder_body s ->
heap_ptr_at s si ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=w2n limit ->w2n limit<=2^32 ->
has_word s(strlit "p")data ->has_word s(strlit "len")bytes ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\bounded_witness_rows t arr n lo(w2n limit) /\
(0<n ->w2n si+96<=w2n arr) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M At Hp Gap Heap Sc Lower Range Limit P Len Run.
destruct(outer_decoder_context start s t scratch data bytes si limit ret M At Sc Hp P Len Range Run)
as(mid & Mid & Tail & G & Ptr & Length & Fit).
destruct(outer_witness_allocation start mid t scratch (data+n2w 2)%w (bytes-n2w 2)%w si limit ret
M Mid ltac:(rewrite G;exact Sc)ltac:(unfold heap_ptr_at;rewrite G;exact Hp)
Ptr Length Gap Heap Fit Tail)
as(u & last & offset & U & Rest & E & GU & P' & _ & O & _ & L' & Upper).
assert(Base:lo<=w2n(data+n2w 2)%w).
{ rewrite frame_slot_offset;[lia|change(2^32)with 4294967296 in Limit;
change(dimword 64)with 18446744073709551616;lia]. }
destruct(allocated_witness_input_rows start u last (data+n2w 2)%w (bytes-n2w 2)%w
offset si scratch lo(w2n limit)ret M U ltac:(unfold heap_ptr_at;rewrite GU,G;exact Hp)
Gap Heap ltac:(rewrite GU,G;exact Sc) Base Fit Limit Upper P' L' O Rest)
as(Out & arr & n & Count & A & B & Rows & Older & Extent).
pose proof(f_equal fst E)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd E)as Gl;change(globals t=globals last)in Gl.
split;[exact Out|exists arr,n;rewrite Mem,Gl;split;[exact Count|split;[exact A|split;[exact B|]]]].
split;[unfold bounded_witness_rows,descriptor;rewrite Mem;exact Rows|auto].
Qed.
End QdaH.

Module QdaI.
Import Base Classical.
Import words byte alignment.
Import rich_list.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ffi.
Import HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qd0 Qabn QU QcJi QbZ9 Qb7o Qa6 Qoq Qow.
Open Scope N_scope.

Import QbOj QZ.
Theorem completed_copy_preserves_older_word input base len addr (s t:state 64 HostMemory) :
w2n addr+8<=w2n base -> w2n base+len+8<=dimword 64 -> inputStart+16+len<=inputEnd ->
forall k old, k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->
evaluate(While copy_guard copy_step,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros Below Limit Cap;change (1073741840+len<=1207959552) in Cap;revert s t.
enough (Loop:forall rem k, rem=len+7-k -> forall (s t:state 64 HostMemory) old,
k mod 8=0 -> k<=len+7 ->
has_word s (strlit "i") (n2w k) -> has_word s (strlit "len") (n2w len) ->
has_word s (strlit "p") base -> has_word s (strlit "w") old ->
ffi_state_oracle (panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state (panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->
evaluate(While copy_guard copy_step,s)=(None,t) -> memory t addr=memory s addr)
by (intros s t k old;exact (Loop _ k eq_refl s t old)).
induction rem as [rem IH] using (well_founded_induction N.lt_wf_0).
intros k -> s t old K Range I L P W Oracle Host Shared Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert (Small:k+8<dimword 64) by (change (k+8<18446744073709551616);lia).
rewrite (copy_guard_test s k len I L ltac:(lia) ltac:(change (len<18446744073709551616);lia)) in Run.
destruct (N.ltb_spec k len) as [More|Done].
2:{ change (negb (bool_decide (n2w 0=(n2w 0:word 64)))) with false in Run.
injection Run as <-;reflexivity. }
change (negb (bool_decide (n2w 1=(n2w 0:word 64)))) with true in Run.
destruct (clock s=?0);[discriminate Run|].
destruct (evaluate(copy_step,dec_clock s)) as [[r|] mid] eqn:Step.
- destruct r;try discriminate Run.
+ exfalso;exact (copy_step_no_break _ _ Step).
+ exfalso;pose proof (counter_effect_sound (strlit "i") copy_step 8 eq_refl (dec_clock s) _ I) as Post.
rewrite Step in Post;exact Post.
- assert (Room:inputStart+16+k+8<=inputEnd) by (change (1073741840+k+8<=1207959552);lia).
assert (Mapped:sh_memaddrs s (n2w(inputStart+16+k))).
{ rewrite Shared;split.
- apply MOD_0_aligned;change ((1073741840+k) mod 8=0);lia.
- left;rewrite w2n_n2w,N.mod_small;change (1073741824<=1073741840+k<1207959552) ||
change (1073741840+k<18446744073709551616);lia. }
destruct (input_copy_iteration input k base old (dec_clock s) mid I P W Oracle Host Mapped Room Step)
as (Written & Others & Valid & Host' & Loc).
destruct (evaluate_invariants _ _ _ _ Step) as (Dom & Sh & _ & _ & _ & _ & _ & Oracle').
transitivity(memory mid addr);[|apply Others;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia].
eapply (IH (len+7-(k+8)) ltac:(lia) (k+8) eq_refl mid t
(word_of_bytes false (n2w 0) (host_octets input k (rich_list.COUNT_LIST 8)))).
+ lia.
+ lia.
+ unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact L.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;exact P.
+ unfold has_word;rewrite Loc,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Oracle';exact Oracle.
+ exact Host'.
+ rewrite Sh;exact Shared.
+ exact Run.
Qed.
End QdaI.

Module QcLG.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qb0a QbJy QbOj Qabn QbZ9 QU QaT Qau Qgb QfG Qae QT QN Qat.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdaI QlN.
Lemma input_tail_preserves_older_word input base addr (s t:state 64 HostMemory) ret:
w2n base<=w2n heap_limit -> w2n addr+8<=w2n base -> aligned 3 base=true ->
has_word s(strlit "len")(n2w(LENGTH input)) ->has_word s(strlit "p")base ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros Base Below Al Len Ptr Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (i & ti & [= <-] & Ei & ->).
destruct(returned_decl _ _ _ _ _ _ _ Ei) as (w & tw & [= <-] & Ew & ->).
lazymatch type of Ew with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(No:@return_spec HostMemory (fun _=>False) (While copy_guard copy_step)) by (apply while_return_spec;exact copy_step_no_return).
destruct(seq_return_after (While copy_guard copy_step) copy_ret entry tw ret No Ew) as (z & Loop & End).
assert(I:has_word entry(strlit "i")(n2w 0) /\has_word entry(strlit "w")(n2w 0) /\
has_word entry(strlit "len")(n2w(LENGTH input)) /\has_word entry(strlit "p")base).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
destruct I as (I & W & L & P).
pose proof(completed_copy_fits entry z _ Domain L I Loop) as Fit.
assert(Cap:inputStart+16+guest_input_length input<=inputEnd) by (change(guest_input_length input<=134217712) in Fit;change(1073741840+guest_input_length input<=1207959552);lia).
assert(Length:has_word entry(strlit "len")(n2w(guest_input_length input))) by (unfold guest_input_length;rewrite n2w_w2n;exact L).
destruct(completed_copy_state input base _ entry z Al Cap 0 _ eq_refl ltac:(lia) I Length P W Oracle Host Domain ltac:(intros j _ J;lia) Loop) as (Pz & Lz & Copy).
assert(Limit:w2n base+guest_input_length input+8<=dimword 64)by(change(w2n base<=2952790016)in Base;change(1073741840+guest_input_length input<=1207959552)in Cap;change(w2n base+guest_input_length input+8<=18446744073709551616);lia).
pose proof(completed_copy_preserves_older_word input base _ addr entry z Below Limit Cap 0 _ eq_refl ltac:(lia) I Length P W Oracle Host Domain Loop)as Keep.
rewrite evaluate_eqn in End;cbn [evaluate_body copy_ret copy_tail blob function_body guestFn_input_blob body eval extra.OPT_MMAP] in End.
unfold guest_input_length in Lz;rewrite n2w_w2n in Lz;rewrite Pz,Lz in End;cbn [option.OPTION_BIND Basics.compose] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
exact Keep.
Qed.
Theorem returned_blob_preserves_older_word input base addr (s t:state 64 HostMemory) ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit -> w2n addr+8<=w2n base -> aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Hp B Below Align Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (len & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a) in * end.
destruct(seq_return_after _ _ start fin ret (shared_read_no_return _ _ _) Main) as (u & LengthRead & Guard).
assert(D:sh_memaddrs start (n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
rewrite evaluate_eqn in LengthRead;cbn [evaluate_body eval lookup_kvar] in LengthRead.
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local (strlit "len") (n2w(inputStart+8)) 0 start=(None,u)) in LengthRead;rewrite Read in LengthRead;injection LengthRead as <-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a) in * end.
apply after_trap_guard in Guard;[destruct Guard as [_ Bind]|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & val & mid & last & Args & L & Run & Tail & ->).
assert(Len:has_word after(strlit "len")(n2w(LENGTH input))) by (unfold after,has_word;cbn [set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args;rewrite(increment_eval after _ _ (n2w 8) Len) in Args;injection Args as <-.
unfold lookup_code in L;rewrite (C:code after=guest_table),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Narg:has_word entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w) by (unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry mid _ _ C Narg Run) as (p & At & _ & _ & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in At;rewrite Hp in At;injection At as <-.
pose proof(alloc_return_ffi entry mid _ C Run) as Ffi.
destruct(evaluate_invariants _ _ _ _ Run) as (_ & Shared & _).
lazymatch type of Tail with evaluate(_,?a)=_=>set(cont:=a) in * end.
change(memory last addr=memory s addr);transitivity(memory cont addr);[|change(memory mid addr=memory s addr);rewrite Mem;reflexivity].
refine(input_tail_preserves_older_word input base addr cont last ret B Below Align _ _ _ _ _ Tail).
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(panSem.ffi cont) with (panSem.ffi mid);rewrite Ffi;reflexivity.
- change(sh_memaddrs cont) with (sh_memaddrs mid);rewrite Shared;exact Domain.
Qed.
End QcLG.

Module QbOS.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qbc Qa0 QaM QaL QaB QcR.
Open Scope N_scope.
Local Opaque evaluate.
Section Stores.
Context {F:Type}.
Definition store_audit (p:prog 64)(P Q Safe:state 64 F->Prop):=
(forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) /\
(forall s u a e,P s ->reached p s (Store a e) u ->Safe u).
Lemma audit_strengthen p (P Q S P' Q':state 64 F->Prop):
(forall s,P' s ->P s) ->(forall s,Q s ->Q' s) ->store_audit p P Q S ->store_audit p P' Q' S.
Proof. intros A B (Post & Obs);split;intros;eauto. Qed.
Lemma audit_seq a b P I Q S:store_audit a P I S ->store_audit b I Q S ->store_audit(Seq a b)P Q S.
Proof.
intros(A & SA)(B & SB);split.
- intros s t H E;destruct(seq_done _ _ _ _ E)as(u & First & End);eauto.
- intros s u addr e H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Definition branch_pre (g:exp 64)(on:bool)(P:state 64 F->Prop)(s:state 64 F):=
P s /\exists w,eval s g=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=on.
Lemma audit_if g a b P Q S:store_audit a (branch_pre g true P)Q S ->
store_audit b (branch_pre g false P)Q S ->store_audit(If g a b)P Q S.
Proof.
intros(A & SA)(B & SB);split.
- intros s t H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On.
+ apply(A s t);[split;[exact H|exists w;auto]|exact E].
+ apply(B s t);[split;[exact H|exists w;auto]|exact E].
- intros s u addr e H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;destruct(negb _)eqn:On in Tail.
+ eapply SA;[split;[exact H|eexists;split;eassumption]|exact Tail].
+ eapply SB;[split;[exact H|eexists;split;eassumption]|exact Tail].
Qed.
Lemma audit_while g b (P T Safe:state 64 F->Prop):
(forall s w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->T(dec_clock s)) ->
ordinary_with_bytes b=true ->store_audit b T P Safe ->store_audit(While g b)P P Safe.
Proof.
intros Enter Ordinary (Post & Obs).
assert(All:forall fuel(s:state 64 F),clock s=fuel ->P s ->
(forall t,evaluate(While g b,s)=(None,t) ->P t) /\(forall u a e,reached(While g b)s (Store a e)u ->Safe u)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- H;split.
- intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as <-;exact H].
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl].
assert(T0:T(dec_clock s))by(eapply Enter;[exact H|exact G|intro Eq;subst;discriminate On]).
destruct(evaluate(b,dec_clock s))as[[res|]v]eqn:Body;[pose proof(byte_flow_sound b Ordinary _ _ _ Body)as Fw;destruct res;try contradiction;discriminate E|].
apply(proj1(IH(clock v) ltac:(pose proof(evaluate_clock _ _ _ _ Body);cbn [clock dec_clock set_clock]in *;lia) v eq_refl (Post _ _ T0 Body)) t E).
- intros u a e R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
+ eapply Obs;[eapply Enter;eassumption|exact Tail].
+ match goal with D:_=None \/_=Some panSem.Continue|-_=>destruct D as[->| ->]end.
* match goal with B:evaluate(b,dec_clock s)=(None,?z)|-_=>eapply(proj2(IH(clock z) ltac:(pose proof(evaluate_clock _ _ _ _ B);cbn [clock dec_clock set_clock]in *;lia) z eq_refl (Post _ _ (Enter _ _ H ltac:(eassumption) ltac:(eassumption)) B)));exact Tail end.
* match goal with B:evaluate(b,_)=_|-_=>exact(False_rect _ (byte_flow_sound b Ordinary _ _ _ B))end. }
split;intros;eapply(proj1(All _ _ eq_refl ltac:(eassumption))) || eapply(proj2(All _ _ eq_refl ltac:(eassumption)));eassumption.
Qed.
End Stores.
End QbOS.

Module QbOT.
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
Import QU.
Open Scope N_scope.

Import QbBe.
Import QbOS Qay QN QT QJ Qbq QaM QaB Qbc.
Definition word_store_site(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition divider_read_callee(f:mlstring):=bool_decide(f=strlit "nlz32" \/f=strlit "div64by32").
Example divider_reads_closed:forallb(excluded_entry word_store_site divider_read_callee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Bind.
Context {F:Type}.
Lemma audit_no_store p (P Q S:state 64 F->Prop):excludes_site word_store_site divider_read_callee p=true ->
(forall s,P s ->code s=guest_table) ->(forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) ->store_audit p P Q S.
Proof.
intros Ex C H;split;[exact H|intros s t a e Init R;pose proof(excluded_reach _ _ divider_reads_closed _ _ _ _ (C s Init) Ex R);discriminate].
Qed.
Lemma audit_store a e(P Q S:state 64 F->Prop):
(forall s,P s ->S s) ->(forall s t,P s ->evaluate(Store a e,s)=(None,t) ->Q t) ->store_audit(Store a e)P Q S.
Proof.
intros Good Post;split;[exact Post|intros s t x y Init R;destruct(reach_first _ _ _ _ R)as[(_ & ->)|(b & u & Edge & _)];[apply Good;exact Init|inversion Edge]].
Qed.
Lemma audit_declaration key sh e b(P T U Q S:state 64 F->Prop):
(forall s v,P s ->eval s e=Some v ->T(set_var key v s)) ->store_audit b T U S ->
(forall s t,P s ->U t ->Q(leave_local s t key)) ->store_audit(Dec key sh e b)P Q S.
Proof.
intros Enter(Post & Obs)Leave;split.
- intros s t H E;destruct(normal_decl _ _ _ _ _ _ E)as(v & u & A & Run & ->);eauto.
- intros s t a rhs H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Lemma audit_binding key sh f args b(P T U Q S:state 64 F->Prop):divider_read_callee f=true ->
(forall s,P s ->code s=guest_table) ->
(forall s vs pc ls rt v z,P s ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->T(set_var key v(set_locals(locals s)z))) ->
store_audit b T U S ->(forall s t,P s ->U t ->Q(leave_local s t key)) ->store_audit(DecCall key sh f args b)P Q S.
Proof.
intros Leaf C Enter(Post & Obs)Leave;split.
- intros s t H E;destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & Look & Call & Run & ->).
apply(Leave s u H);apply(Post _ _ (Enter _ _ _ _ _ _ _ H Look Call) Run).
- intros s t a rhs H R;destruct(reach_first _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
+ match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ divider_reads_closed _ _ _ _ _ _ (C s H) A Leaf)as Ex end.
pose proof(excluded_reach _ _ divider_reads_closed _ _ _ _ (child_code _ _ _ _ (C s H) Edge) Ex Tail);discriminate.
+ match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>destruct A as(vs & _ & Look & _)end.
eapply Obs;[eapply Enter;eassumption|exact Tail].
Qed.
End Bind.
End QbOT.

Module Qcus.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB7 QaW Qa1.
Import list.
Import QaM9 QJ Qah Qie Qay Qjr Qce Qcx Qnd QcB QaN QbR QcX Qan Qao ProtectedGlobal QbH QaL Qau.
Import extra.
Import Parameters.
Import QhY Qit Qkr QbV Qax Qp1 Qbc QG Qa1 Qlk Qao.
Import QcJ Qcb QcL Qbh Qch QcK Qcl Qaf.
Import QgU Qap QU Qhe QdU QcI QcU QdX.
Import QcC.
Import QdF Qwl.
Import Qns.
Import Qbo QZ QahS QahR QafR QKS QlO QbOT QalQ Qaj.
Definition precheck_children f:=precheck_allowed f && negb(bool_decide(f=strlit "precheck_host_ssz_header")).
Definition scratch_slot (a:exp 64):option(word 64):=match a with
|Var Global k=>if bool_decide(k=strlit "ssz_offs") then Some(n2w 0) else None
|Op Add [Var Global k;Const n]=>if bool_decide(k=strlit "ssz_offs") then Some n else None
|_=>None end.
Lemma scratch_slot_eval {F}(u:state 64 F)a dst base off:scratch_slot a=Some off ->
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord base) ->eval u a=Some(ValWord dst) ->dst=(base+off)%w.
Proof.
intros K P A;unfold scratch_slot in K;
repeat first [discriminate K|match type of K with context[if bool_decide ?X then _ else _]=>destruct(bool_decide X) eqn:X0 in K;[apply bool_decide_spec in X0;subst|discriminate K] end|
match type of K with context[match ?x with _=>_ end]=>destruct x end];
injection K as <-;cbn[eval lookup_kvar extra.OPT_MMAP]in A;rewrite P in A;cbn[ValWord]in A;injection A as <-;try reflexivity;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition bad_scratch_store(p:prog 64):=match p with
|Store a _=>match scratch_slot a with Some n=>negb(existsb(fun off=>bool_decide(n=n2w off))[0;8;16;24])|None=>true end|StoreByte _ _=>true|_=>false end.
Example precheck_store_checks:
forallb(excluded_entry word_store_site precheck_children)(functions guestAst)=true /\
scalar_store_scope word_store_site precheck_children FEMPTY pre_tail=true /\
forallb(excluded_entry bad_scratch_store precheck_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma pre_tail_word_frame {F}(s t:state 64 F)scratch addr r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->evaluate(pre_tail,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct precheck_store_checks as(W & Typed & Safe).
refine(run_memory_cell pre_tail s addr C _ (pre_tail,s)(reached_root _ _) eq_refl r t Run).
split.
- intros a rhs u dst val At A V.
destruct(scoped_stores_scalar word_store_site precheck_children W pre_tail FEMPTY Typed s u a rhs C ltac:(intros k sh Bad;discriminate Bad) At eq_refl val V)as(w & ->).
pose proof(excluded_reach _ _ Safe pre_tail s (Store a rhs) u C eq_refl At)as Good.
cbn[bad_scratch_store]in Good;destruct(scratch_slot a)as[n|]eqn:Slot;[|discriminate];apply Bool.negb_false_iff in Good;apply existsb_exists in Good as(off & In & Same);apply bool_decide_spec in Same;subst n.
pose proof(proj2(reached_keeps_key _ _ (precheck_closed(strlit "ssz_offs")) pre_tail s _ u C eq_refl At))as G.
assert(P:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
assert(D:dst=(scratch+n2w off)%w).
{ exact(scratch_slot_eval u a dst scratch _ Slot P A). }
subst dst;cbn[flatten misses_words];split;[|exact I];intro Eq;apply(f_equal w2n)in Eq;assert(off<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia);rewrite frame_slot_offset in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a rhs u dst At;pose proof(excluded_reach _ _ Safe pre_tail s (StoreByte a rhs)u C eq_refl At);discriminate.
Qed.

Import QaT QbOk QlN QawB Qac.
Theorem host_precheck_older_word {F}(s t:state 64 F)scratch addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->evaluate(pre_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & ret & u & Args & L & Body & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C precheck_lookup L)as ->.
rewrite pre_shape in Body;destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(seq_return_after _ _ entry fin ret (shared_read_no_return _ _ _) Main)as(after & Read & Tail).
pose proof(shared_read_memory _ _ _ _ _ _ _ Read)as Mem.
pose proof(run_keeps_key _ _ (precheck_closed(strlit "ssz_offs"))(blob_length_read,entry) C eq_refl _ _ Read)as G.
assert(Ca:code after=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C)).
assert(P:FLOOKUP(globals after)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
change(memory fin addr=memory s addr);transitivity(memory after addr);[|rewrite Mem;reflexivity].
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(pre_guard,after))as[o z]eqn:Guard.
pose proof(read_only_observation (@memory 64 F) (fun _=>false) ltac:(intros f Bad;discriminate Bad) pre_guard eq_refl _ _ _ Ca Guard)as Mz.
pose proof(run_keeps_key _ _ (precheck_closed(strlit "ssz_offs"))(pre_guard,after) Ca eq_refl _ _ Guard)as Gz.
change(memory z=memory after)in Mz;destruct o;[injection Tail as _ <-;now rewrite Mz|].
rewrite(pre_tail_word_frame z fin scratch addr _ (eq_trans(evaluate_code_invariant _ _ _ _ Guard)Ca) (eq_trans Gz P) Low Tail),Mz;reflexivity.
Qed.
End Qcus.

Module QcLH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qay Qan QbX Qco QaS QeX QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qck QgN Qaf QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QaM QY QbD Qat Qa6 Qfe Qax Qae QgO Qag Qlq Qm3 Qaj QZ Qa8 QQ Qnb Qbh Qbn.
Import Parameters.
Import lemmas.
Import Qk7 Qdj Qda.
Import QaI Qh1 QcI QaC QcD QdX Qk0 Qjb QeZ.
Import QoL.
Import Qn3.
Import Qj7 QcX Qes QhX Qem QaA QdS QaN QaW Qhn QbV.
Import QaT QEB QgC Qy9 QiT QpF Qnt.
Import Qbu Qb7 QGd Qbs Qw0 QDm QvY Qdz Qbq.
Import QFR QFa Qfe QbH Qbo QEt QwJ Qkf Qcv.
Import QF3 Qaa.
Import QbI.
Import Qba Qau Qcf Qfq Qg3 QmU QmF QwD Qeb Qe7 Qgh Qi2 QcE Qad Qtm QsL QoY QaD.
Import alignment.
Import Qpi Qah Qb5 QeN QrC QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn2 QcR QfG.
Import Qrs.
Import Qg3 QmF.
Import QuT QaN Qgu.
Import QYu QhO QjB.


Import QXl Qab.
Import QsU Q2W.
Import Q3k QZE QaG QbU QdD QeF QlG QTC Qhf.
Import Q1x Qa1 Qa0 Q0j Qgb.
Import QBm Qap.
Import Qng Qfj QZ QU QbQ.
Import asm.
Import Q3H QsB QaB QOA QTU.
Import QXZ.
Import QZH Qfn.
Import Q4E.
Import QTD Qy4 QIE Qo7.
Import QaA QcD.
Import Q6s.
Import Qc9.
Import Q6d Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q8c QtO.
Import Qgt Qbp Qcc Q6Z Q8s QjY.

Import Qgu QZ QcD.
Import Qd0 QSo QRb QRl.
Import QQg QcR.
Import QTE QaT.
Import Q6t QQO Qhf QgZ.
Import Q4F Q7T Q9q.
Import QaiF.
Import Q9f Qadn.
Import Q8d.
Import QaiT.
Import Q9h Q9g.
Import Qaag.
Import Qabp Q3d.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QSb QafD QlN Qabn Q46.
Import QanE Qabq Qagc QAw.
Import Qam2 QaUl QtO.
Import QcLG Qcus Qane QahS QafR.
Lemma returning_tail_memory {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
End QcLH.

Module Qb8t.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaQJ Qajs QkP Qj1 QYJ QqN Qe7 QwD QcS QcE Qcf QaD QQ Qae QN QT QU Qba Qdw QeN Qi2 Qad QcO Qat.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition database_index_owned {F}(s:state 64 F) tab keys nodes order cap rows owns :=
node_database_index s tab keys nodes order cap rows /\
(rows=0 \/owned_terminal_table s tab(n2w 256)owns).

Lemma database_ready_fields {F}(s:state 64 F) tab keys nodes order cap pos next:
ready_routed_table s tab keys nodes order 32 32 cap pos next ->
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 64 next.
Proof.
intros((Layout & Header) & _).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & N & _ & _).
split;[exact N|apply Header;auto].
Qed.

Lemma database_ready_terminals {F}(s:state 64 F) tab keys nodes order cap pos next owns:
ready_routed_table s tab keys nodes order 32 32 cap pos next ->
owned_terminal_table s tab(n2w 256)owns ->
allocated_terminals s nodes(n2w 256)next owns.
Proof.
intros Ready (got_nodes & got_next & N & V & Own).
destruct(database_ready_fields _ _ _ _ _ _ _ _ Ready)as(OldNodes & OldNext).
destruct N as[_ EqN];rewrite(proj2 OldNodes)in EqN;injection EqN as <-.
destruct V as[_ EqV];rewrite(proj2 OldNext)in EqV;injection EqV as <-.
exact Own.
Qed.

Theorem database_owned_values {F}(s:state 64 F) tab keys nodes order cap rows owns:
database_index_owned s tab keys nodes order cap rows owns ->
outer_values s tab owns.
Proof.
intros [EmptyOrReady Registered];destruct EmptyOrReady as[(_ & Empty & _)|(pos & next & Ready & Count & _)].
- left;exact Empty.
- right;destruct Registered as[->|Registered];[lia|].
exact(routed_terminal_values s tab keys nodes order 32 32 cap pos next owns Ready
(database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)).
Qed.

Theorem database_set_preserves_registered_values {F}(s t:state 64 F)
tab hp keys nodes order cap rows total key value ret owns:
database_index_owned s tab keys nodes order cap rows owns ->
rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->owns value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
database_index_owned t tab keys nodes order cap(rows+1)owns /\
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros [Index Registered] Row Cap Fit SeparatedRanges KeyFit Hp End Low Al Ao Arrays M T K V New Run.
destruct(node_database_insert s t tab keys nodes order cap rows total key (panSem.Word value) ret
Index Row Cap Fit SeparatedRanges KeyFit M T V K Run)as(After & Keep).
split;[split;[exact After|right]|exact Keep].
destruct Index as[(Zero & Empty & Layout)|(pos & next & Ready & Count & Frontier)].
- subst rows.
destruct After as[(Impossible & _)|(pos & next & Ready & P & Next)];[discriminate Impossible|].
destruct(database_ready_fields t tab keys nodes order cap pos next Ready)as(Nodes & Frontier).
exists nodes,next;split;[exact Nodes|split;[exact Frontier|]].
pose proof(empty_table_set_value s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap
(panSem.Word value)ret M T V Empty (proj2 Layout)
ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)(proj1 Layout)Run)as Stored.
intros i v Bound _ Value.
assert(Id:i=n2w 1).
{ rewrite <-(n2w_w2n i);f_equal;lia. }
unfold node_link in Value;rewrite Id,Stored in Value;injection Value as <-;exact New.
- destruct Registered as[->|Registered];[lia|].
exact(setter_terminal_values s t tab hp keys nodes order pos 32 32 cap next value key ret owns
Ready ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) Hp End Low Al Ao Arrays M T V K
(or_intror eq_refl) (database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)
New Run).
Qed.
End Qb8t.

Module Qch5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb8t QaQJ Qa5v Qctv QkP Qj1 QaD Qe7 Qdw QZ QY Qi2 Qad QeN QQ Qae QT QU Qau QN Qa1 QanP Qg2 QaN QdS.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem database_owned_above_frame {F}(s t:state 64 F) tab keys nodes order cap rows owns:
database_index_owned s tab keys nodes order cap rows owns ->
2*rows<=cap ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->memory t a=memory s a) ->
database_index_owned t tab keys nodes order cap rows owns.
Proof.
intros [Index Registered] Count D B Keep.
split;[exact(database_index_below_write s t tab keys nodes order cap rows Index D B Keep)|].
destruct Index as[(Zero & _ & _)|(pos & next & Ready & P & Next)];[left;exact Zero|].
destruct Registered as[->|Registered];[lia|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head & Array & Tail).
assert(Slots:forall i w,i<88 ->leaf_table_slot s tab i w ->leaf_table_slot t tab i w).
{ intros i w Low [Domain Cell];split;[rewrite D;exact Domain|].
unfold gas_cell in *;rewrite Keep;[exact Cell|].
rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);lia. }
destruct(database_ready_fields s tab keys nodes order cap pos next Ready)as(OldNodes & OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(copy_terminal_values s t nodes nodes _ next _
(database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane;apply Keep.
assert(G:w2n(nodes:word 64)+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
rewrite(bounded_node_field nodes i (n2w(8*lane))cap G)by
(try lia;destruct Lane as[->| ->];vm_compute;reflexivity).
lia.
Qed.

Theorem registered_database_set_call {F}(s t:state 64 F) tab hp keys nodes order cap rows total
key value tab_expr key_expr val_expr owns:
database_index_owned s tab keys nodes order cap rows owns ->
rows<total ->2*total+2<=cap ->cap<dimword 64 ->
separated_query tab order cap key 32 ->w2n key+32<=dimword 64 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
mapped s ->eval s tab_expr=Some(ValWord tab) ->
eval s key_expr=Some(ValWord key) ->eval s val_expr=Some(ValWord value) ->owns value ->
evaluate(discard "htab_set"[tab_expr;key_expr;val_expr],s)=(None,t) ->
database_index_owned t tab keys nodes order cap(rows+1)owns /\
allocated_through (w2n order+(cap+1)*8)(globals t) /\
(forall a,outside_table tab order cap a ->memory t a=memory s a).
Proof.
intros Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M T K V New Run.
destruct(ordinary_call_exit _ _ _ _ _ Run I)
as(args & body & ls & shape & ret & u & Args & Lookup & E & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M),(proj1(proj2 database_declarations))in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(database_set_preserves_registered_values entry u tab hp keys nodes order cap rows total key value ret owns
Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M eq_refl eq_refl eq_refl New E)as(After & Keep).
split;[exact After|split;[|exact Keep]].
exact(setter_keeps_frontier (w2n order+(cap+1)*8) entry u _ M
(ex_intro _ hp(conj Hp(conj Arrays Limit))) E I).
Qed.

Import QcKm QaYU Qgu Qci Qah QaW QbQ Qa0 Qqp.

Definition database_row_address arr count (addr:word 64):Prop :=
exists i,i<count /\addr=slice_address arr(n2w i).

Theorem registered_database_iteration {F}(s t:state 64 F)
tab keys nodes order cap rows total arr st pad out:
database_index_owned s tab keys nodes order cap rows (database_row_address arr total) ->
rows<total -> 2*total+2<=cap ->cap<dimword 64 ->
allocated_through (w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")arr ->has_word s(strlit "i")(n2w rows) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->
evaluate(snd database_rows,s)=(None,t) ->
database_index_owned t tab keys nodes order cap(rows+1)(database_row_address arr total) /\
allocated_through (w2n order+(cap+1)*8)(globals t) /\
forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros Index Row Room Cap (hp & Hp & Before & End) Low An Ao M T Arr I St Pad Out As Ap S P O Run.
rewrite db_row_shape in Run.
destruct(seq_done _ _ _ _ Run)as(mid & Hash & Rest).
destruct(seq_done _ _ _ _ Rest)as(u & Put & Advance).
destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I)
as(args & body & ls & shape & rv & hashed & Args & _ & _ & _ & Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src);[|discriminate Args].
destruct(eval s db_len)as[len_value|]eqn:L;[|discriminate Args].
destruct(scalar_load_word _ _ _ L)as(n & ->).
destruct(evaluate_invariants _ _ _ _ Hash)as(D & _ & B & _).
assert(HashOwned:database_index_owned mid tab keys nodes order cap rows(database_row_address arr total)).
{ apply(database_owned_above_frame s mid tab keys nodes order cap rows _ Index ltac:(lia) D B).
intros a Above;exact(database_hash_high_cell s mid db_src db_len db_key st pad out n a
(proj1 M) St Pad Out L As Ap ltac:(lia)ltac:(lia)ltac:(lia) Hash). }
pose proof(f_equal (@locals 64 F) Eq)as LocalsSame;change(locals mid=locals s)in LocalsSame.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound (strlit "mpt_hash_scratch") 6)
db_hash eq_refl s mid _ (proj1 M) Hash);exact Out. }
assert(Heap:heap_ptr_at mid hp).
{ unfold heap_ptr_at;rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound (strlit "heap_ptr") 6)
db_hash eq_refl s mid _ (proj1 M) Hash);exact Hp. }
assert(RowValue:eval mid db_offset=Some(ValWord(slice_address arr(n2w rows)))).
{ apply indexed_eval;unfold has_word;rewrite LocalsSame;assumption. }
assert(Own:database_row_address arr total(slice_address arr(n2w rows)))by(exists rows;auto).
pose proof(w2n_lt tab)as Limit.
destruct(registered_database_set_call mid u tab hp keys nodes order cap rows total out
(slice_address arr(n2w rows))(Var Local(strlit "t"))db_key db_offset _
HashOwned Row Room Cap ltac:(right;lia) ltac:(lia) Heap End Low An Ao Before
(mapped_preserved _ _ _ _ Hash M) ltac:(cbn[eval];rewrite LocalsSame;exact T) Key RowValue Own Put)
as(New & HeapU & Outside).
destruct(assignment_state _ _ _ _ Advance)as(updated & _ & ->).
split;[exact New|split;[exact HeapU|]].
intros a S0 P0 O0 A;change(memory u a=memory s a);rewrite(Outside a(or_introl A)).
exact(database_hash_high_cell s mid db_src db_len db_key st pad out n a
(proj1 M) St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End Qch5.

Module QaFw.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qb8t Qch5 QaSF QaQJ QaN QwD Qe7 QbUs QcE QaD QZ Qad Qcf QY QqN Qa8 QTt Qajs QkP Qsy Qdw.

Open Scope N_scope.

Definition owned_witness_database {F}(s:state 64 F) tab arr n lo hi:Prop:=
exists keys nodes order cap,
database_index_owned s tab keys nodes order cap n (database_row_address arr n) /\
2*n<=cap /\allocated_through(w2n order+(cap+1)*8)(globals s) /\
bounded_witness_rows s arr n lo hi.

Lemma owned_witness_database_lookup {F}(s:state 64 F) tab arr n lo hi:
owned_witness_database s tab arr n lo hi ->witness_database_rows s tab arr n lo hi.
Proof.
intros(keys & nodes & order & cap & Index & _ & _ & Rows).
split;[exact(database_owned_values s tab keys nodes order cap n _ Index)|exact Rows].
Qed.

Local Lemma ready_in_kept_interval {F}(s t:state 64 F) tab keys nodes order cap pos next (bound:word 64):
ready_routed_table s tab keys nodes order 32 32 cap pos next ->
w2n order+(cap+1)*8<=w2n bound ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
ready_routed_table t tab keys nodes order 32 32 cap pos next.
Proof.
intros Ready Hi Dom Endian Keep.
set(bridge:=set_memory(fun a=>if w2n a+8<=?w2n bound then memory s a else memory t a)s).
assert(First:unchanged_around_bytes s bridge(w2n bound)(dimword 64-w2n bound)).
{ intros a [Below|Above];unfold bridge;cbn [set_memory memory].
- rewrite(proj2(N.leb_le _ _) Below);reflexivity.
- pose proof(w2n_lt a);pose proof(w2n_lt bound);lia. }
assert(R:ready_routed_table bridge tab keys nodes order 32 32 cap pos next).
{ exact(ready_after_external_write s bridge tab keys nodes order 32 32 cap pos next
bound (dimword 64-w2n bound) Ready Hi First eq_refl eq_refl). }
apply(ready_after_separated_write bridge t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab)R).
- right;change(0+w2n tab<=w2n tab);lia.
- intros a [Impossible|Above];[change(w2n a+8<=0)in Impossible;lia|].
unfold bridge;cbn [set_memory memory].
destruct(N.leb_spec(w2n a+8)(w2n bound))as[Below|];[apply Keep;[exact Above|exact Below]|reflexivity].
- exact Dom.
- exact Endian.
Qed.

Theorem database_owned_interval_frame {F}(s t:state 64 F) tab keys nodes order cap n owns (bound:word 64):
database_index_owned s tab keys nodes order cap n owns ->
w2n order+(cap+1)*8<=w2n bound ->2*n<=cap ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
database_index_owned t tab keys nodes order cap n owns.
Proof.
intros [Index Registered] Hi Count Dom Endian Keep.
destruct Index as[(Zero & Empty & Layout)|(pos & next & Ready & Sized)].
- split;[left|left;exact Zero].
destruct(proj1(proj1 Layout))as(Head & Node & Tail).
assert(Header:forall off,off<88 ->gas_cell t tab off=gas_cell s tab off).
{ intros off Small;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia. }
split;[exact Zero|split;[unfold root_known_empty;rewrite Header by lia;exact Empty|]].
apply(transport_fresh_layout s t tab keys nodes order (n2w 0) 32 32 cap (n2w 1));[|exact Layout].
intros off w Small _ (D & V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- split.
+ right;exists pos,next;split;[eapply ready_in_kept_interval;eassumption|exact Sized].
+ destruct Registered as[->|Registered];[left;reflexivity|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head & Node & Tail).
assert(Slots:forall i w,i<88 ->leaf_table_slot s tab i w ->leaf_table_slot t tab i w).
{ intros i w Low [Domain Cell];split;[rewrite Dom;exact Domain|].
unfold gas_cell in *;rewrite Keep;[exact Cell| |];
rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia. }
destruct(database_ready_fields s tab keys nodes order cap pos next Ready)as(OldNodes & OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(copy_terminal_values s t nodes nodes _ next _
(database_ready_terminals s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt bound);lia).
assert(IndexBound:w2n i<=cap)by lia.
apply Keep;destruct Lane as[->| ->];rewrite(bounded_node_field _ _ _ _ Fit IndexBound)by reflexivity.
all:change(8*1)with 8;change(8*3)with 24.
all:change(w2n(n2w 8:word 64))with 8;change(w2n(n2w 24:word 64))with 24.
all:lia.
Qed.

Theorem owned_witness_database_keeps {F}(s t:state 64 F) tab arr n lo hi (bound:word 64):
owned_witness_database s tab arr n lo hi ->heap_ptr_at s bound ->
allocated_through(w2n bound)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
bounded_witness_rows t arr n lo hi ->owned_witness_database t tab arr n lo hi.
Proof.
intros (keys & nodes & order & cap & Index & Count & (old & Old & Extent) & _)
Hp (frontier & Frontier & Next) Dom Endian Keep Rows.
unfold heap_ptr_at in Hp;rewrite Hp in Old;injection Old as <-.
exists keys,nodes,order,cap;split.
- exact(database_owned_interval_frame s t tab keys nodes order cap n _ bound
Index (proj1 Extent) Count Dom Endian Keep).
- split;[exact Count|split;[|exact Rows]].
exists frontier;split;[exact Frontier|lia].
Qed.
End QaFw.

Module Qa91.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qb8t Qch5 QaSF QaVl QaYU Qqp QZ QU QdQ QQ QN QT QaN Qah QaW QcR Qd0 Q0X QlF QaFw.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma descriptor_rows_stay {F}(s t:state 64 F) (arr tab:word 64) count lo hi:
w2n arr+16*count<=w2n tab ->bounded_witness_rows s arr count lo hi ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a) ->
bounded_witness_rows t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
destruct(Cell)as[P N];unfold descriptor.
assert(Range0:w2n(slice_address arr(n2w i))=w2n arr+i*16).
{ rewrite(proj1(descriptor_offset arr i 8));apply frame_slot_offset;pose proof(w2n_lt tab);lia. }
assert(Range8:w2n(slice_address arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by(pose proof(w2n_lt tab);lia);lia. }
split.
- rewrite Keep;[exact P|rewrite Range0;lia|rewrite Range0;lia].
- rewrite Keep;[exact N|rewrite Range8;lia|rewrite Range8;lia].
Qed.

Theorem returned_witness_database_rows {F}(s t:state 64 F)
tab keys nodes order cap count arr st pad out lo hi:
mapped s ->database_index_owned s tab keys nodes order cap 0 (database_row_address arr(w2n count)) ->
allocated_through (w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")count ->
has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")arr ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->
bounded_witness_rows s arr(w2n count)lo hi ->
evaluate(row_loop,s)=(None,t) ->
owned_witness_database t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao Zero N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
set(owns:=database_row_address arr(w2n count))in *.
set(Inv:=fun(z:state 64 F)i=>
mapped z /\database_index_owned z tab keys nodes order cap i owns /\
allocated_through (w2n order+(cap+1)*8)(globals z) /\
has_word z(strlit "i")(n2w i) /\has_word z(strlit "n")count /\
has_word z(strlit "t")tab /\has_word z(strlit "slice_arr")arr /\
FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
bounded_witness_rows z arr(w2n count)lo hi).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|split]).
assert(Loop:forall z u i,Inv z i ->i<=w2n count ->evaluate(row_loop,z)=(None,u) ->
owned_witness_database u tab arr(w2n count)lo hi).
{ intros z;remember(clock z)as fuel;revert z Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros z -> u i (Map & Idx & H & Ix & Nn & Tz & Az & Ks & Kp & Ko & Descs) Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval z(fst database_rows))as[[[v]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E.
- destruct(clock z=?0)eqn:Clock in E;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd database_rows,dec_clock z))as[[r|]mid]eqn:R in E.
{ pose proof(byte_flow_sound (snd database_rows) eq_refl _ _ _ R)as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n count).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G ltac:(intro Q;subst v;discriminate On))
as(j & n & J & W & Hlt).
unfold has_word in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in W.
rewrite Ix in J;rewrite Nn in W;injection J as <-;injection W as <-.
rewrite w2n_n2w,N.mod_small in Hlt by(pose proof(w2n_lt count);lia);exact Hlt. }
destruct(SeparatedRanges ltac:(lia))as(S & P & O).
destruct(registered_database_iteration (dec_clock z)mid tab keys nodes order cap i(w2n count)arr st pad out
Idx Lt Room Cap H Low An Ao Map Tz Az Ix Ks Kp Ko As Ap ltac:(lia)ltac:(lia)KeyFit R)as(Next & HeapMid & Keep).
pose proof(evaluate_clock _ _ _ _ R)as ClockBound;change(clock mid<=clock z-1)in ClockBound.
apply(IH(clock mid)ltac:(lia)mid eq_refl u (i+1));[|lia|exact E].
unfold Inv;refine(conj _ (conj Next (conj HeapMid (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
+ exact(mapped_preserved _ _ _ _ R Map).
+ pose proof(nested_stride_sound (strlit "i")(snd database_rows)1 eq_refl(dec_clock z)_ Ix)as Step.
rewrite R,word_add_n2w in Step;exact Step.
+ pose proof(nested_stride_sound (strlit "n")(snd database_rows)0 eq_refl(dec_clock z)_ Nn)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ pose proof(nested_stride_sound (strlit "t")(snd database_rows)0 eq_refl(dec_clock z)_ Tz)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ pose proof(nested_stride_sound (strlit "slice_arr")(snd database_rows)0 eq_refl(dec_clock z)_ Az)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ rewrite(full_globals_sound _ _ (preserves_key_sound(strlit "keccak_st")6)(snd database_rows)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Ks.
+ rewrite(full_globals_sound _ _ (preserves_key_sound(strlit "keccak_pad")6)(snd database_rows)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Kp.
+ rewrite(full_globals_sound _ _ (preserves_key_sound(strlit "mpt_hash_scratch")6)(snd database_rows)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Ko.
+ apply(descriptor_rows_stay z mid arr tab(w2n count)lo hi Fits Descs).
intros a A Before;apply Keep;lia.
- injection E as <-.
assert(Finished:i=w2n count).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(cmp_lower_false z (Var Local(strlit "i"))(Var Local(strlit "n"))G)as(x & y & X & Y & Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x))in X.
change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y))in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as <-;injection Y as <-.
rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt count);lia);lia. }
subst i;exists keys,nodes,order,cap;split;[exact Idx|split;[lia|exact(conj H Descs)]]. }
exact(Loop s t 0 Start ltac:(lia) Run).
Qed.
End Qa91.

Module QbBF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QdaH QafD QlN Qabn QcLH QbOx QAw QahS QahR QHM Qajr QajS Qad3 Qaii Qav Qo7 Qlk Qahx Qbc QJ QaA Qa0 QZ QaN QaFw QaSF Qae Qad QU QN QT QQ QG Qagc QafR Qxl Qab Qahd Qak QMu QN1 Qnt Qm1 Qaa Qcy Qa91 QaI.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst evaluate_decls.

Definition valid_input_witness_rows {F}(s:state 64 F)(si arr:word 64) count lo:Prop:=
count<1073741824 /\
memory s(si+n2w 40)%w=panSem.Word arr /\
memory s(si+n2w 48)%w=panSem.Word(n2w count) /\
bounded_witness_rows s arr count lo(w2n si) /\
(0<count ->w2n si+96<=w2n arr).

Definition installed_witness_descriptors {F}(s:state 64 F)(si:word 64) lo:Prop:=
exists arr count,valid_input_witness_rows s si arr count lo /\
allocated_through(w2n arr+16*count)(globals s).

Lemma valid_input_witness_rows_frame {F}(s t:state 64 F)(si arr fin:word 64) count lo:
w2n si+56<=w2n fin ->w2n arr+16*count<=w2n fin ->
(forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory s a) ->
valid_input_witness_rows s si arr count lo ->valid_input_witness_rows t si arr count lo.
Proof.
intros Span Extent Keep (Small & A & N & Rows & Lower).
unfold valid_input_witness_rows.
assert(Offset:forall off,off<=48 ->w2n(si+n2w off)%w=w2n si+off)
by(intros;apply frame_slot_offset;pose proof(w2n_lt fin);lia).
rewrite !Keep by(rewrite Offset by lia;lia).
repeat split;try assumption.
destruct(N.eq_dec count 0)as[->|Positive];[intros i I;lia|].
apply(descriptor_rows_stay s t arr fin count lo (w2n si) Extent Rows).
intros a At Fit;apply Keep;[specialize(Lower ltac:(lia));lia|exact Fit].
Qed.

Local Lemma returned_tail_actual_state {F}(s t:state 64 F) fn args ret:
evaluate(panLang.Call None fn args,s)=(Some(panSem.Return ret),t) ->
exists vs body ls sh u,extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)fn vs=Some(body,(ls,sh)) /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\t=empty_locals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-.
exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.

Local Theorem host_blob_installs_witness_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached QG.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
ret=ValWord si /\installed_witness_descriptors t si (w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run)
as(args & body & ls & shape & val & z & last & [= <-] & Look & _ & Call & _ & Cont & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One])))
by(vm_compute;reflexivity).
rewrite C in Look.
pose proof(Qo7.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>
destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call)
as(-> & Size & NewHeap & Bytes & Ceiling & NewScratch)
end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after_read:=st)in * end.
pose proof(proj1(path_mapped _ _ _ _ M Cont))as Code.
destruct(returned_tail_actual_state _ _ _ _ _ Tail)
as(vs & body' & ls' & sh' & finish & Args & Lookup & Read & ->).
assert(Actual:vs=[ValWord base;ValWord(n2w(LENGTH input))])
by(exact(f_equal(fun x=>match x with Some v=>v|None=>[] end)(eq_sym Args))).
subst vs.
assert(CallEntry:QJ.entry_call after_read (strlit "decode_stateless_input")
[RField 0(loc "inp");RField 1(loc "inp")] body' ls' sh').
{ eexists;split;[exact Args|split;[exact Lookup|]].
intro Zero;rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail.
rewrite Args,Lookup,Zero in Tail;discriminate Tail. }
assert(Visit:reached QG.entry_call start body' (set_locals ls'(dec_clock after_read))).
{ eapply reached_child;[exact Cont|eapply called_run;exact CallEntry]. }
assert(Decoder:FLOOKUP guest_table(strlit "decode_stateless_input")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decoder in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as BP LS RT;subst body' ls' sh'|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in * end.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *.
change(guest_input_length input)with(w2n(n2w(LENGTH input):word 64))in Bytes.
assert(P:has_word entry(strlit "p")base)by reflexivity.
assert(N:has_word entry(strlit "len")(n2w(LENGTH input)))by reflexivity.
change(w2n si<=2952790016)in Ceiling.
destruct(decoded_stateless_witness_rows start entry finish base (n2w(LENGTH input))si scratch si (w2n base)ret
M Visit NewHeap ltac:(lia) Ceiling ltac:(change(FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch));rewrite NewScratch;exact Sc)
(N.le_refl _)ltac:(lia)ltac:(change(w2n si<=4294967296);lia) P N Read)
as(Out & arr & count & Small & A & B & Rows & Older & Alloc).
split;[exact Out|exists arr,count].
exact(conj (conj Small(conj A(conj B(conj Rows Older)))) Alloc).
Qed.

Local Theorem host_decoder_installs_witness_descriptors input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached QG.entry_call start(function_body guestFn_decode_host_input)s ->
heap_ptr_at s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(function_body guestFn_decode_host_input,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
ret=ValWord si /\installed_witness_descriptors t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl Run)as(u & Pre & Tail).
assert(Visit:reached QG.entry_call start host_blob_binding u)
by(eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input(guestHostMemory input)s u Map(conj Oracle Host)Pre)as(O & H).
pose proof(host_precheck_globals s u (strlit "heap_ptr") (proj1 Map)Pre)as Heap.
pose proof(host_precheck_globals s u (strlit "ssz_offs") (proj1 Map)Pre)as Scratch.
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
exact(host_blob_installs_witness_descriptors input start u t base scratch ret M Visit
ltac:(unfold heap_ptr_at;rewrite Heap;exact Hp)ltac:(rewrite Scratch;exact Sc)
Low Fit Al O H (eq_trans Shared Dom)Tail).
Qed.

Local Theorem returning_input_call_witness_descriptors input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached QG.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(input_call,s)=(None,t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\installed_witness_descriptors t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
unfold input_call in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[pc [ls shape]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Call;[destruct exit|];
try lazymatch type of Run with (Some _,_)=(None,_)=>discriminate Run end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input")[]pc ls shape)
by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Call with evaluate(_,?en)=_=>
assert(Visit:reached QG.entry_call start pc en)
by(eapply reached_child;[exact At|eapply called_run;exact Entry])
end.
rewrite C in L;pose proof(Qo7.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L)as ->.
lazymatch type of Call with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>
destruct(host_decoder_installs_witness_descriptors input start en u base scratch rv M Visit
Hp Sc Low Fit Al Oracle Host Dom Call)as(-> & Descs)
end.
destruct(negb _)in Run;[discriminate Run|].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Descs].
- destruct(bool_decide _)in Run;[|discriminate Run].
destruct(FLOOKUP _ _)in Run;[|discriminate Run].
destruct(_ && _)%bool in Run;[|discriminate Run].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact Run].
Qed.

Theorem installed_input_witness_rows input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)input_call s ->
evaluate(input_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\installed_witness_descriptors t si(w2n base).
Proof.
intros D At Run;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base(initial_ssz_offset_literal _ _ D)eq_refl At)
as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At)as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input)by exact(eq_trans Ffi(entry_ffi_decls _ _ _ D)).
exists base;split;[exact Hp|].
exact(returning_input_call_witness_descriptors input start s t base scratch M At Hp Sc Low Fit Align
ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D))Run).
Qed.
End QbBF.

Module QamN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU QkU QaT QgP QbP QdS QbV QQ.
Import QT.
Import Qhn QaB QjG Qiv Qig.
Import Qkn Qhc QJ QkQ QgJ Qk2 QjO Qi5 Qje Qhg QaF QcG.
Local Opaque evaluate.
Import Qg7 Qau Qez.
Import Ast.
Import Qda Qgb Qj6.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ QiY QlD Qkp QaI QeR QdQ.
Import asm.
Import QkV Qaj QaC Qaq Qa8.
Import Ql5 Qmv.
Import Qgt Qa0 Qa1 Qig Qd0 Qci QjD Qag Qjh.
Import Qa6 QZ.
Import Qer QlZ QlT Qld.
Import Parameters.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Local Opaque guest_table.
Import QlO Qmn QhJ.
Import QmI.
Local Opaque guest_table.
Import Ql8 Qj0 Qeh QaW.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QaL QjY Qmq Qax.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qay Qbc Qap Qie QbU Qit Qkr QG QcH Qak Qav.
Import QbR Qjl Qjs.
Import QhL Qan QaP QcB Qcx.
Import Qe9 QgY Qoi Qbh.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcB.
Import Parameters.
Import Qcx Qnd QaP Ql4 QnQ.
Import Qan QbR Qjl Qjs Qay.
Import Qaa Qad Qae Qrs QGp QhO Qgg QuT Qn2.
Import alignment.
Import QmK Qap Qie QcH.
Import QBm Qao QaN QbU Qjr Qcl.
Import QgU QdF.
Import Qwl Qbb QhN QcT.
Example block_digit_init_exclusion:
forallb(excluded_entry block_allocation_mark after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_digit_block_record {F} a b (s dest:state 64 F) p:
code s=guest_table ->block_allocation_mark(Seq a b)=false ->excludes_site block_allocation_mark after_init_name a=true ->block_allocation_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ block_digit_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem block_record_digit_workspace {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)workspace_key=Some(ValWord(n2w 0)) ->
block_allocation_mark p=true ->reached QG.entry_call s p u ->
exists ws,FLOOKUP(globals u)workspace_key=Some(ValWord ws) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_block_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_block_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_block_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_digit_block_record (discard "ssz_init" []) _ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_digit_block_record (discard "mpt_init" []) _ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_digit_block_record workspace_start _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e)) by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(before_workspace_arenas _ _ None Ma (first_initializer_arenas entry a M Base Mem) Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),
(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split;[exact(Stable p u T6)|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed & _).
refine(runtime_heap_floor after_workspace f (w2n ws+640) Cf _ block_allocation_mark (proj2 block_record_floor_checks)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QamN.

Module QbuI.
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
Import QT QN Qad Qae QbU QaA QQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaB7 QaW Qa1.
Import list.
Import QaM9 QJ Qah Qie Qay Qjr Qce Qcx Qnd QcB QaN QbR QcX Qan Qao ProtectedGlobal QbH QaL Qau.
Import extra.
Import Parameters.
Import QhY Qit Qkr QbV Qax Qp1 Qbc QG Qa1 Qlk Qao.
Import QcJ QxL Qap QbU.
Import QgU QtF Qjl Qnd.
Import QbBx.
Import QbON Qad3.
Import Qb8r QhN QcT QamN.
Import Qbb.
Example workspace_excludes_decoder:
List.forallb(excluded_entry decode_mark after_init_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_decoder_workspace {F} b(s u:state 64 F)p:code s=guest_table ->decode_mark p=true ->
reached(Seq workspace_start b)s p u ->exists t,evaluate(workspace_start,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ workspace_excludes_decoder workspace_start _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem input_digit_workspace {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
decode_mark p=true ->reached QG.entry_call start p u ->
exists ws,heap_ptr_at(startup_mpt_state start)ws /\FLOOKUP(globals u)workspace_key=Some(ValWord ws) /\allocated_through(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry p u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_input_key first_initializer _ entry u p (proj1 M0) eq_refl Mark Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_input_key sha_start _ a u p (proj1 Ma) eq_refl Mark T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_input_key sponge_start _ b u p (proj1 Mb) eq_refl Mark T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_input_key mpt_ssz_start _ c u p (proj1 Mc) eq_refl Mark T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_input_key mpt_start _ d u p (proj1 Md) eq_refl Mark T4) as(e & Mpt & T5).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Me.
change(reached(Seq workspace_start after_workspace)e p u)in T5.
destruct(before_decoder_workspace _ e u p (proj1 Me) Mark T5)as(f & Init & T6).
assert(Before:evaluate(before_workspace,a)=(None,e))by(unfold before_workspace;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(before_workspace_arenas _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),(startup_preserves_workspace first_initializer entry a (proj1 M) eq_refl Mem);exact Zero. }
destruct(install_workspace e f ws (proj1 Me) H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(mapped_preserved _ _ _ _ Init Me)as Mf.
refine(runtime_heap_floor after_workspace f (w2n ws+640)(proj1 Mf) _ decode_mark (proj2 input_key_checks) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(exists(heap_next ws(n2w 640));auto) p u T6 Mark).
intros z y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_workspace f _ _ (proj1 Mf) ltac:(vm_compute;reflexivity) Visit)as Ex.
destruct z;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QbuI.

Module QbFK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9g Qag QaON Qabq QaOO QaL QgZ Qau QaT QaB.
Import Qat Q9h Qaag Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabp Q8d Q9f Qaf QZ Qe6 Q4F QQO.
Import QbQ QSb.
Import QaQI Qa31 Qa1r QaNP QaSB Qa32 QaK8.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahy QafD QlN Qabn Qagc QAw Qo7.
Import QaEi QaiU QahS QahR QafR Qahx Qlk Qlx Qm1 Qnt.
Import Qbdk Qamy Qajr QajS Qad3 Qaii Qahd Qak Qav QN1 Qxl QMu Qbc QasE Qata Qah QaW Qa0.
Import Qbfd Qbfe Qatp QBm QaK8 Qatq Qaqu QauO QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg8 Qane QanF Qam2.
Import Qbg9 QbU Qap Qax.
Import Qbjh QhY Qah QaA.
Import Qbha QaY3 QaWp Qbhb Qbr QcJ QaKs QbBF QbuI QhN.
Theorem setup_attempt_descriptors input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,sourceBase<=lo /\valid_input_witness_rows b si arr count lo /\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Dec (path_mapped _ _ _ _ M At)) as Mc.
destruct(installed_decoder_descriptors input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=heap_next si(n2w 96))in *.
destruct(installed_decoder_hash_inputs input ctxt s0 k d c D At Dec) as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold heap_ptr_at in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold heap_ptr_at in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:allocated_through(w2n fin)(globals c)) by(exists fin;split;[exact Hfin|lia]).
destruct(setup_runs_payload_hash c u p si (w2n fin) Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh) as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(reached_keeps_key _ _ Post after_decode c payload_hash_call h (proj1 Mc) eq_refl Rh)) as Sh.
pose proof(main_hash_protects_decoded_words h t si root (heap_next root(n2w 32)) scratch Mh Heap Hi Sih Rth (eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(heap_next root(n2w 32)));lia) ltac:(rewrite Mem;apply(request_hash_heap_weaken _ _ fin);[lia|exact Layout]) Hash) as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(installed_decoder_reservation input ctxt s0 k d c D At Dec) as(base' & Hb' & hp' & G' & Span & _).
unfold heap_ptr_at in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(heap_ptr_at c hp') in G';unfold heap_ptr_at in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin) in Span.
assert(A:allocated_through (N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase) by exact(Qav.declaration_base _ _ _ D).
destruct(decoded_hash_workspace start d c h t base M Base At Dec Rh Hash Hp) as(AtArena & Sponge & FrontSi & BaseCap).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Dec) as(bb & PtrB & _ & _ & _ & Gap).
unfold heap_ptr_at in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite frame_slot_offset in Gap by(change(w2n heap_limit) with 2952790016 in BaseCap;change(dimword 64) with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n heap_limit) by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(heap_next_room si(n2w 96) ltac:(lia) ltac:(rewrite word_sub_w2n;[change(96<=w2n heap_limit-w2n si);lia|apply WORD_LS;lia])) as Space;
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Space;lia. }
assert(HsiT:has_word t(strlit "si")si)by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Sih).
pose proof(mapped_preserved _ _ _ _ Hash Mh)as Mt.
destruct(setup_forwards_verify_call _ t u p si(proj1 Mt) HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+ split.
* destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.
* split;[lia|split].
{ intros digits Before.
destruct(input_digit_workspace start d input_call M Base (declared_workspace_zero _ _ D) eq_refl At)
as(w & Startup & _ & limit & DigitHeap & Fits & _).
unfold heap_ptr_at in Before,Startup;rewrite Before in Startup;injection Startup as <-.
rewrite Hp in DigitHeap;injection DigitHeap as <-;lia. }
destruct(installed_input_witness_rows input ctxt s0 k d c D At Dec)
as(original & Origin & _ & arr & count & Rows & top & Top & Fit).
unfold heap_ptr_at in Origin;rewrite Hp in Origin;injection Origin as <-.
rewrite Hfin in Top;injection Top as <-;fold si in Rows.
exists (w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia. }
split;[|lia].
apply(valid_input_witness_rows_frame c b si arr fin count (w2n base) ltac:(lia) ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End QbFK.

Module Qcut.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBm Qay Qaa Qlk Qab Qo7 Qbc Qbq.
Import QaKs QY Qci QJJ Qc9.
Import QaLT Qad.
Import Qly QcD QaC Qag Qbp QaM QQ QaI Quy.
Import Qaah Qcp QkO.
Import QpF Qau Qcc.
Import Qbom QiT QLF.
Import Qbq7.
Import Qa2G QgO Q13 QaET QaA QaT QayQ Qax Qat.
Import Parameters.
Import QbxI QZ.
Import QadT QbBq QbbB Qcy QeF QaA Qgt QaW ProtectedGlobal QaM Qau QyT Qab Qa1 Qao.
Import alignment.
Import Qbc7 QOA.
Import QbJZ Qyi QdQ.
Import QbgZ QaB Qag.
Import QbiY.
Theorem validated_headers_preserve_cell {F}(s t:state 64 F) hp fp sp st pad a ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hp ->
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
exists end_,w2n hp<=w2n end_ /\arena_pointers t end_ fp sp /\ordered_arenas end_ fp sp /\memory t a=memory s a.
Proof.
intros M P O St Pad As Ap S B Low E;destruct(returning_header_count _ _ _ E) as(n & N & Cap).
destruct(allocated_header_arrays s t n hp ret (proj1 M) N (proj1 P) (proj1(proj2 O)) E)
as(b & last & Body & Mem & Hs & Hashes & Nb & Ph & _ & Hroom & Droom & Limit & Cb & Db & Gb & End).
set(hashes:=heap_next hp(n2w(w2n n*8+8))) in *;set(top:=heap_next hashes(n2w(w2n n*32+32))) in *.
assert(Mb:mapped b) by(split;[exact Cb|rewrite Db;exact(proj2 M)]).
assert(Keep:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gb,!FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pb:arena_pointers b top fp sp).
{ split;[exact Ph|];split;rewrite Keep by discriminate;apply P. }
assert(Ob:ordered_arenas top fp sp).
{ destruct O as(Base & Hi & Fp & Sp & Hsp & Ah & Af & Asp);change(w2n top<=scratchStart) in Limit.
repeat split;try assumption;try lia;apply aligned_align. }
assert(Nc:has_word b(strlit "n")(n2w(w2n n))) by(rewrite n2w_w2n;exact Nb).
destruct(parsed_header_array_frame b last hp hashes top fp sp (w2n n) st pad a ret Mb Pb Ob Hs Hashes Nc Cap
ltac:(rewrite Keep by discriminate;exact St) ltac:(rewrite Keep by discriminate;exact Pad) As Ap S B Low Hroom Droom Body)
as(fin & Grow & Pf & Of & Saved).
unfold memory_globals in End;injection End as Mt Gt.
exists fin;split;[lia|];split;[unfold arena_pointers;rewrite Gt;exact Pf|];split;[exact Of|rewrite Mt,Saved,Mem;reflexivity].
Qed.
End Qcut.

Module Qcuu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBm Qay Qaa Qlk Qab Qo7 Qbc Qbq.
Import QaKs QY Qci QJJ Qc9.
Import QaLT Qad.
Import Qly QcD QaC Qag Qbp QaM QQ QaI Quy.
Import Qaah Qcp QkO.
Import QpF Qau Qcc.
Import Qbom QiT QLF.
Import Qbq7.
Import Qa2G QgO Q13 QaET QaA QaT QayQ Qax Qat.
Import Parameters.
Import QbxI QZ.
Import QadT QbBq QbbB Qcy QeF QaA Qgt QaW ProtectedGlobal QaM Qau QyT Qab Qa1 Qao.
Import alignment.
Import Qbc7 QOA.
Import QbJZ Qyi QdQ.
Import QbgZ QaB Qag.
Import QbiY.
Import Qa7X QaLT Qcut QZ QaN.
Import Qap Qie Qah QbU.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys :
keeps_key (strlit "keccak_st") after_keccak_init headers_body &&
keeps_key (strlit "keccak_pad") after_keccak_init headers_body = true.
Proof. vm_compute;reflexivity. Qed.
End Qcuu.

Module Qbl6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBm Qay Qaa Qlk Qab Qo7 Qbc Qbq.
Import QaKs QY Qci QJJ Qc9.
Import Qa7X QlF.
Definition headers_body:=function_body guestFn_validate_headers.
Definition headers_result_shape:=Comb [One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh") headers_result_shape (strlit "validate_headers")
[header_load(strlit "si")72;header_load(strlit "si")80] headers_after.
Proof. reflexivity. Qed.
Import QaWp Qbr QaLT Qa7X.
Lemma setup_reads_payload {F}(s u:state 64 F) p si pl:
reached attempt_body s p u ->tail_marker p=true ->
has_word s(strlit "si")si ->memory s si=panSem.Word pl ->
let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u /\has_word v(strlit "pl")pl /\has_word v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>
destruct(scalar_load_word _ _ _ H) as(ptr & ->);
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 0) Si) H) as X;
rewrite(proj1 WORD_ADD_0),M in X;injection X as <- end.
split;[|split;[apply bind_same|apply bind_other;[discriminate|exact Si]]].
destruct(reach_first _ _ _ _ Tail) as[(<- & _)|(a & t & Step & More)];[discriminate Mark|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ More) as[(<- & _)|(q & z & Impossible & _)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn [evaluate_body] in H;injection H as <- end;exact More.
Qed.
Theorem setup_passes_headers {F}(s u:state 64 F) p si:
code s=guest_table ->has_word s(strlit "si")si ->
reached attempt_validation s p u ->tail_marker p=true ->
exists arr n en mid ret,
gas_cell s si 72=panSem.Word arr /\gas_cell s si 80=panSem.Word n /\w2n n<=256 /\
code en=code s /\memaddrs en=memaddrs s /\memory en=memory s /\globals en=globals s /\has_word en(strlit "arr")arr /\has_word en(strlit "n")n /\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl) as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & _) end.
cbn [extra.OPT_MMAP] in Args.
destruct(eval s(header_load(strlit "si")72)) as[a|] eqn:A;[|discriminate Args].
destruct(eval s(header_load(strlit "si")80)) as[b|] eqn:B;[|discriminate Args].
destruct(scalar_load_word _ _ _ A) as(arr & ->);destruct(scalar_load_word _ _ _ B) as(n & ->);injection Args as <-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> & Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;
destruct(returning_header_count _ _ _ E) as(v & V & Le);
change(Some(ValWord n)=Some(ValWord v)) in V;injection V as <- end.
split;[exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Si) A)|].
split;[exact(read_cell_word _ _ _ _ (increment_eval _ _ _ _ Si) B)|].
repeat split;assumption || reflexivity.
Qed.
End Qbl6.

Module Qbox.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBm Qay Qaa Qlk Qab Qo7 Qbc Qbq.
Import QaKs QY Qci QJJ Qc9.
Import QaLT Qad.
Import Qly QcD QaC Qag Qbp QaM QQ QaI Quy.
Import Qaah Qcp QkO.
Import QpF Qau Qcc.
Import Qbom QiT QLF.
Import Qbq7.
Import Qa2G QgO Q13 QaET QaA QaT QayQ Qax Qat.
Import Parameters.
Import QbxI QZ.
Import QadT QbBq QbbB Qcy QeF QaA Qgt QaW ProtectedGlobal QaM Qau QyT Qab Qa1 Qao.
Import alignment.
Import Qbc7 QOA.
Import QbJZ Qyi QdQ.
Import QbgZ QaB Qag.
Import QbiY.
Import Qa7X QaLT Qcut QZ QaN.
Import Qap Qie Qah QbU.
Local Opaque guestAst evaluate functions.
Import Qcuu QhY Qbl6 Qbr Qa2M.
Theorem setup_header_workspace {F}(s u:state 64 F) p si pl high st pad out:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->has_word s(strlit "pl")pl ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->
reached Qa7X.attempt_validation s p u ->tail_marker p=true ->
exists v,reached QaLT.headers_after v p u /\mapped v /\database_workspace v high st pad out /\
has_word v(strlit "si")si /\has_word v(strlit "pl")pl /\
forall a,w2n si<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M ((hp & fp & sp & P & O) & (other & Ptr & Floor & Cap) & St & Pad & Out) Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P) in Ptr;injection Ptr as <-.
destruct(setup_passes_headers s u p si (proj1 M) Si Path Mark) as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en) by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:arena_pointers en hp fp sp) by(unfold arena_pointers;rewrite G;exact P).
pose proof(fun a L R Top=>validated_headers_preserve_cell en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) As Ap L R Top Run) as Keep.
destruct(Keep si S B ltac:(lia)) as(fin & Grow & Pf & Of & SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(mapped_preserved _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart) in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _) headers_scratch_keys) as(Ks & Kp).
destruct(proj1(andb_true_iff _ _) checked_scratch_keys) as(Ts & Tp).
split;[etransitivity;[exact(run_keeps_key _ _ Ts (_,en) (proj1 Me) Ks _ _ Run)|cbn [snd];rewrite G;exact St]|].
split;[etransitivity;[exact(run_keeps_key _ _ Tp (_,en) (proj1 Me) Kp _ _ Run)|cbn [snd];rewrite G;exact Pad]|].
etransitivity;[exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me) eq_refl _ _ Run)|cbn [snd];rewrite G;exact Out]. }
split;[apply bind_other;[discriminate|exact Si]|];split;[apply bind_other;[discriminate|exact Pl]|].
intros a Low High;destruct(Keep a ltac:(lia) ltac:(lia) ltac:(lia)) as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qbox.

Module QdaJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgZ QaI Qcy QaC Qba QaM Qhf Qaj Q7T QaVh.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa7Y QaBB QQO Qa3Y QaYX.
Import QaT Qau Qco.
Import QaEg QaDa Qgu QawB Q3d.
Import Q6t Qboo QaJb QJ Qaa.
Import QblK.
Lemma store_offset_interval {F} keys:forall off tail (s t:state 64 F) scratch (v:string->word 64) ret,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
(forall k,In k keys ->has_word s(strlit k)(v k)) ->
w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->
evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\globals u=globals s /\scratch_values(memory u)scratch off(map v keys) /\
(forall a,w2n a<w2n scratch+off \/ w2n scratch+off+8*N.of_nat(List.length keys)<=w2n a ->memory u a=memory s a) /\
(forall root start,reached root start (store_payload_offsets off keys tail)s ->reached root start tail u) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(return_after_store _ _ _ _ _ _ E) as(b & Put & Run).
destruct(stored_word s b _ (loc k) _ (v k) (scratch_field_address s scratch off G)(L k (or_introl eq_refl)) Put) as(_ & W & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
cbn [List.length] in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G) ltac:(intros key K;unfold has_word;rewrite Loc;apply L;right;exact K) ltac:(lia) Run)
as(u & Lu & Gu & Fields & Prev & Site & Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off) by(apply frame_slot_offset;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by(left;lia);exact W|exact Fields]|].
split;[|split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body]].
intros a B;cbn [List.length] in B;rewrite Nat2N.inj_succ in B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n) in Eq;lia.
Qed.
End QdaJ.

Module Qcuv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QblK QcJ5 Q8d Qadn QaA Qgt Qbp Qag Qab Qau.
Import QaSB QdaJ.
Theorem checked_request_frame {F}(start s t:state 64 F) scratch lo vh rq len ret:
mapped start ->reached QG.entry_call start payload_offsets_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->
has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")vh ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")len ->
evaluate(payload_offsets_site,s)=(Some(panSem.Return ret),t) ->
exists b,reached QG.entry_call start input_payload_binding b /\evaluate(input_payload_binding,b)=(Some(panSem.Return ret),t) /\
locals b=locals s /\globals b=globals s /\w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len /\(forall addr,w2n scratch+24<=w2n addr ->memory b addr=memory s addr).
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite request_offset_instructions in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl") then lo else if bool_decide(k="o_vh") then vh else rq).
assert(V:forall k,In k new_request_offsets ->has_word s(strlit k)(v k)) by(intros k [<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(store_offset_interval new_request_offsets 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia) E)
as(c & Lc & Gc & (E0 & E1 & E2 & _) & Keep & Path & Run).
destruct(returning_sequence check_request_offsets input_payload_binding _ _ _ eq_refl Run) as(b & Check & Body).
pose proof(Path _ _ Site) as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc)) as C.
assert(R:reached QG.entry_call start input_payload_binding b) by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(request_interval_order c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc) ltac:(unfold has_word;rewrite Lc;exact Len) E0 E1 E2 Check) as(A & B & D).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) check_request_offsets eq_refl c b _ C Check) as Clean.
assert(Lb:locals b=locals c) by(destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I) as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|];split;[exact A|];split;[exact B|];split;[exact D|].
intros addr High;rewrite(f_equal fst Clean:memory b=memory c);apply Keep;right;change(w2n scratch+0+24<=w2n addr);lia.
Qed.
End Qcuv.

Module Qcuw.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast GasLimit.
Import Qoq Qc9 Qow Qci QJJ Qem QaL QJ Qcy Qda QN QT QgZ QaC QaI Qaj QU QY Qag Qfn.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition decoder:=function_body guestFn_decode_payload.
Definition gas_store:=Store(increment(strlit "pl")(n2w 88)) gas_expression.
Definition field_mark(p:prog 64):=match p with Seq(Store(Op Add [Var Local k;panLang.Const off]) _) _=>
bool_decide(k=strlit "pl" /\ off=n2w 88)|_=>false end.




Fixpoint protects_field (key:mlstring) (slot:word 64) (p:prog 64):bool:=
match p with
| Seq(Store(Op Add [Var Local k;panLang.Const off])(Op _ _)) q=>
bool_decide(k=key /\ off<>slot) && protects_field key slot q
| panLang.Return(Var Local k)=>bool_decide(k=key)
| _=>false end.
End Qcuw.

Module QaUr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9g Qag QaON Qabq QaOO QaL QgZ Qau QaT QaB.
Import Qat QaNP Q9h Qaag Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabp Q8d Q9f Qaf QZ Qe6 Q4F QQO.
Import QbQ QSb.
Import QaQI Qow Qoq Qaj QlF QaC.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbxH Qak Qlk Qxl.
Import QHM QbOx QlN QbJ0 Qb7P QaSB QaI Qae.
Import QbJ4 Qcuv Qadn QaL Q8c Qaj Qb7 QaiT QgZ QaNP Qaf Qa5 Qab.
Local Opaque guestAst evaluate_decls.
Import Qcuw Qa7Y Q7T Q6t QaC QY Qc9 Qco.
Import QjY Qcc Qgt Qbp Qag QQO.
Definition gas_check_body:=function_body guestFn_check_gas_limit.
Definition delta_checks:=match gas_check_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma passing_zero_return_guard {F} g tail(s t:state 64 F) v:v<>ValWord(n2w 0) ->
evaluate(Seq(If g(panLang.Return(panLang.Const(n2w 0))) panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros NZ E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| | ]|] eqn:Test;try discriminate E.
destruct(bool_decide(w=n2w 0)) eqn:Z;cbn [negb] in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip) in E;auto.
- rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;try discriminate E;exfalso;apply NZ;congruence.
Qed.


Definition udiv_tail:=match function_body guestFn_udiv with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma udiv_nonzero_frame {F}(s t:state 64 F) ret a b:code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->b<>n2w 0 ->
evaluate(function_body guestFn_udiv,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C A B NZ E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite A,B in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,udivmod_declaration in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(nonzero_division_data en z _ b C eq_refl NZ Call) as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound udiv_tail eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail) as R end.
exact(eq_trans R D).
Qed.
Theorem gas_check_frame {F}(s t:state 64 F) parent ret:code s=guest_table ->has_word s(strlit "parent_gas_limit")parent ->
evaluate(gas_check_body,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C P E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udiv,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(udiv_nonzero_frame en z v parent (n2w 1024) C eq_refl eq_refl ltac:(discriminate) Call) as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(read_only_sound no_reads no_reads_sound delta_checks eq_refl en last _ (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) Tail) as R end.
exact(eq_trans R D).
Qed.
End QaUr.

Module QcLI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBm Qay Qaa Qlk Qab Qo7 Qbc Qbq.
Import QaKs QY Qci QJJ Qc9.
Import QaLT QbBy Qaj QqR QlF.
Import Qbdh QaUr Qae.
Definition gas_limit_args:= [header_load(strlit "pl")88;header_load(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _ (Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
End QcLI.

Module QcLJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBm Qay Qaa Qlk Qab Qo7 Qbc Qbq.
Import QaKs QY Qci QJJ Qc9.
Import QaLT QbBy Qaj QqR QlF.
Import Qbdh.
Definition layout_view {F} (s:state 64 F) l g :=
(FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->
strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path (b:prog 64) :=forall F(s u:state 64 F)p,
code s=guest_table ->reached b s p u ->transaction_array_mark p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(reach_first _ _ _ _ R) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark) as(v & V & H) end.
exists v;split;[exact V|];intros l g N P B G;rewrite (H l g N P B G);destruct Ne as [->| ->];unfold layout_view;cbn [set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QcLJ.

Module QbKi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBm Qay Qaa Qlk Qab Qo7 Qbc Qbq.
Import QaKs QY Qci QJJ Qc9.
Import QaLT QbBy Qaj QqR QlF.
Import Qbdh.
Import QaWp Qbr QcLJ.
Definition setup_suffix {F}(a b:prog 64)(s:state 64 F) p u:
tail_marker(Seq a b)=false ->code s=guest_table -> excludes_site tail_marker outside_array_callers a=true ->
reached(Seq a b)s p u -> tail_marker p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros Off C X Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & z & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ setup_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
Definition setup_gas_layout_path (b:prog 64) :=forall F(s u:state 64 F)p,
code s=guest_table ->reached b s p u ->tail_marker p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma setup_layout_decl k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->setup_gas_layout_path b ->setup_gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(reach_first _ _ _ _ R) as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark) as(v & V & H) end.
exists v;split;[exact V|];intros l g N P B G;rewrite (H l g N P B G);destruct Ne as [->| ->];unfold layout_view;cbn [set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma setup_layout_prefix a b:tail_marker(Seq a b)=false ->excludes_site tail_marker outside_array_callers a=true ->
(forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->
setup_gas_layout_path b ->setup_gas_layout_path(Seq a b).
Proof.
intros Off X Keep Next F s u p C R Mark;destruct(setup_suffix _ _ _ _ _ Off C X R Mark) as(z & E & Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C) Tail Mark) as(v & V & H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans (H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma setup_layout_global k e b:(k=strlit "block_hashes" \/ k=strlit "block_hashes_n") ->setup_gas_layout_path b ->setup_gas_layout_path(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply setup_layout_prefix;[reflexivity|reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as <-.
intros l g N Fresh B G;destruct Ne as [->| ->];unfold layout_view;cbn [set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma setup_layout_guard a b:tail_marker(Seq a b)=false ->excludes_site tail_marker outside_array_callers a=true ->is_raise_guard a=true ->setup_gas_layout_path b ->setup_gas_layout_path(Seq a b).
Proof.
intros Off X G P;apply setup_layout_prefix;[exact Off|exact X| |exact P];intros F s t E;destruct(raise_guard_completed _ G _ _ _ E (or_introl eq_refl)) as(_ & ->);red;reflexivity.
Qed.
Theorem setup_header_gas_layout:setup_gas_layout_path headers_after.
Proof.
unfold headers_after,Qa7X.attempt_validation,attempt_body,function_body,guestFn_run_attempt;cbn iota.
apply setup_layout_decl;[auto|];apply setup_layout_guard;[reflexivity|reflexivity|reflexivity|];apply setup_layout_decl;[auto|].
apply setup_layout_global;[auto|];apply setup_layout_global;[auto|];apply setup_layout_guard;[reflexivity|reflexivity|reflexivity|];apply setup_layout_guard;[reflexivity|reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End QbKi.

Module QdaK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qex QBm Qay Qaa Qlk Qab Qo7 Qbc Qbq.
Import QaKs QY Qci QJJ Qc9.
Import QaLT QbBy Qaj QqR QlF.
Import Qbdh QaUr Qae.
Import Qbr QaWp QcLI QbKi.
Theorem setup_database_frame {F}(s u:state 64 F)p pl:
code s=guest_table ->has_word s(strlit "pl")pl ->
reached payload_gas_suffix s p u ->tail_marker p=true ->
exists v,reached db_bindings v p u /\memory v=memory s /\globals v=globals s /\has_word v(strlit "pl")pl /\ memaddrs v=memaddrs s /\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Path Mark;rewrite gas_limit_to_database in Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(b & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Clock) end.
cbn [gas_limit_args extra.OPT_MMAP] in Args;destruct(eval s(header_load(strlit "pl")88)) as[a|] eqn:A;[|discriminate Args];
destruct(eval s(header_load(strlit "parent")104)) as[b|] eqn:B;[|discriminate Args];injection Args as <-.
destruct(scalar_load_word _ _ _ A) as(lim & ->);destruct(scalar_load_word _ _ _ B) as(parent & ->).
assert(Fn:FLOOKUP guest_table(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(gas_check_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st) in * end.
match goal with Body:evaluate(gas_check_body,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(gas_check_frame en mid parent rv C eq_refl Body) as Data;
assert(Cb:code bound=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C));
assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv) by(unfold bound;cbn [set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity) end.
destruct(setup_suffix gas_ok_gate db_bindings bound p u eq_refl Cb eq_refl Tail Mark) as(v & Passed & R).
pose proof(fallthrough_raise_guard _ _ _ _ _ Passed) as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply bind_other;[discriminate|exact P]|idtac].
split;[match goal with Body:evaluate(gas_check_body,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body)) end|].
intros l Ne;unfold bound;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QdaK.

Module Qbro.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSo QRb QQg QTE QRl Qd0 QcR QbQ Qa0 Qgu Qg7 QaZ Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9g Qag QaON Qabq QaOO QaL QgZ Qau QaT QaB.
Import Qat Q9h Qaag Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabp Q8d Q9f Qaf QZ Qe6 Q4F QQO.
Import QbQ QSb.
Import QaQI Qa31 Qa1r QaNP QaSB Qa32 QaK8.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahy QafD QlN Qabn Qagc QAw Qo7.
Import QaEi QaiU QahS QahR QafR Qahx Qlk Qlx Qm1 Qnt.
Import Qbdk Qamy Qajr QajS Qad3 Qaii Qahd Qak Qav QN1 Qxl QMu Qbc QasE Qata Qah QaW Qa0.
Import Qbfd Qbfe Qatp QBm QaK8 Qatq Qaqu QauO QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg8 Qane QanF Qam2.
Import Qbg9 QbU Qap Qax.
Import QaKs Qa7X QaLT Qcuu.
Import Qbdh.

Import QcLI QcLJ QbKi QdaK Qa2M Qbr.
Theorem setup_after_headers_database {F}(h u:state 64 F)p si pl high st pad out:
mapped h ->database_workspace h high st pad out ->has_word h(strlit "si")si ->has_word h(strlit "pl")pl ->
reached QaLT.headers_after h p u ->tail_marker p=true ->
exists b,reached db_bindings b p u /\mapped b /\database_workspace b high st pad out /\has_word b(strlit "si")si /\has_word b(strlit "pl")pl /\memory b=memory h.
Proof.
intros M (Arena & Floor & St & Pad & Out) Si Pl Rest Mark.
destruct(setup_header_gas_layout _ h u p (proj1 M) Rest Mark) as(v & R & View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal (fun x=>fst(fst(fst x))) (View l (strlit "heap_ptr") N P ltac:(discriminate) ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal (fun x=>snd(fst(fst x))) (View (strlit "si") g ltac:(discriminate) ltac:(discriminate) B N)). }
pose proof(View (strlit "si")(strlit "heap_ptr") ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)) as Fixed.
pose proof(f_equal (fun x=>snd(fst x)) Fixed) as Mem;change(memory v=memory h) in Mem.
pose proof(f_equal snd Fixed) as Dom;change(memaddrs v=memaddrs h) in Dom.
assert(Cv:code v=guest_table) by(rewrite <-(reached_code _ _ _ _ R),(reached_code _ _ _ _ Rest);apply M).
assert(Pv:has_word v(strlit "pl")pl) by(unfold has_word;rewrite L by discriminate;exact Pl).
destruct(setup_database_frame v u p pl Cv Pv R Mark) as(b & Rb & Mb & Gb & Pb & Db & Lb).
exists b;split;[exact Rb|].
assert(Cb:code b=guest_table) by(rewrite <-(reached_code _ _ _ _ Rb),(reached_code _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ split.
- destruct Arena as(hp & fp & sp & (H & Fp & Sp) & A);exists hp,fp,sp;split;[unfold arena_pointers;rewrite Gb;repeat rewrite G by discriminate;auto|exact A].
- split;[destruct Floor as(hp & H & Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;auto. }
split;[unfold has_word;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|exact(eq_trans Mb Mem)].
Qed.
End Qbro.

Module Qbhc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJU QaA4 QOp QaF QdG QanP QaIr Qhx.
Import QaYU.
Import Parameters SourceSemantics.
Import QdQ Qhm QQ QqZ QtE Qd0 Qli QkT QTs QaB Qgu Qrz QcG QaM Qa0.
Import QaO Qa9U QZ.
Import QaVl QbbC Qa9V QtU QafS Qf4 Q4G.
Import Qbl0.
Import QY QJJ Qci QJ QanP.
Import Qa2L.
Import alignment.
Import QbKb Qae Qad QaQJ.
Import QbKc.
Import Q2v QbV Qax Qhn QjB QaN QdS QaW Qhm.
Import Qa2M.
Import QbKd QBm Qex Qbc Qay.
Import Qbr QaWp Qfm.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:
code s=guest_table ->tail_marker p=true ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->
exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q (set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(pc & b & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(excluded_body _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl) as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem setup_database_pair_frame {F}(s u:state 64 F)si n m high st pad out p:
mapped s ->database_workspace s high st pad out ->has_word s(strlit "si")si ->
gas_cell s si 48=panSem.Word(n2w n) ->n<1073741824 ->gas_cell s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->
w2n si+72<=high ->high<dimword 64 ->
reached(database_call_site(strlit "nodedb"))s p u ->tail_marker p=true ->
exists z,reached code_database_tail z p u /\mapped z /\database_workspace z high st pad out /\
(forall a,w2n si<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\
(forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u (strlit "nodedb") 40 _ p (proj1 M) Mark Path) as(pc & ls & rt & ret & t & Site & Run & Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x) in * end.
destruct(database_record_frame s t si 40 n (w2n si) high st pad out (strlit "nodedb") pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb & Wb & Keep & Loc).
assert(Sib:has_word b(strlit "si")si) by(unfold has_word;rewrite Loc by discriminate;exact Si).
assert(Code:gas_cell b si 64=panSem.Word(n2w m)).
{ unfold gas_cell;rewrite Keep;[exact M0| |];rewrite frame_slot_offset by lia;lia. }
destruct(setup_database_binding b u (strlit "codedb") 56 _ p (proj1 Mb) Mark Rest) as(q & ls2 & rt2 & rv & last & Call & End & Tail).
destruct(database_record_frame b last si 56 m (w2n si) high st pad out (strlit "codedb") q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)
as(Mz & Wz & Kept & Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End Qbhc.

Module Qboy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJU QaA4 QOp QaF QdG QanP QaIr Qhx.
Import QaYU.
Import Parameters SourceSemantics.
Import QdQ Qhm QQ QqZ QtE Qd0 Qli QkT QTs QaB Qgu Qrz QcG QaM Qa0.
Import QaO Qa9U QZ.
Import QaVl QbbC Qa9V QtU QafS Qf4 Q4G.
Import Qbl0.
Import QY QJJ Qci QJ QanP.
Import Qa2L.
Import alignment.
Import QbKb Qae Qad QaQJ.
Import QbKc.
Import Q2v QbV Qax Qhn QjB QaN QdS QaW Qhm.
Import Qa2M.
Import QbKd QBm Qex Qbc Qay.
Import Qfm Qlf Qau Qa1 Qbdh QG.
Import QbKi Qbhc QeG QaWp Qbr Qwq QeW Qbb.
Theorem setup_state_init_layout {F}(s u:state 64 F)high p:
mapped s ->guest_arenas s ->allocated_through high(globals s) ->reached code_database_tail s p u ->tail_marker p=true ->
exists z,reached after_state_setup z p u /\mapped z /\locals z=locals s /\guest_arenas z /\allocated_through high(globals z) /\
forall a,sourceBase<=w2n a ->w2n a+8<=high ->memory z a=memory s a.
Proof.
intros M A Floor Path Mark;rewrite state_setup_shape in Path.
destruct(setup_suffix (discard "state_init" state_setup_args) after_state_setup s p u eq_refl (proj1 M) eq_refl Path Mark) as(z & Init & Rest).
exists z;split;[exact Rest|];split;[exact(mapped_preserved _ _ _ _ Init M)|].
destruct(ordinary_call_exit _ _ _ _ _ Init Logic.I) as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
split;[reflexivity|].
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
destruct(state_init_allocation_floor (set_locals ls(dec_clock s)) mid high val M A Floor Call) as(Az & Fz).
split;[exact Az|];split;[exact Fz|];intros a Lo Hi.
destruct Floor as(hp & Hp & Bound & Cap).
assert(F0:allocated_through(w2n a+8)(globals s)) by(exists hp;split;[exact Hp|lia]).
exact(state_init_preserves_input (set_locals ls(dec_clock s)) mid a val M A Lo F0 Call).
Qed.
Example setup_tail_spine:
forallb(excluded_entry tail_marker after_init_name)(functions guestAst)=true /\
checked_spine tail_marker after_init_name after_state_setup=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma setup_tail_state {F}(s t:state 64 F):
code s=guest_table ->reached after_state_setup s initialized_attempt_tail t ->s=t.
Proof.
intros C R;exact(spine_site_unique tail_marker after_init_name (proj1 setup_tail_spine) after_state_setup s s t initialized_attempt_tail (proj2 setup_tail_spine) C eq_refl (reached_root _ _) R).
Qed.
End Qboy.

Module QdaL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa91 Qch5 QaSF Qb8t QaVl QaYU QaIr Qhx Qag QctH QctG QjQ QhO QaT Qat QU QN QT QQ QaM QaW QaN QcR Qba QaQJ QY QaD QwD Qqp QcE Qae Qad.

Import QaFw.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma returned_registered_database_fill {F}(s t:state 64 F)
tab keys nodes order cap count arr st pad out lo hi ret:
mapped s ->node_database_index s tab keys nodes order cap 0 ->
allocated_through (w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
has_word s(strlit "n")count ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")arr ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->
bounded_witness_rows s arr(w2n count)lo hi ->
evaluate(database_fill,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & SeqRun & ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b))as[[r|]u]eqn:Loop in SeqRun.
{ injection SeqRun as Result _;subst r;exact(False_rect _ (byte_flow_sound row_loop eq_refl _ _ _ Loop)). }
assert(Tb:has_word b(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
pose proof(returned_witness_database_rows b u tab keys nodes order cap count arr st pad out lo hi
M (conj Index(or_introl eq_refl)) Heap Low An Ao (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) Tb
ltac:(apply bind_other;[discriminate|exact Arr])
St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Loop)as Registered.
pose proof(framed_sound(strlit "t")row_loop eq_refl b u None Loop Logic.I)as Fixed.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_)in SeqRun;[|discriminate];injection SeqRun as Value Final;subst ret z.
exact(conj eq_refl Registered).
Qed.

Local Example witness_table_constructor:
FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_registered_database_tail {F}(s t:state 64 F) tab cap count arr st pad out lo hi ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "cap")(n2w cap) ->has_word s(strlit "n")count ->has_word s(strlit "slice_arr")arr ->
2*w2n count+2<=cap<=4294967296 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->bounded_witness_rows s arr(w2n count)lo hi ->
evaluate(db_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr(w2n count)lo hi.
Proof.
intros M Hp Range Al Cp N Arr Bounds St Pad Out As Ap SeparatedRanges KeyFit Fits Rows Run.
rewrite database_fill_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & val & mid & z & Args & Lookup & Call & Fill & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M),witness_table_constructor in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st0)=_=>set(entry:=st0)in * end.
destruct(new_witness_database entry mid tab(w2n count)cap val M Hp Range Al eq_refl eq_refl Bounds Call)
as(-> & (keys & nodes & order & Index) & Old).
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)
by(rewrite w2n_n2w,N.mod_small,N.max_r;change(dimword 64)with 18446744073709551616 in *;lia).
destruct(constructor_storage_frontier entry mid tab(n2w 32)(n2w cap)(ValWord tab)
(proj1 M)Hp(proj2 Range)eq_refl eq_refl
ltac:(rewrite Cap;change((cap+1)*32<18446744073709551616);lia)Call)
as(ks & ns & os & frontier & Ks & Ns & Os & _ & An & Ao & Front & _ & Space).
rewrite Cap in Space.
assert(Layout:insertion_table_layout mid tab keys nodes order(n2w 0)32 32 cap).
{ destruct Index as[(_ & _ & L)|(pos & next & _ & B & _)];[exact(proj1 L)|lia]. }
destruct Layout as(_ & Low & _ & _ & _ & _ & _ & [_ K] & [_ N0] & _ & [_ O0]).
rewrite K in Ks;injection Ks as <-;rewrite N0 in Ns;injection Ns as <-;rewrite O0 in Os;injection Os as <-.
destruct(address_header_floor entry mid tab(ValWord tab)M Hp (proj2 Range)Call)
as(stop & Pstop & _ & Limit).
unfold heap_ptr_at in Front;rewrite Front in Pstop;injection Pstop as <-.
assert(Heap:allocated_through (w2n order+(cap+1)*8)(globals mid))by(exists frontier;auto).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in *.
assert(Tb:has_word b(strlit "t")tab)by apply bind_same.
assert(G:forall k,call_global_check k (preserves_key k 6)(function_body guestFn_htab_new)=true ->
FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Kc;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Kc entry mid _ (proj1 M)Call). }
assert(RowsB:bounded_witness_rows b arr(w2n count)lo hi).
{ apply(descriptor_rows_stay s b arr tab (w2n count)lo hi Fits Rows);intros a _ Before;exact(Old a Before). }
destruct(returned_registered_database_fill b z tab keys nodes order cap count arr st pad out lo hi ret
(mapped_preserved _ _ _ _ Call M)Index Heap ltac:(lia) An Ao
ltac:(apply bind_other;[discriminate|exact N]) Tb ltac:(apply bind_other;[discriminate|exact Arr])
ltac:(rewrite(G(strlit "keccak_st")eq_refl);exact St)
ltac:(rewrite(G(strlit "keccak_pad")eq_refl);exact Pad)
ltac:(rewrite(G(strlit "mpt_hash_scratch")eq_refl);exact Out)
As Ap SeparatedRanges KeyFit Fits (proj1 Bounds) ltac:(change(cap<18446744073709551616);lia) RowsB Fill)
as(Value & Final).
exact(conj Value Final).
Qed.


Theorem returned_registered_nodedb {F}(s t:state 64 F) tab count arr st pad out lo hi ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "n")(n2w count) ->count<1073741824 ->has_word s(strlit "slice_arr")arr ->
w2n arr+16*count<=w2n tab ->bounded_witness_rows s arr count lo hi ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
evaluate(function_body guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr count lo hi.
Proof.
intros M Hp Range Al N Small Arr Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run.
change(evaluate(Dec(strlit "cap")One(Const(n2w 4))(Seq db_capacity db_tail),s)=
(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & Body & ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s)in *.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(db_capacity,b))as[[r|]mid]eqn:Loop in Body.
{ injection Body as Val _;subst r;exact(False_rect _ (byte_flow_sound db_capacity eq_refl _ _ _ Loop)). }
destruct(witness_capacity_falls_through b mid count
ltac:(apply bind_other;[discriminate|exact N])(bind_same _ _ _)Small Loop)as(cap & Cp & Bounds & Count).
pose proof(read_only_sound(fun _=>false)(fun _ H=>False_rect _ ltac:(discriminate H))
db_capacity eq_refl b mid None (proj1 M)Loop)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals mid=globals s)in Gl.
assert(Width:w2n(n2w count:word 64)=count)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(count<18446744073709551616);lia]).
assert(Descs:bounded_witness_rows mid arr count lo hi)
by(unfold bounded_witness_rows,descriptor in *;rewrite Mem;exact Rows).
assert(ArrB:has_word b(strlit "slice_arr")arr)by(apply bind_other;[discriminate|exact Arr]).
assert(ArrM:has_word mid(strlit "slice_arr")arr)
by(unfold has_word;rewrite(framed_sound(strlit "slice_arr")db_capacity eq_refl b mid None Loop Logic.I);exact ArrB).
destruct(returned_registered_database_tail mid z tab cap(n2w count)arr st pad out lo hi ret
(mapped_preserved _ _ _ _ Loop M)ltac:(unfold heap_ptr_at;rewrite Gl;exact Hp)Range Al Cp Count
ArrM
ltac:(rewrite Width;exact Bounds)
ltac:(rewrite Gl;exact St)ltac:(rewrite Gl;exact Pad)ltac:(rewrite Gl;exact Out)
As Ap ltac:(rewrite Width;exact SeparatedRanges) KeyFit ltac:(rewrite Width;exact Fits)ltac:(rewrite Width;exact Descs)Body)as(V & Owned).
rewrite Width in Owned;exact(conj V Owned).
Qed.
End QdaL.

Module Qcux.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa2L QdaL QaSF Qad Qae QQ QJ QN QT QU Qba Qa0 QZ Qcy QY Qci QanP QJJ QbQ Qqp.

Import QaFw.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returned_registered_database_call {F}(s t:state 64 F)
(si arr tab st pad out:word 64) off n lo hi p ls rt ret:
mapped s ->has_word s(strlit "si")si ->
gas_cell s si off=panSem.Word arr ->gas_cell s si(off+8)=panSem.Word(n2w n) ->
n<1073741824 ->w2n arr+16*n<=w2n tab ->bounded_witness_rows s arr n lo hi ->
heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<n ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\owned_witness_database t tab arr n lo hi.
Proof.
intros M Si Ptr Count Small Fits Rows Hp Range Align St Pad Out As Ap SeparatedRanges KeyFit
(args & Args & Look & _) Run.
cbn [witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(header_load(strlit "si")off))as[x|]eqn:X in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ X)as(base & ->).
destruct(eval s(header_load(strlit "si")(off+8)))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ Y)as(count & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off)Si) X)as A.
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(off+8))Si) Y)as B.
change(gas_cell s si off=panSem.Word base)in A.
change(gas_cell s si(off+8)=panSem.Word count)in B.
rewrite Ptr in A;injection A as <-.
rewrite Count in B;injection B as <-.
injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u) in * end.
exact(returned_registered_nodedb entry t tab n arr st pad out lo hi ret
M Hp Range Align eq_refl Small eq_refl Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run).
Qed.
End Qcux.

Module Qcuy.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaFw Qa91 QaSF QbKc Qa2M Qa2L QanP QaN Qad Qae QQ QJ QN QT QU Qba Qa0 QZ Qcy QY Qci QbQ.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem code_database_retains_witness_owner {F}(s t:state 64 F)
(si tab descriptors codebase st pad out:word 64) n m lo hi p ls rt ret:
mapped s ->has_word s(strlit "si")si ->
heap_ptr_at s codebase ->sourceBase<=w2n codebase<=w2n heap_limit ->w2n codebase mod 8=0 ->
gas_cell s si 64=panSem.Word(n2w m) ->m<1073741824 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->
(0<n ->w2n st+200<=w2n descriptors /\w2n pad+136<=w2n descriptors /\w2n out+32<=w2n descriptors) ->
w2n descriptors+16*n<=w2n codebase ->
owned_witness_database s tab descriptors n lo hi ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args 56)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
owned_witness_database t tab descriptors n lo hi.
Proof.
intros M Si Hp Fit Align Count Small St Pad Out As Ap GapSt GapPad GapOut Separated Array Owner Entry Run.
assert(Keep:forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n codebase ->memory t a=memory s a).
{ intros a A B C D.
exact(proj1(proj2(returned_stored_database s t si 56 m codebase st pad out a p ls rt ret
M Si Count Small Hp Fit Align St Pad Out As Ap A B C D Entry Run))). }
pose proof Entry as(args & Args & Look & Fuel).
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(database_return_floor (set_locals ls(dec_clock s))t(w2n codebase)ret M
ltac:(exists codebase;split;[exact Hp|lia])Run)as Floor.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(owned_witness_database_keeps s t tab descriptors n lo hi codebase Owner Hp Floor Dom Endian).
- intros a Above Below;apply Keep;lia.
- destruct(owned_witness_database_lookup s tab descriptors n lo hi Owner)as(_ & Rows).
destruct(N.eq_dec n 0)as[->|Positive];[intros i Below;lia|].
destruct(Separated ltac:(lia))as(A & B & C).
apply(descriptor_rows_stay s t descriptors codebase n lo hi Array Rows).
intros a Above Below;apply Keep;lia.
Qed.
End Qcuy.

Module Qeu.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaL QaB Qat Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Lemma binding_returns_with_clock {F} root (start s t:state 64 F) key sh f args q ret:
reached root start (DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q (set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\clock t=clock last.
Proof.
intros At Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & mid & last & A & L & Get & End & Exit).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & Visit & Get1 & Post & End1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;split;reflexivity]]]]]].
Qed.
End Qeu.

Module Qbj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn QbG Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q2Y Qg5 Qi8.
Import alignment.
Import QcS Qcf Qei QcE QaD.
Import QaX.
Import Qgx.
Import Qar Qi9 QaJ Qb9.
Definition address_table tab a:=Build_table_instance tab 20 3 a.
Lemma instance_span {F}(s:state 64 F)hp r b n:instance_ready s hp r ->instance_segments r b n ->
w2n(table_address r)<=w2n b /\w2n b+n<=w2n hp.
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape)Seg.
assert(L:exists p,insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))p(table_bytes r)(table_stride r)(array_capacity(table_arrays_at r))).
{ destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(p & (Head & NodeEnd & OrdEnd) & Key & KeyEnd & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma instance_grow_floor {F}(s:state 64 F)hp stop r:instance_ready s hp r ->w2n hp<=w2n stop ->instance_ready s stop r.
Proof. intros(Base & Width & Wide & Min & Ak & An & Ao & End & R) Grow;split;[exact Base|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact R]]]]]]]]. Qed.
Lemma initial_address_instance {F}(s:state 64 F)hp tab owns:
empty_owned_table s hp tab 20 24 owns ->sourceBase<=w2n tab ->
exists a,instance_ready s hp(address_table tab a) /\apart_from owns(address_table tab a).
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep)Base.
exists(Build_table_arrays ks ns ord h);split;[|apply(proj2(apart_as_segments _ _));exact Sep].
split;[exact Base|split;[unfold table_key_width;auto|split;[change(8<=24);lia|]]].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;auto]]]]].
Qed.
Lemma block_address_instance {F}(s:state 64 F)hp bs tab owns:owned_block_read_layout s hp bs tab owns ->
exists a,instance_ready s hp(address_table tab a) /\apart_from owns(address_table tab a).
Proof.
intros(_ & _ & Low & Gap & _ & _ & Shape).
assert(Base:sourceBase<=w2n tab)by(change(w2n sponge_frontier)with 2701132496 in Low;unfold sourceBase;lia).
destruct Shape as[E|L];[exact(initial_address_instance _ _ _ _ E Base)|].
destruct(unpack_owned_table _ _ _ _ _ _ L)as(a & Contents & Sep);exists a;split;[|apply(proj2(apart_as_segments _ _));exact Sep].
split;[exact Base|split;[unfold table_key_width;auto|split;[change(8<=24);lia|exact Contents]]].
Qed.
Lemma address_instance_as_table {F}(s:state 64 F)hp tab a owns:
instance_ready s hp(address_table tab a) ->apart_from owns(address_table tab a) ->
empty_owned_table s hp tab 20 24 owns \/owned_heap_table s hp tab 20 24(separated_segments owns tab 24).
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & Shape) Apart;pose proof(proj1(apart_as_segments _ _)Apart)as Sep.
destruct Shape as[(L & Head & Root)|(p & q & R & Range & Twice)];[left|right].
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj L(conj Head(conj Root(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj R(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))).
Qed.
End Qbj.

Module QdaM.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.

Import Qgd QfE QbY.
Import Qaa QjC Qj9 Qka QhF QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfq QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qkg Qeb Qgh.

Import QiK QjN.

Import Qkh Qki.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjS Qei Qam Qe4.
Import QcQ Qdt QbG.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qb9 Qll QmO QkP Qj1.
Import Qrb Qbx QjB Qqh Qi8.
Import Qbw QaD.
Import QaJ.
Import QaA Qaj Qdl Qah Qt7 QiS.
Import Qpq Qb8 Qww Qg2.
Import Qa3 Qod QY.
Import QwK QwL.
Import Qab QwQ Qbu Qb7 Qwq Qem QaL QbU Qax QbV.
Import QchF Qbv QdZ.
Import Qb76 QdF.
Lemma trim_to_last_record {F}(s:state 64 F) base hi endp lastlo rows row:
records_in_order s base lastlo endp [row] ->
forall lo,records_in_order s base lo hi (rows++[row]) ->
w2n lo<=w2n endp /\records_in_order s base lo endp (rows++[row]).
Proof.
intros Last;induction rows as[|r rs IH];intros lo All.
- destruct Last as(t & stop & L & Rec & U & Tail).
destruct All as(t' & stop' & L' & Rec' & _).
destruct Rec as((D & Slot) & Size & Empty);destruct Rec' as((_ & Slot') & _).
rewrite Slot in Slot';injection Slot' as <-.
split;[lia|];exists t,stop;split;[exact L'|split;[exact(conj (conj D Slot)(conj Size Empty))|auto]].
- destruct All as(t & stop & Low & Rec & Bound & More).
destruct(IH stop More)as(Fit & Kept);pose proof(proj1(proj2 Rec))as Span.
split;[lia|];exists t,stop;exact(conj Low(conj Rec(conj Fit Kept))).
Qed.
Theorem state_init_tables_before_key {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base key,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord key) /\
sourceBase<=w2n base /\w2n base+80<=w2n(heap_next base(n2w 80)) /\
records_in_order t base (heap_next base(n2w 80)) key (block_rows++[account_index_table]).
Proof.
intros M A Run;destruct(state_init_record_tables s t ret M A Run)as(base & stop & B & Low & H & Align & Room & Tables).
destruct(state_init_table_before_key s t ret M A Run)as(owner & lo & key & Bind & K & Bound & Last).
rewrite B in Bind;injection Bind as <-.
destruct(trim_to_last_record t base stop key lo block_rows account_index_table Last _ Tables)as(High & Ready).
exists base,key;split;[exact B|split;[exact K|split;[exact Low|split;[|exact Ready]]]].
assert(Available:w2n(n2w 80:word 64)<=w2n (heap_limit-base)%w).
{ rewrite word_sub_w2n by(apply WORD_LS;lia);change(80<=w2n heap_limit-w2n base);lia. }
exact(heap_next_room base (n2w 80) ltac:(lia) Available).
Qed.
End QdaM.

Module QeH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdh QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qap Qdc.
Import Qb76 Qaz.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=
empty_owned_table s hp tab 20 24 no_segments /\w2n tab+88<=w2n(block_key_address bs) /\
empty_owned_table s (block_key_address bs) tab 20 24 no_segments.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:
bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->gas_cell t tab off=gas_cell s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E & Bound & Tight) Grow Dom Cells;split;[exact(empty_header_transport _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(empty_header_transport _ _ _ _ _ _ _ _ Tight (N.le_refl _) Dom Cells)]].
Qed.
Import Qb8 QdaM QbUH Qaz.
Definition initial_block_tables {F}(s:state 64 F) (bs:word 64):=
w2n bs+80<=w2n(heap_next bs(n2w 80)) /\w2n bs+80<=w2n(block_key_address bs) /\
records_in_order s bs (heap_next bs(n2w 80)) (block_key_address bs) (block_rows++[account_index_table]).
Lemma initial_block_tables_frame {F}(s t:state 64 F) bs:
initial_block_tables s bs ->memaddrs t=memaddrs s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n(block_key_address bs) ->memory t a=memory s a) ->
initial_block_tables t bs.
Proof.
intros (Low & Top & Rows) Dom Keep;split;[exact Low|split;[exact Top|]].
apply(records_in_interval s t _ _ _ _ Dom);[lia| |exact Keep|exact Rows].
intros r InR;assert(B:record_offset r+8<=80).
{ apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. } lia.
Qed.
Theorem initialized_attempt_block_tables input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->
exists bs hp,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\heap_ptr_at st hp /\
w2n(block_key_address bs)+64<=w2n hp /\initial_block_tables st bs.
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
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
pose proof(installed_initializer_arenas input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(state_init_tables_before_key _ _ _ Mi Ar Run)as(bs & key & G & K & Low & Start & Rows).
destruct(state_init_key_address _ _ _ Mi Ar Run)as(bs' & B2 & Addr);rewrite G in B2;injection B2 as <-;rewrite K in Addr;injection Addr as ->.
destruct(returned_initializer_key_floor start _ _ _ M (declaration_base _ _ _ D) E Run)as(w & Kw & stop & Ptr & Floor & Fits).
change(FLOOKUP(globals last)sk_key=Some(ValWord w))in Kw;rewrite K in Kw;injection Kw as <-.
pose proof Rows as(tab & endp & Below & Rec & End & _);pose proof(proj1(proj2 Rec)).
exists bs,stop;split;[exact G|split;[exact Ptr|split;[lia|split;[exact Start|split;[lia|exact Rows]]]]].
Qed.
End QeH.

Module Qa2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdp Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfq Qe4 Qgh QhF Qt2 QcO.
Import QcS Qcf Qe8 Qcr QaC QmU QmF Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import panLang.
Import QjZ Qei QbG Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam.
Import QdA QjZ Qe4 Qjq.
Import Qap QcN.
Import QU8 QWn QAn QbG Qey.
Import QVB Qi9.
Import QRS QWA.
Import Q2Y Qg5 Qi8.
Import alignment.
Import QcS Qcf Qei QcE QaD.
Import QaX.
Import Qgx.
Import Qar Qi9 QaJ Qb9.
Import Qbj Qdl Qa3 QeH.
Definition row_compatible r:=table_key_width(record_key_size r) /\8<=record_stride r /\record_stride r=8*(record_stride r/8).
Lemma block_row_compatible r:List.In r(block_rows++[account_index_table]) ->row_compatible r.
Proof. cbn[block_rows account_index_table app List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Lemma empty_row_instance {F}(s:state 64 F) tab stop row:
sourceBase<=w2n tab ->row_compatible row ->
empty_owned_table s stop tab(record_key_size row)(record_stride row)no_segments ->
exists item,table_address item=tab /\table_bytes item=record_key_size row /\table_stride item=record_stride row /\instance_ready s stop item.
Proof.
intros Base (Width & Wide & Eq)(ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _).
set(r:=Build_table_instance tab (record_key_size row)(record_stride row/8)(Build_table_arrays ks ns ord half)).
assert(Str:table_stride r=record_stride row)by exact(eq_sym Eq).
exists r;split;[reflexivity|split;[reflexivity|split;[exact Str|]]].
unfold instance_ready;rewrite Str;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(conj Min(conj Ak(conj An(conj Ao(conj End(or_introl(conj Layout(conj Head Empty)))))))).
Qed.
Fixpoint ordered_instances {F}(s:state 64 F)(lo hi:word 64)(items:list table_instance):Prop:=
match items with []=>w2n lo<=w2n hi |r::rs=>exists stop,w2n lo<=w2n(table_address r) /\
w2n(table_address r)+88<=w2n stop /\instance_ready s stop r /\ordered_instances s stop hi rs end.
Definition represents_block_row {F}(s:state 64 F)bs row item:=
leaf_table_slot s bs(record_offset row)(table_address item) /\table_bytes item=record_key_size row /\table_stride item=record_stride row.
Lemma record_instances {F}(s:state 64 F)bs hi rows:forall lo,sourceBase<=w2n lo ->
(forall row,List.In row rows ->row_compatible row) ->records_in_order s bs lo hi rows ->
exists items,List.Forall2(represents_block_row s bs)rows items /\ordered_instances s lo hi items.
Proof.
induction rows as[|r rs IH];intros lo Base Check Records;[exists [];split;[constructor|exact Records]|].
destruct Records as(tab & stop & Low & (Slot & Span & Empty) & Top & More).
destruct(empty_row_instance s tab stop r ltac:(lia) (Check r(or_introl eq_refl)) Empty)as(item & Addr & Size & Str & Ready).
destruct(IH stop ltac:(lia) ltac:(intros q Q;apply Check;now right) More)as(items & Reps & Ordered).
exists(item::items);split;[constructor;[unfold represents_block_row;rewrite Addr;auto|exact Reps]|].
exists stop;rewrite Addr;auto.
Qed.
Lemma ordered_extent {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->w2n lo<=w2n hi.
Proof. induction items as[|r rs IH];intros lo H;[exact H|destruct H as(stop & L & Span & _ & Tail);specialize(IH stop Tail);lia]. Qed.
Lemma ordered_instance_range {F}(s:state 64 F)hi items:forall lo r,ordered_instances s lo hi items ->List.In r items ->
exists stop,w2n lo<=w2n(table_address r) /\w2n stop<=w2n hi /\instance_ready s stop r.
Proof.
induction items as[|p ps IH];intros lo r H Member;[contradiction|];destruct H as(hp & L & Span & Ready & Tail).
destruct Member as[<-|M];[exists hp;exact(conj L(conj(ordered_extent _ _ _ _ Tail)Ready))|].
destruct(IH hp r Tail M)as(stop & Low & Top & Layout);exists stop;split;[lia|auto].
Qed.
Lemma ordered_rows_apart {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->forall r q,
List.In r items ->List.In q items ->table_address r<>table_address q ->apart_from(instance_segments q)r.
Proof.
induction items as[|p ps IH];intros lo H r q R Q Ne;[contradiction|].
destruct H as(hp & Low & Bound & Ready & Tail);destruct R as[<-|R],Q as[<-|Q];[contradiction| | |exact(IH hp Tail r q R Q Ne)].
- destruct(ordered_instance_range _ _ _ _ q Tail Q)as(stop & Bot & Top & I).
intros b n c k X Y;destruct(instance_span _ _ _ b n I X);destruct(instance_span _ _ _ c k Ready Y);right;lia.
- destruct(ordered_instance_range _ _ _ _ r Tail R)as(stop & Bot & Top & I).
intros b n c k X Y;destruct(instance_span _ _ _ b n Ready X);destruct(instance_span _ _ _ c k I Y);left;lia.
Qed.
Theorem ordered_instance_group {F}(s:state 64 F)lo hi hp items (owns:word 64->N->Prop):
ordered_instances s lo hi items ->w2n hi<=w2n hp ->
(forall b n,owns b n ->w2n b+n<=w2n lo \/w2n hi<=w2n b) ->instance_group s hp owns items.
Proof.
intros H End Apart;split;[|exact(ordered_rows_apart _ _ _ _ H)].
intros r InR;destruct(ordered_instance_range _ _ _ _ r H InR)as(stop & Low & Top & Ready).
split;[apply(instance_grow_floor s stop hp r Ready);lia|intros b n c k Owned Seg;destruct(instance_span _ _ _ _ _ Ready Seg);destruct(Apart b n Owned);unfold segment_apart;intuition lia].
Qed.
End Qa2.

Module Qdn.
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
Import QaFt QdF QiS QaJ Qbw Qeu Qbx Qa2 Qar QaD QZ QN QT QU QQ QJ Qac Qah Qae Qad Qba QaA QaX Qam QjB QbV QY Qt7 Qbj.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_cache_row:=Build_record_table 32 32 32 32.
Definition install_witness_cache:=install_field (strlit "ws") witness_cache_row.
Definition witness_cache_initializer:=
DecCall(strlit "t")One(strlit "htab_new")(constructor_operands 32 32)
(Seq install_witness_cache block_creation).

Example witness_cache_initializer_shape:
world_state_fields=
Seq(Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
witness_cache_initializer.
Proof. reflexivity. Qed.

Theorem witness_cache_installed_before_block {F}(s t:state 64 F)ws tab ret:
mapped s ->heap_ptr_at s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(witness_cache_initializer,s)=(Some(panSem.Return ret),t) ->
exists z hp item,
reached witness_cache_initializer s block_creation z /\
(exists last,evaluate(block_creation,z)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last) /\
heap_ptr_at z hp /\aligned 3 hp /\w2n tab+88<=w2n hp<=w2n heap_limit /\
FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws) /\leaf_table_slot z ws 32 tab /\
table_address item=tab /\table_bytes item=32 /\instance_ready z hp item.
Proof.
intros M H A Low Max Ws Before Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & rv & mid & last & Args & Lookup & Enter & Get & Post & Tail & End & _).
cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?call_entry)=_=>set(callee:=call_entry)in Get end.
destruct(returned_record_constructor callee mid tab 32 32 32 rv M H Low Max A eq_refl eq_refl eq_refl Get)
as(-> & hp & Table).
set(entry:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in *.
assert(W:has_word entry(strlit "t")tab)by apply bind_same.
assert(Keep:forallb(Qah.entry_ok (strlit "ws") field_constructors)(functions guestAst)=true /\
keeps_key (strlit "ws") field_constructors (function_body guestFn_htab_new)=true)
by(vm_compute;split;reflexivity).
assert(EntryWs:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
rewrite(run_keeps_key _ _ (proj1 Keep) (function_body guestFn_htab_new,callee) (proj1 M)(proj2 Keep) _ _ Get);exact Ws. }
destruct(returning_sequence install_witness_cache block_creation entry last ret eq_refl Tail)
as(z & Store & RunBlock).
change(created_table entry tab hp 32 32)in Table.
destruct(table_field_store entry z ws(strlit "ws")tab hp 40 witness_cache_row EntryWs W
ltac:(reflexivity) Before Table Store)as((Slot & Room & Empty) & G & _).
destruct(empty_row_instance z tab hp witness_cache_row Low ltac:(vm_compute;intuition congruence) Empty)
as(item & Address & Size & _ & Ready).
exists z,hp,item;split.
- eapply reached_child;[exact Post|apply seq_right_run;exact Store].
- split;[exists last;exact(conj RunBlock End)|].
destruct Table as(Ptr & Al & Span & _).
split;[unfold heap_ptr_at;rewrite G;exact Ptr|split;[exact Al|split;[exact Span|]]].
split;[now rewrite G|exact(conj Slot(conj Address(conj Size Ready)))].
Qed.


Definition witness_storage_cache {F}(s:state 64 F)hp ws item :=
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
leaf_table_slot s ws 32(table_address item) /\
table_bytes item=32 /\w2n ws+40<=w2n(table_address item) /\
instance_ready s hp item.

Lemma block_creation_retains_witness_cache {F}(s t:state 64 F)hp ws item ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
witness_storage_cache s hp ws item ->
evaluate(block_creation,s)=(Some(panSem.Return ret),t) ->
exists stop,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws item.
Proof.
intros M H Limit (Ws & (Domain & Pointer) & Size & Older & Ready) Run.
pose proof(table_run_floor s t block_creation _ (w2n hp)
ltac:(vm_compute;reflexivity) M (ex_intro _ hp(conj H(conj(N.le_refl _)Limit))) Run
(or_intror(ex_intro _ ret eq_refl)))as Credit.
destruct Credit as(stop & Ptr & Grow & Max).
assert(WordFrame:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below.
apply(allocate_field_tail (strlit "bs")80 block_state_fields
ltac:(discriminate) ltac:(reflexivity) block_state_fields_preserve_input s t a ret M
(ex_intro _ hp(conj H(conj Below Limit))) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:keeps_key (strlit "ws") field_constructors block_creation=true)by(vm_compute;reflexivity).
exists stop;split;[exact Ptr|split;[exact(conj Grow Max)|]].
split;[rewrite(run_keeps_key _ _ world_state_unchanged_by_tables (block_creation,s)(proj1 M) Keep _ _ Run);exact Ws|].
split.
- split;[now rewrite Dom|unfold gas_cell in *;rewrite WordFrame;[exact Pointer|]].
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as Room.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes item) _
Contents Grow Width eq_refl Dom Byte _).
intros b len a Region Cell;apply WordFrame.
pose proof(table_contents_segments s hp _ _ _ _ Contents Base Wide b len Region)as(_ & _ & Fit).
unfold contained_word in Cell;lia.
Qed.
End Qdn.

Module QcLK.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat Qae Qaj QN QT QU Qba Qa0 QZ Qcy QaI QaC QbQ.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition hash_store (off:N)e:prog 64:=Store(increment(strlit "nd")(n2w off))e.

Local Lemma tag_after_hash_fields {F}(s t:state 64 F) base digest ret:
has_word s(strlit "nd")base ->has_word s(strlit "hash")digest ->
w2n base+32<=dimword 64 ->
evaluate(node_tail guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0).
Proof.
intros Nd Hash Limit Run.
change(evaluate(Seq(hash_store 0(Const(n2w 0)))(Seq(hash_store 8(Const(n2w 0)))
(Seq(hash_store 16(Const(n2w 0)))(Seq(hash_store 24(loc "hash"))(panLang.Return(loc "nd"))))),s)=
(Some(panSem.Return ret),t))in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & R1).
destruct(return_after_store _ _ _ _ _ _ R1)as(v & Put8 & R2).
destruct(return_after_store _ _ _ _ _ _ R2)as(w & Put16 & R3).
destruct(return_after_store _ _ _ _ _ _ R3)as(z & Put24 & Exit).
pose proof(increment_eval _ _ _ (n2w 0) Nd)as Address;rewrite(proj1 WORD_ADD_0)in Address.
destruct(stored_word s u _ (Const(n2w 0)) _ (n2w 0) Address eq_refl Put)as(_ & Tag & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lu & _).
destruct(store_keeps_bindings _ _ _ _ Put8)as(Lv & _).
destruct(store_keeps_bindings _ _ _ _ Put16)as(Lw & _).
assert(U:has_word u(strlit "nd")base)by(unfold has_word;rewrite Lu;exact Nd).
assert(V:has_word v(strlit "nd")base)by(unfold has_word;rewrite Lv,Lu;exact Nd).
assert(W:has_word w(strlit "nd")base)by(unfold has_word;rewrite Lw,Lv,Lu;exact Nd).
assert(D:eval w(loc "hash")=Some(ValWord digest))by(cbn [loc eval];rewrite Lw,Lv,Lu;exact Hash).
destruct(stored_word u v _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 8)U)eq_refl Put8)as(_ & _ & Keep8).
destruct(stored_word v w _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 16)V)eq_refl Put16)as(_ & _ & Keep16).
destruct(stored_word w z _ _ _ _ (increment_eval _ _ _ (n2w 24)W)D Put24)as(_ & _ & Keep24).
rewrite evaluate_eqn in Exit;cbn [evaluate_body]in Exit.
destruct(eval z _)in Exit;[destruct(_<=?_)in Exit|];try discriminate Exit.
injection Exit as _ <-;change(memory z base=panSem.Word(n2w 0)).
rewrite Keep24,Keep16,Keep8;[exact Tag| | |];
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.

Theorem returned_hashed_constructor_tag {F}(s t:state 64 F) base digest ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit ->has_word s(strlit "hash")digest ->
evaluate(function_body guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0).
Proof.
intros C Heap Top Hash Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & [= <-] & Look & Call & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 32)val C
eq_refl Call)as(addr & Hp & Room & High & -> & _ & _)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord addr))in Hp.
rewrite Heap in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(memory final base=panSem.Word(n2w 0)).
apply(tag_after_hash_fields entry final base digest ret).
- apply bind_same.
- apply bind_other;[discriminate|exact Hash].
- specialize(Room Top);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt heap_limit);lia.
- exact Tail.
Qed.
End QcLK.

Module QbOU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qax QcD QLF QiT QGH QaT Qat QU.
Open Scope N_scope.
Import Qau Qag Qcc QZv.
Local Opaque guest_table evaluate.

Import QpF QanD Q0X QUk Qaof Q2V QeR QZ Qaqs QaB Q3b.

Import Qagz Qaw1 Qae QZk.
Import Qnt.
Import Parameters.
Import QaNN Qawc QcLK.
Definition resolved_hash_tag {F}(s:state 64 F) (v:panSem.v 64):Prop:=forall ptr,
v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->
ptr<>n2w 0 ->memory s ptr=panSem.Word(n2w 0).

Theorem resolve_step_tag {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
resolved_hash_tag t out.
Proof.
intros M Ptr O E;unfold function_body in E;cbn [guestFn__resolve_step body] in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (it & u & _ & A & ->).
destruct (returned_decl _ _ _ _ _ _ _ A) as (err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_caught_rlp _ _ _ _ start y out (proj1 M) B) as (args & pc & ls & rt & v & z & _ & L & Run & Rest).
set (input:=set_locals ls (dec_clock start)) in *.
assert (Pre:framed s input hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof (item_framed _ _ _ _ L s input z hp fp sp v Pre Run) as Post.
destruct (returned_item_words _ _ _ _ input z v L (proj1 M) Run) as (tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set (parsed:=st) in * end.
assert (It:FLOOKUP (locals parsed) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total]))
by (unfold parsed;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as [Bytes|Inline].
2:{ destruct (return_four _ _ _ _ _ _ _ Inline) as (w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
intros ptr H _;discriminate H. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as [Empty|Lookup].
{ destruct (return_four _ _ _ _ _ _ _ Empty) as (w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
intros ptr H Nonzero;injection H as <-;contradiction. }
assert (C:code parsed=guest_table) by exact (proj1 (proj1 Post)).
pose proof (after_mpt_guard _ _ _ parsed y out C Lookup) as DB.
destruct (returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof (database_lookup_frame _ _ _ _ DBL s (set_locals locals0 (dec_clock parsed)) looked hp fp sp val0 Post DBR) as PostDB.
match type of Cont with evaluate(_,?st)=_=>set (found:=st) in * end.
assert (IF:FLOOKUP (locals found) (strlit "it")=Some(panSem.RStruct [ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply return_path_split in Cont;[|reflexivity];destruct Cont as [Miss|Hit].
2:{ destruct (return_four _ _ _ _ _ _ _ Hit) as (w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn [eval] in H;rewrite IF in H;injection H as <-.
intros ptr Eq _;discriminate Eq. }
destruct (returned_bind_state _ _ _ _ _ _ _ _ Miss) as (argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn [extra.OPT_MMAP eval] in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as (Map & _ & P & Low & High).
assert (Code:code found=guest_table) by exact (proj1 Map);rewrite Code in LH.
pose proof (hashed_call_fresh hash pcH lsH rtH (dec_clock found) alloc hp fp sp node LH Code P O Alloc) as Fresh.
assert(Tag:memory alloc hp=panSem.Word(n2w 0)).
{ assert(Fn:FLOOKUP guest_table(strlit "node_new_hashed")=Some
([(strlit "hash",One)],(function_body guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
pose proof LH as Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>exact(returned_hashed_constructor_tag st alloc hp hash node
Code (proj1 P) (proj1(proj2 O)) eq_refl Alloc)end. }
destruct Fresh as (-> & Room & Limit & _ & Outside).
destruct (return_four _ _ _ _ _ _ _ Ret) as (w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn [eval set_var set_locals locals] in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
intros ptr Eq _;injection Eq as EqP;subst ptr;exact Tag.
Qed.
End QbOU.

Module Qbff.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaFv QaG QeA Qs4 QZ.

Open Scope N_scope.

Local Lemma witness_value_slots_fit kind off:
trie_value_offset kind=Some off ->off+16<=trie_block_bytes kind.
Proof. destruct kind;cbn [trie_value_offset trie_block_bytes];intro E;try discriminate E;injection E as <-;lia. Qed.

Theorem preserve_older_witness_values (before after:word 64->word_lab 64)
(base:word 64) lo hi kinds live:
trie_blocks(w2n base)live kinds ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
holds(witness_value_slices lo hi kinds live)after.
Proof.
intros (Fit & _) Values Frame n off In At.
pose proof(witness_value_slots_fit(kinds n)off At)as Slot.
pose proof(Fit n In)as Bound.
assert(P:w2n(n+n2w off)%w+8<=w2n base).
{ rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
assert(Q:w2n(n+n2w(off+8))%w+8<=w2n base).
{ rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
change(trie_witness_span lo hi off(theWord(after(n+n2w off)%w))
(theWord(after(n+n2w(off+8))%w))).
rewrite(Frame _ P),(Frame _ Q);exact(Values n off In At).
Qed.

Theorem publish_witness_values (before after:word 64->word_lab 64)
(base:word 64) lo hi kinds live kind:
trie_blocks(w2n base)live kinds ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
(forall off,trie_value_offset kind=Some off ->
trie_witness_span lo hi off(theWord(after(base+n2w off)%w))
(theWord(after(base+n2w(off+8))%w))) ->
holds(witness_value_slices lo hi (extended_kind kinds base kind)(fun n=>live n \/n=base))after.
Proof.
intros Layout Values Frame Value.
pose proof(preserve_older_witness_values before after base lo hi kinds live Layout Values Frame)as Old.
intros n off [In| ->] At.
- assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit & _);specialize(Fit base In).
destruct(kinds base);cbn [trie_block_bytes]in Fit;lia. }
unfold extended_kind in At;destruct(decide _)as[E|_];[contradiction|exact(Old n off In At)].
- apply Value;unfold extended_kind in At;destruct(decide _)as[_|Ne];[exact At|contradiction].
Qed.

Lemma fresh_witness_leaf_value (m:word 64->word_lab 64) base lo hi ptr len:
m(base+n2w 48)%w=panSem.Word ptr ->m(base+n2w 56)%w=panSem.Word len ->
lo<=w2n ptr ->w2n ptr+w2n len<=hi ->
forall off,trie_value_offset leaf_block=Some off ->
trie_witness_span lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros P Len L U off At;cbn [trie_value_offset]in At;injection At as <-.
change(48+8)with 56;rewrite P,Len;right;exact(conj L U).
Qed.

Lemma fresh_witness_branch_value (m:word 64->word_lab 64) base lo hi:
m(base+n2w 168)%w=panSem.Word(n2w 0) ->
forall off,trie_value_offset branch_block=Some off ->
trie_witness_span lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros Zero off At;cbn [trie_value_offset]in At;injection At as <-.
change(160+8)with 168;rewrite Zero;left;split;reflexivity.
Qed.
End Qbff.

Module QbBG.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QanD Qqp QQ QY Qci QU Qgu.
Open Scope N_scope.

Definition descriptor_offset_expr table i off:exp 64:=
if off =? 0 then Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)]]
else Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)];Const(n2w off)].
Definition item_descriptor_args table i:=
[panLang.Load One(descriptor_offset_expr table i 0);panLang.Load One(descriptor_offset_expr table i 8)].

Lemma evaluated_descriptor_offsets {F}(s:state 64 F)table arr i:
has_word s table arr ->
eval s(descriptor_offset_expr table i 0)=Some(ValWord(slice_address arr(n2w i))) /\
eval s(descriptor_offset_expr table i 8)=Some(ValWord(slice_address arr(n2w i)+n2w 8)%w).
Proof.
intro A;unfold descriptor_offset_expr;cbn[N.eqb eval extra.OPT_MMAP];rewrite !A.
unfold slice_address,indexed_word.
change(Some(ValWord(arr+(n2w i*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w i*n2w 16)%w) /\
Some(ValWord(arr+(n2w i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w i*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.

Theorem returned_item_from_descriptor {F}(s t:state 64 F) table arr i count lo hi
args code_body ls shape out:
mapped s ->has_word s table arr ->bounded_descriptors s arr count lo hi ->
i<count ->hi<dimword 64 ->
extra.OPT_MMAP(eval s)(item_descriptor_args table i)=Some args ->
lookup_code(code s)(strlit "rlp_item")args=Some(code_body,(ls,shape)) ->
evaluate(code_body,set_locals ls(dec_clock s))=(Some(panSem.Return out),t) ->
exists tag payload size total,
out=panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total] /\
lo<=w2n payload /\w2n payload+w2n size<=hi.
Proof.
intros Map A Desc Index Ceiling Args Lookup Run.
destruct(Desc i Index)as(src & bytes & (Ptr & Len) & Low & _ & Span).
destruct(evaluated_descriptor_offsets s table arr i A)as(P & L).
unfold item_descriptor_args in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(descriptor_offset_expr table i 0)))as[a|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(descriptor_offset_expr table i 8)))as[b|]eqn:S in Args;[injection Args as <-|discriminate].
destruct(scalar_load_word _ _ _ R)as(p & ->);destruct(scalar_load_word _ _ _ S)as(n & ->).
pose proof(read_cell_word _ _ _ _ P R)as W;rewrite Ptr in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ L S)as W;rewrite Len in W;injection W as <-.
rewrite(proj1 Map)in Lookup.
destruct(item_slice_contained src bytes out hi
(guest_item_slice src bytes code_body ls shape (dec_clock s) t out Map Lookup Run) Span Ceiling)
as(tag & payload & size & total & Result & Above & _ & _ & _ & Fit).
exists tag,payload,size,total;split;[exact Result|split;lia].
Qed.
End QbBG.

Module QbFL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbUt Qat Qae QU QT QN.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem allocated_trie_leaf_values {F}(s t:state 64 F) hp nib nlen ptr len ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t hp=panSem.Word(n2w 1) /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len.
Proof.
intros C Hp Nibble Nibbles P L Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & allocated & last & Args & Look & Alloc & Tail & ->).
change(Some[ValWord(n2w 64:word 64)]=Some args)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(allocate_entry:=st)in Alloc end.
destruct(heap_alloc_return allocate_entry allocated(n2w 64)val C eq_refl Alloc)
as(base & Base & _ & _ & -> & _ & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Hp in Base;injection Base as <-.
set(fields:=set_var(strlit "nd")(ValWord hp)(set_locals(locals s)allocated))in Tail.
assert(D:has_word fields(strlit "nd")hp)
by(unfold fields,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keep:forall k,k<>strlit "nd" ->FLOOKUP(locals fields)k=FLOOKUP(locals s)k).
{ intros k Other;unfold fields;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence. }
exact(leaf_tail_exact fields last hp nib nlen ptr len ret D
ltac:(unfold has_word;rewrite Keep by discriminate;exact Nibble)
ltac:(unfold has_word;rewrite Keep by discriminate;exact Nibbles)
ltac:(unfold has_word;rewrite Keep by discriminate;exact P)
ltac:(unfold has_word;rewrite Keep by discriminate;exact L) Tail).
Qed.
End QbFL.

Module QbOV.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa9L QbBG Qqp QpF Qax Qnt Qat QbFL QU Qae Qaj QaC QaI QQ Qa6 QEB QT QN QOC.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_witness_leaf_item:prog 64:=match leaf_arm with DecCall _ _ _ _ b=>b|_=>Skip end.
Local Example leaf_item_binding:
leaf_arm=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr")1) after_witness_leaf_item.
Proof. reflexivity. Qed.
Local Transparent guest_table.
Local Example leaf_constructor_lookup:
FLOOKUP guest_table(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(function_body guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem decoded_witness_leaf_fields {F}(s t:state 64 F) hp fp sp arr path path_len flag p n lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->bounded_descriptors s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi /\memory t hp=panSem.Word(n2w 1).
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(decode_leaf_node s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned & _ & _).
rewrite leaf_item_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & last & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr") arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QpF.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & Ordered & Pointers & _ & _).
unfold after_witness_leaf_item in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)
as(values & leaf & le & sh & result & made & last' & Values & Lookup & Construct & Finish & ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as <-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY |+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:has_word make(strlit "nib")path /\has_word make(strlit "nlen")path_len /\
has_word make(strlit "vptr")ptr /\has_word make(strlit "vlen")len).
{ unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A & B & X & Y).
pose proof(allocated_trie_leaf_values make made hp path path_len ptr len result C (proj1 Pointers) A B X Y Construct)
as(_ & Ptr & Len).
pose proof(leaf_publishes_tag make made hp path path_len ptr len result C
(proj1 Pointers) A B X Y Construct)as Tag.
assert(Sc:scalar_bindings(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(leaf_fresh make made hp result C (proj1 Pointers) (proj1(proj2 Ordered)) Sc Construct)
as(-> & _ & _ & _).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:has_word leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:has_word leaf_entry(strlit "p")p /\has_word leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval & Nval).
destruct(return_after_store _ _ _ _ _ _ Finish)as(u & First & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & Second & Return).
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & _).
assert(Lf:has_word u(strlit "lf")hp)by(unfold has_word;now rewrite Lu).
assert(Nf:has_word u(strlit "n")n)by(unfold has_word;now rewrite Lu).
destruct(stored_word leaf_entry u _ (Var Local(strlit "p")) _ _ (increment_eval leaf_entry _ _ (n2w 8) Leaf) Pval First)as(_ & _ & Keep1).
destruct(stored_word u v _ (Var Local(strlit "n")) _ _ (increment_eval u _ _ (n2w 16) Lf) Nf Second)as(_ & _ & Keep2).
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off [->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite <-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End QbOV.

Module QdaN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaIs QaPD QfG QpF Qau QblB QLF QbeV QaM QU QaB QbQ Qag QaT QN QT QQ Qqp Qa0 Qax Qcj Qda.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation off_key:=(strlit "off").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation total_key:=(strlit "total").

Definition checked_count_loop:=While QaIs.count_guard QaIs.count_body.

Local Lemma count_frame_step {F}:@frame_program F QaIs.count_body.
Proof.
unfold QaIs.count_body,function_body;cbn [guestFn_rlp_list_count body].
rlp_frame_effect (@item_total_framed F).
Qed.

Local Lemma count_tail_index {F}(s t:state 64 F) count:
has_word s count_key count ->evaluate(count_tail,s)=(None,t) ->
has_word t count_key(count+n2w 1)%w.
Proof.
intros Count Run.
destruct(seq_done _ _ _ _ Run)as(u & Advance & Inc).
assert(C:has_word u count_key count).
{ unfold has_word in *;rewrite(framed_sound count_key (Assign Local off_key (Op Add [Var Local off_key;Var Local total_key])) eq_refl _ _ _ Advance Logic.I);exact Count. }
destruct(assignment_state _ _ _ _ Inc)as(v & Value & ->).
change(eval u (increment count_key(n2w 1))=Some v)in Value.
rewrite(increment_eval _ _ _ _ C)in Value;injection Value as <-.
unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma checked_count_iteration {F}(original s t:state 64 F) hp fp sp p rem off count:
QpF.framed original s hp fp sp ->
has_word s ptr_key p ->has_word s len_key rem ->has_word s off_key off ->
has_word s count_key count ->
w2n off<w2n rem ->w2n p+w2n rem<=w2n hp ->
evaluate(QaIs.count_body,s)=(None,t) ->
exists enc len,
observes_encoding original(p+off)%w enc len /\
w2n off+header_bytes enc<=w2n rem /\
0<w2n len /\w2n off+w2n len<=w2n rem /\
has_word t off_key(off+len)%w /\has_word t count_key(count+n2w 1)%w.
Proof.
intros Frame P Rem Off Count Less Bound Run.
pose proof(proj1 Frame)as M.
change(evaluate(DecCall total_key One(strlit "rlp_item_total")
[Op Add[Var Local ptr_key;Var Local off_key];Op Sub[Var Local len_key;Var Local off_key]]
count_tail,s)=(None,t))in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Lookup & Read & Tail & ->).
assert(Sub:eval s(Op Sub[Var Local len_key;Var Local off_key])=Some(ValWord(rem-off)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Rem,Off;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite(plus_vars _ _ _ _ _ P Off),Sub in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
destruct(observed_checked_item (dec_clock s) z (p+off)%w (rem-off)%w pc ls rt val M Lookup Read)
as(enc & len & Seen & Head & Val).
destruct(encoded_length_replay (dec_clock s) z (dec_clock s) (p+off)%w (rem-off)%w enc len pc ls rt val
M (proj1 M) Seen Seen Lookup Read)as(_ & _ & Positive & Fit).
assert(Left:w2n(rem-off)%w=w2n rem-w2n off)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;lia]).
rewrite Left in Head,Fit.
assert(Addr:w2n(p+off)%w=w2n p+w2n off)
by(unfold word_add;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt hp);lia).
pose proof Frame as(_ & (_ & Up & Floor & _) & _ & (Dom & Byte & Mem) & _).
assert(Back:unchanged_below(dec_clock s)original(w2n hp)).
{ split;[exact(eq_sym Dom)|split;[exact(eq_sym Byte)|intros a Low;exact(eq_sym(Mem a ltac:(lia)))]]. }
assert(Seen':observes_encoding original(p+off)%w enc len).
{ apply(encoding_below _ _ _ _ _ _ Back (w2n_lt hp));[rewrite Addr;lia|exact Seen]. }
set(mid:=set_var total_key val(set_locals(locals s)z))in Tail.
assert(O:has_word mid off_key off)by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(T:has_word mid total_key len)by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Val;reflexivity).
assert(C:has_word mid count_key count)by(unfold mid,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Count).
exists enc,len;split;[exact Seen'|split;[lia|split;[exact Positive|split;[lia|split]]]].
- exact(leave_word s u total_key off_key _ ltac:(discriminate)
(count_tail_updates mid u _ _ _ O T Tail(or_introl eq_refl))).
- exact(leave_word s u total_key count_key _ ltac:(discriminate)(count_tail_index mid u count C Tail)).
Qed.

Theorem checked_count_loop_layout {F}(original s t:state 64 F) hp fp sp p rem off i:
QpF.framed original s hp fp sp ->
has_word s ptr_key p ->has_word s len_key rem ->has_word s off_key(n2w off) ->
has_word s count_key(n2w i) ->i<=off<=w2n rem ->w2n p+w2n rem<=w2n hp ->
evaluate(checked_count_loop,s)=(None,t) ->
exists n,item_layout original p (w2n rem) off n /\
has_word t count_key(n2w(i+N.of_nat n)) /\i+N.of_nat n<=w2n rem.
Proof.
revert s t off i;intro s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t off i Frame P Rem Off Count Rank Bound Run.
assert(NOff:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt rem);lia).
assert(G:eval s QaIs.count_guard=Some(ValWord(if off<?w2n rem then n2w 1 else n2w 0))).
{ unfold QaIs.count_guard;cbn[eval];rewrite Off,Rem;cbn[ValWord word_cmp];rewrite word_lo_w2n,NOff;reflexivity. }
unfold checked_count_loop in Run at 1;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(N.ltb_spec off(w2n rem))as[Lt|Ge].
- cbn [negb] in Run;destruct(clock s=?0)eqn:Tick;[discriminate|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(QaIs.count_body,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(ordinary_code_sound QaIs.count_body eq_refl _ _ _ Step)as Exit;destruct r;contradiction || discriminate. }
destruct(checked_count_iteration original (dec_clock s) u hp fp sp p rem (n2w off)(n2w i)
Frame P Rem Off Count ltac:(lia) Bound Step)as(enc & len & Seen & Head & Positive & Within & Ou & Cu).
pose proof(evaluate_clock _ _ _ _ Step)as Earlier;cbn[clock set_clock dec_clock]in Earlier.
pose proof(count_frame_step original (dec_clock s) u hp fp sp None Frame Step Logic.I)as Next.
assert(Pu:has_word u ptr_key p)by(unfold has_word;rewrite(framed_sound ptr_key QaIs.count_body eq_refl _ _ _ Step Logic.I);exact P).
assert(Ru:has_word u len_key rem)by(unfold has_word;rewrite(framed_sound len_key QaIs.count_body eq_refl _ _ _ Step Logic.I);exact Rem).
rewrite NOff in Head,Within;rewrite <- (n2w_w2n len),word_add_n2w in Ou.
rewrite word_add_n2w in Cu.
destruct(IH(clock u)ltac:(lia) u eq_refl t (off+w2n len)(i+1)
Next Pu Ru Ou Cu ltac:(lia) Bound Run)as(n & Layout & Final & Cap).
exists(Datatypes.S n);split.
+ exact(layout_item original p (w2n rem) off len enc n Seen Head Positive Within Layout).
+ rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat n))with(i+1+N.of_nat n)by lia;exact(conj Final Cap).
- cbn [ValWord]in Run;rewrite(proj2(bool_decide_spec _)eq_refl)in Run;injection Run as <-.
assert(Eq:off=w2n rem)by lia;subst off.
exists O;split;[apply layout_end|rewrite N.add_0_r;split;[exact Count|lia]].
Qed.

Local Transparent guest_table.
Local Example list_count_entry:
FLOOKUP guest_table(strlit "rlp_list_count")=
Some([(ptr_key,One);(len_key,One)],(function_body guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem returned_list_count_layout {F}(s t:state 64 F) hp fp sp p rem pc ls sh out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n p+w2n rem<=w2n hp ->
lookup_code guest_table(strlit "rlp_list_count")[ValWord p;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
exists n,out=ValWord(n2w(N.of_nat n)) /\item_layout s p (w2n rem) 0 n /\N.of_nat n<dimword 64.
Proof.
intros Map Arena Ord Bound Lookup Run.
unfold lookup_code in Lookup;rewrite list_count_entry in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
unfold function_body in Run;cbn [guestFn_rlp_list_count body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & [= <-] & C & _).
destruct(returned_decl _ _ _ _ _ _ _ C)as(w & z & [= <-] & D & _).
lazymatch type of D with evaluate(_,?x)=_=>set(entry:=x)in * end.
change(evaluate(Seq checked_count_loop(panLang.Return(Var Local count_key)),entry)=(Some(panSem.Return out),z))in D.
destruct(seq_return_after _ _ _ _ _ (fun a b w E=>no_return_sound (checked_count_loop,a) eq_refl _ _ E w eq_refl) D)as(last & Loop & Return).
assert(Frame:QpF.framed s entry hp fp sp)by(split;[exact Map|split;[exact Ord|split;[exact Arena|split;[exact(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))|exact(fun a H=>eq_refl)]]]]).
assert(P:has_word entry ptr_key p)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:has_word entry len_key rem)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O:has_word entry off_key(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:has_word entry count_key(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(checked_count_loop_layout s entry last hp fp sp p rem 0 0 Frame P L O N ltac:(lia) Bound Loop)
as(n & Layout & Number & Cap).
rewrite N.add_0_l in Number.
pose proof(returned_expression _ _ _ _ Return)as V;change(has_word last count_key(n2w(N.of_nat n)))in Number.
change(FLOOKUP(locals last)count_key=Some out)in V;unfold has_word in Number;rewrite Number in V;injection V as <-.
exists n;split;[reflexivity|split;[exact Layout|]].
pose proof(w2n_lt rem);lia.
Qed.
End QdaN.

Module Qbhd.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdaN QgO Q13 QfG Qqp QSm QpF Qau QGH QLF Qax Qae QQ QU Qat QaT QaM QN QT Qda QEB.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").

Theorem returned_slice_descriptors {F}(s t:state 64 F) hp fp sp p rem out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s ptr_key p ->has_word s len_key rem ->w2n p+w2n rem<=w2n hp ->
evaluate(function_body guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\
bounded_descriptors t hp (w2n count) (w2n p) (w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(bounded_slices_frame s t hp fp sp out Map Arena Ord Run)as(count & Result & CountBound & _).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold function_body in Run;cbn [guestFn_rlp_list_to_slices body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & number & counted & u & Args & Look & Check & Allocate & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;
change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as <-.
rewrite(proj1 Map)in Look.
destruct(returned_list_count_layout (dec_clock s) counted hp fp sp p rem pc ls sh number
Map Arena Ord Bound Look Check)as(n & -> & Layout & Small).
set(size:=n2w(N.of_nat n):word 64)in *.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:QpF.framed s e hp fp sp)
by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(list_count_framed _ _ _ _ Look s e counted hp fp sp (ValWord size) Pre Check)
as(Mapped & _ & Pointer & Below & _).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Allocate)as(ws & b & l & rt & val & allocated & y & Bytes & Lookup & Alloc & Init & ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as <-.
assert(C:code start=guest_table)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(alloc_array_call _ _ _ _ (dec_clock start) allocated hp fp sp val C Pointer Ord Lookup Alloc)
as(-> & Room & _ & _ & Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i & z & [= <-] & Init2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off & finish & [= <-] & End & ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in * end.
change(evaluate(Seq slices_loop(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)=
(Some(panSem.Return out),finish))in End.
destruct(seq_return_after _ _ _ _ _ (while_without_return _ slice_iteration eq_refl) End)as(last & Loop & Return).
assert(A:has_word entry array_key hp)by(unfold entry,array,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:has_word entry(strlit "i")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:has_word entry(strlit "off")(n2w 0))by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:has_word entry count_key size)by(unfold entry,array,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:has_word entry ptr_key p)by(unfold entry,array,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(framed_sound array_key slices_loop eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(framed_sound count_key slices_loop eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(returned_expression _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:unchanged_below(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
destruct Below as(D & B & Low).
pose proof Ord as(_ & Up & Floor & _).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room
by(rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(heap_next hp(n2w(w2n size*16))));lia. }
pose proof(descriptor_loop_layout (dec_clock s) p (w2n rem) 0 n Layout
entry hp 0 (N.of_nat n) (w2n p) (w2n p+w2n rem)
Code Mem ltac:(intros j Bad;lia) (N.le_refl _) (N.le_refl _)
ltac:(pose proof(w2n_lt hp);lia) Bound Span ltac:(lia) A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own & _).
exists size;split;[exact Result|rewrite Size].
pose proof(returned_empty_locals _ _ _ _ Return)as Same.
pose proof(f_equal (@memory _ _) Same:memory finish=memory last)as LastMemory.
intros j Index;destruct(Own j Index)as(src & bytes & Cells & Range).
exists src,bytes;split;[|exact Range].
unfold descriptor in *;change(memory finish(slice_address hp(n2w j))=panSem.Word src /\
memory finish(slice_address hp(n2w j)+n2w 8)%w=panSem.Word bytes).
now rewrite LastMemory.
Qed.
End Qbhd.

Module QbKj.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaAC Qbhd Q13 Qqp QgO Qax Qae QQ Qat QU QT QN QaT.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition witness_list_dispatch:prog 64:=
match list_site with DecCall _ _ _ _ (Dec _ _ _ b)=>b|_=>Skip end.
Definition witness_list_binding:prog 64:=
DecCall(strlit "sl")(Comb[One;One])(strlit "rlp_list_to_slices")
[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]
(Dec(strlit "arr")One(RField 0(Var Local(strlit "sl")))witness_list_dispatch).
Local Example witness_list_binding_shape:list_site=witness_list_binding.
Proof. reflexivity. Qed.

Local Transparent guest_table.
Local Example list_slices_lookup:
FLOOKUP guest_table(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code guest_table(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(function_body guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.

Theorem returned_witness_list_descriptors {F}(s t:state 64 F) hp fp sp tag data len total lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
FLOOKUP(locals s)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord total]) ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<=w2n hp ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists (count:word 64)(entry final:state 64 F),
mapped entry /\slices_frame s entry hp fp sp(w2n count) /\
has_word entry(strlit "arr")hp /\bounded_descriptors entry hp (w2n count) lo hi /\
(forall k,k<>strlit "sl" ->k<>strlit "arr" ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k) /\
globals t=globals final /\memory t=memory final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord Item Low Fit Cap Run.
rewrite witness_list_binding_shape in Run;unfold witness_list_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & val & sliced & last & Args & Lookup & Slice & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Item in Args;change(Some[ValWord data;ValWord len]=Some args)in Args.
injection Args as <-.
rewrite(proj1 Map),list_slice_call_args in Lookup;injection Lookup as <- <- <-.
lazymatch type of Slice with evaluate(_,?u)=_=>set(slicer:=u)in Slice end.
set(Fields:=FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len)).
assert(Env:locals slicer=Fields)by reflexivity.
assert(P:has_word slicer(strlit "p")data)by(unfold has_word;rewrite Env;unfold Fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:has_word slicer(strlit "len")len)by(unfold has_word;rewrite Env;unfold Fields;rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_slice_descriptors slicer sliced hp fp sp data len val Map Arena Ord P N ltac:(lia) Slice)
as(count & -> & Rows).
destruct(bounded_slices_frame slicer sliced hp fp sp _ Map Arena Ord Slice)
as(c2 & Eq & _ & Frame);injection Eq as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(arr & final & Read & Dispatch & ->).
cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;injection Read as <-.
lazymatch type of Dispatch with evaluate(_,?u)=_=>set(entry:=u)in * end.
assert(Sl:FLOOKUP(locals entry)(strlit "sl")=Some(panSem.RStruct[ValWord hp;ValWord count]))
by(unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Slice Map).
pose proof(decode_list_alternatives entry final hp count out(proj1 Me)Sl Dispatch)as Choice.
assert(A:has_word entry(strlit "arr")hp)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists count,entry,final;split;[exact Me|split;[exact Frame|split;[exact A|split;[|split;
[|exact(conj eq_refl(conj eq_refl Choice))]]]]].
- intros j J;destruct(Rows j J)as(p & n & Cell & Min & Nz & Max).
exists p,n;split;[exact Cell|split;[lia|split;[exact Nz|lia]]].
- intros k Diff1 Diff2;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide(strlit "arr"=k)),(decide(strlit "sl"=k));congruence.
Qed.

Import QaET QayQ Qnt QpF.

Theorem decoded_step_witness_rows_state {F}(s t:state 64 F) hp fp sp ptr rem lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")rem ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
(out=null_child /\arena_pointers t hp fp sp) \/
exists (count:word 64)(entry final:state 64 F),
let next:=heap_next hp(n2w(w2n count*16)) in
mapped entry /\arena_pointers entry next fp sp /\ordered_arenas next fp sp /\
w2n hp+w2n count*16<=w2n next /\
has_word entry(strlit "arr")hp /\bounded_descriptors entry hp (w2n count) lo hi /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")rem /\
memory t=memory final /\globals t=globals final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord P N Low Fit Cap Run.
unfold function_body in Run;cbn[guestFn__decode_step body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & last & _ & It & ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err & finish & _ & Err & ->).
lazymatch type of Err with evaluate(_,?u)=_=>set(start:=u)in * end.
destruct(after_caught_rlp _ _ _ _ start finish _ (proj1 Map) Err)
as(args & body & ls & rt & value & parsed & Args & Look & Parse & Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args.
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as <-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
assert(Fr:QpF.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(full_framed _ _ _ _ Look s parsed_entry parsed hp fp sp value Fr Parse)
as(Mapped & Order & Pointers & _ & _).
destruct(full_slice_endpoint ptr rem value
(guest_full_slice ptr rem body ls rt (dec_clock start) parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))
as(tag & data & len & -> & Lo & Hi).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem])
(set_locals(locals start)parsed))in Tail.
destruct(before_list _ _ before finish out (proj1 Mapped) Tail)as[(Returned & ->)|List];[left;exact(conj Returned Pointers)|right].
assert(Item:FLOOKUP(locals before)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]))
by(unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_witness_list_descriptors before finish hp fp sp tag data len rem lo hi out
Mapped Pointers Order Item ltac:(lia) ltac:(lia) Cap List)
as(count & entry & final & M & (Size & Ap & Op & _) & Arr & Rows & Keep & Gl & Mem & Choice).
assert(Pe:has_word entry(strlit "p")ptr)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ne:has_word entry(strlit "n")rem)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exists count,entry,final.
exact(conj M(conj Ap(conj Op(conj Size(conj Arr(conj Rows(conj Pe(conj Ne(conj Mem(conj Gl Choice)))))))))).
Qed.
End QbKj.

Module QbuJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbFf QaAC Qa9L QaNN Qqp QbOV QU QQ Qax QZ QT QN.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma older_heap_keeps_descriptors {F}(s t:state 64 F) arr count hp lo hi:
old_heap_words s t hp ->w2n arr+16*count<=w2n hp ->
bounded_descriptors s arr count lo hi ->bounded_descriptors t arr count lo hi.
Proof.
intros Old Fit Rows j J;destruct(Rows j J)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
unfold descriptor in *;rewrite !Old;[exact Cell| |].
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.




Import extra.
Import Ast.
Import QbKj QaET Qb8s Qae.
End QbuJ.

Module Qa35.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qax Qae Qat QZ QaAC Qa9L Qb0k QaBx Qdj QaAe Qnt Qa6 QhA QbuJ Qqp QaNN Qbe7 QZk.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition record_descriptor_array {F}(s:state 64 F) q arr count lo hi :=
memory s(q+n2w 24)%w=panSem.Word arr /\bounded_descriptors s arr count lo hi.

Local Lemma descriptor_field_write {F}(s t:state 64 F) q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.

Local Lemma scratch_branch_descriptor {F}(s t:state 64 F) hp fp sp br arr ptr len out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "br")br ->has_word s(strlit "arr")arr ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\
memory t(q+n2w 16)%w=panSem.Word br /\memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros C Ptr O Br Arr P N Run.
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec2")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 16)%w=panSem.Word br /\memory u(q+n2w 24)%w=panSem.Word arr) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec2")q /\has_word entry(strlit "br")br /\
has_word entry(strlit "arr")arr /\has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & B & A & Ps & Ns).
destruct(initialized_branch_record entry u q br arr ptr len out Q B A Ps Ns Fit Tail)
as(Val & _ & _ & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(initialized_branch_pointer entry u q br arr ptr len out Q B A Ps Ns Tail).
- exact(descriptor_field_write entry u q (branch_writes br arr ptr len) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (branch_trace _ _ _ _ _ _ Q B A Ps Ns) Tail). }
destruct(scratch_record_footprint (strlit "rec2") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & Slots & _).
exists q;rewrite Mem;exact(conj Val Slots).
Qed.

Theorem returned_witness_branch_fields {F}(s t:state 64 F) hp fp sp arr ptr len lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+272<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
bounded_descriptors s arr 17 lo hi ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 17 lo hi /\
memory t(q+n2w 16)%w=panSem.Word hp /\
memory t hp=panSem.Word(n2w 3) /\
(forall i,1<=i<22 ->memory t(hp+n2w(8*i))%w=panSem.Word(n2w 0)).
Proof.
intros M Ptr O A Space P N Rows Run.
pose proof(branch_node_heap s t hp fp sp arr ptr len out M Ptr O A P N Run)as Older.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & br & z & u & [= <-] & L & Alloc & Tail & ->).
assert(Lookup:FLOOKUP guest_table(strlit "node_new_branch")=
Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Alloc with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:aligned 3 hp) by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(branch_fresh input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)as Fresh.
destruct(new_branch_fields input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)
as(Tag & Zero).
destruct(fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
destruct Fresh as(-> & Room & _ & _ & _).
match type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:has_word entry(strlit "br")hp /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as(B & Arr & Ps & Ns).
assert(Code:code entry=guest_table)
by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
destruct(scratch_branch_descriptor entry u _ fp sp hp arr ptr len out Code Pt Ot B Arr Ps Ns Tail)
as(q & Val & Node & Desc).
pose proof(branch_record_heap entry u _ fp sp hp arr ptr len out Code Pt Ot Room B Arr Ps Ns Tail)as Keep.
exists q;split;[exact Val|split;[split|split;[exact Node|split]]].
- exact Desc.
- exact(older_heap_keeps_descriptors s u arr 17 hp lo hi Older Space Rows).
- change(memory u hp=panSem.Word(n2w 3));rewrite Keep;[exact Tag|lia].
- intros i Index;change(memory u(hp+n2w(8*i))%w=panSem.Word(n2w 0));rewrite Keep.
+ exact(Zero i ltac:(lia)).
+ rewrite frame_slot_offset by(pose proof(w2n_lt(heap_next hp(n2w 176)));lia);lia.
Qed.




Theorem returned_witness_extension_record {F}(s t:state 64 F) hp fp sp arr ptr len path plen flag lo hi out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
bounded_descriptors s arr 2 lo hi ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 2 lo hi /\
memory t(q+n2w 8)%w=panSem.Word(n2w 1).
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(extension_record_heap s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 8)%w=panSem.Word(n2w 1)) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec")q /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & A & Ps & Ns & Word).
destruct(initialized_extension_record entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val & _ & Tag & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q (extension_writes arr ptr len path plen) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail).
- exact Tag. }
destruct(scratch_record_footprint (strlit "rec") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & (Field & Tag) & _).
exists q;split;[exact Val|split;[split|rewrite Mem;exact Tag]].
- rewrite Mem;exact Field.
- exact(older_heap_keeps_descriptors s t arr 2 hp lo hi Keep Space Rows).
Qed.
End Qa35.

Module QaWq.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QZv Qa35 Qa91 Qqp Qs4 QaG QZ.

Open Scope N_scope.

Definition witness_record_rows (frame:witness_frame):N:=
match frame with ExtensionFrame=>2|BranchFrame _=>17 end.

Definition witness_record_branch {F}(s:state 64 F) kinds (live:word 64->Prop)
(at_record:word 64) frame :=
match frame with
|ExtensionFrame=>True
|BranchFrame _=>exists br,live br /\kinds br=branch_block /\
memory s(at_record+n2w 16)%w=panSem.Word br
end.

Fixpoint active_witness_records {F}(s:state 64 F) (hp:word 64) lo hi kinds live
(top:word 64) (frames:list witness_frame):Prop:=
match frames with
|[]=>True
|frame::rest=> exists arr prev,
w2n arr+16*witness_record_rows frame<=w2n hp /\
record_descriptor_array s top arr (witness_record_rows frame)lo hi /\
witness_record_branch s kinds live top frame /\
memory s top=panSem.Word prev /\active_witness_records s hp lo hi kinds live prev rest
end.

Fixpoint active_witness_record_cell (m:word_heap) (top:word 64) (frames:list witness_frame) (addr:word 64):Prop:=
match frames with
|[]=>False
|_::rest=>
addr=top \/addr=(top+n2w 16)%w \/addr=(top+n2w 24)%w \/
exists prev,m top=panSem.Word prev /\active_witness_record_cell m prev rest addr
end.

Theorem preserve_active_witness_records {F}(s t:state 64 F) old_heap new_heap lo hi
kinds live kinds' live' top frames:
active_witness_records s old_heap lo hi kinds live top frames ->w2n old_heap<=w2n new_heap ->
(forall n,live n ->live' n /\kinds' n=kinds n) ->
(forall a,w2n a+8<=w2n old_heap ->memory t a=memory s a) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
active_witness_records t new_heap lo hi kinds' live' top frames.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Grow Live Heap Scratch;[exact Logic.I|].
destruct Active as(arr & prev & Extent & (Pointer & Rows) & Branch & Link & Tail).
exists arr,prev;split;[lia|split].
- split.
+ rewrite Scratch;[exact Pointer|right;right;left;reflexivity].
+ intros i I;destruct(Rows i I)as(q & n & Cell & Span).
exists q,n;split;[|exact Span].
destruct Cell as(A & B);unfold descriptor;split.
* rewrite Heap;[exact A|rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset by
(pose proof(w2n_lt old_heap);lia);lia].
* rewrite Heap;[exact B|rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by
(pose proof(w2n_lt old_heap);lia);lia].
- split.
+ destruct frame as[|slot];[exact Logic.I|].
destruct Branch as(br & Old & Kind & P);destruct(Live br Old)as(New & Types).
exists br;split;[exact New|split;[congruence|]].
rewrite Scratch;[exact P|right;left;reflexivity].
+ split.
* rewrite Scratch;[exact Link|left;reflexivity].
* apply(IH prev Tail Grow Live Heap);intros a Seat;apply Scratch;right;right;right.
exists prev;exact(conj Link Seat).
Qed.

Lemma advance_owned_branch_record {F}(s:state 64 F)hp lo hi kinds live top rest j j':
active_witness_records s hp lo hi kinds live top (BranchFrame j::rest) ->
active_witness_records s hp lo hi kinds live top (BranchFrame j'::rest).
Proof. exact(fun A=>A). Qed.

Theorem active_record_observations_in_scratch top frames (m:word_heap) floor ceiling a:
witness_chain m floor ceiling top frames ->
ceiling<=dimword 64 ->active_witness_record_cell m top frames a ->
floor<=w2n a /\w2n a+8<=ceiling.
Proof.
revert top floor;induction frames as[|frame rest IH];intros top floor Chain Limit Cell;[contradiction|].
destruct Chain as(_ & Low & High & _ & prev & Link & Tail).
destruct Cell as[->|[->|[->|(next & W & Later)]]].
- lia.
- rewrite frame_slot_offset by lia;lia.
- rewrite frame_slot_offset by lia;lia.
- rewrite Link in W;injection W as <-.
destruct(IH prev (w2n top+88)Tail Limit Later);lia.
Qed.

Theorem active_record_observations_avoid_metadata (m:word_heap) top frame rest floor ceiling a off:
witness_chain m floor ceiling top(frame::rest) ->ceiling<=dimword 64 ->
active_witness_record_cell m top(frame::rest)a ->(off=32 \/off=40 \/off=80) ->
a<>(top+n2w off)%w.
Proof.
intros (_ & Low & High & _ & prev & Link & Tail) Limit Observe Metadata Eq.
assert(Small:off<88)by(destruct Metadata as[->|[->| ->]];lia).
assert(W:w2n(top+n2w off)%w=w2n top+off)by(apply frame_slot_offset;lia).
apply(f_equal w2n)in Eq;rewrite W in Eq.
destruct Observe as[->|[->|[->|(next & Current & Older)]]].
- destruct Metadata as[->|[->| ->]];lia.
- rewrite frame_slot_offset in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite frame_slot_offset in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite Link in Current;injection Current as <-.
destruct(active_record_observations_in_scratch prev rest m (w2n top+88)ceiling a Tail Limit Older);lia.
Qed.
End QaWq.

Module Qawf.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaWq Qa35 QZv QZ Qs4 Qlo QaG.

Open Scope N_scope.

Definition witness_range_separated (lo hi:N) kinds (live:word 64->Prop) :=
forall node,live node ->
w2n node+trie_block_bytes(kinds node)<=lo \/hi<=w2n node.

Definition witness_nodes_added_above (floor:N) (old new:word 64->Prop) :=
forall node,new node ->old node \/floor<=w2n node.

Lemma witness_range_survives_allocation lo hi floor kinds old kinds' live:
witness_range_separated lo hi kinds old ->hi<=floor ->
witness_nodes_added_above floor old live ->
(forall n,old n ->kinds' n=kinds n) ->
witness_range_separated lo hi kinds' live.
Proof.
intros SeparatedRanges Hi Fresh Kind n In.
destruct(Fresh n In)as[Was|Above];[rewrite Kind by exact Was;apply SeparatedRanges,Was|right;lia].
Qed.

Lemma witness_node_word_avoids_range lo hi limit kinds live node addr off:
trie_blocks limit live kinds ->limit<=dimword 64 ->live node ->
off+8<=trie_block_bytes(kinds node) ->
witness_range_separated lo hi kinds live ->
lo<=w2n addr ->w2n addr+8<=hi ->addr<>(node+n2w off)%w.
Proof.
intros (Fit & _) Limit In Room SeparatedRanges Low High Eq.
apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(specialize(Fit node In);lia).
destruct(SeparatedRanges node In);lia.
Qed.

Fixpoint separated_record_arrays (mem:word_heap) (top:word 64) frames kinds live:Prop:=
match frames with
|[]=>True
|f::rest=>exists arr prev,
mem(top+n2w 24)%w=panSem.Word arr /\mem top=panSem.Word prev /\
witness_range_separated (w2n arr)(w2n arr+16*witness_record_rows f) kinds live /\
separated_record_arrays mem prev rest kinds live
end.

Theorem old_record_arrays_stay_separated {F}(s t:state 64 F) hp lo hi kinds live kinds' more top frames:
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
witness_nodes_added_above (w2n hp) live more ->
(forall n,live n ->kinds' n=kinds n) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
separated_record_arrays (memory t) top frames kinds' more.
Proof.
revert top;induction frames as[|f rest IH];intros top Active Sep Fresh Kind Keep;[exact Logic.I|].
destruct Active as(arr & prev & Fit & (Arr & Rows) & Branch & Link & Tail).
destruct Sep as(arr' & prev' & Arr' & Link' & SeparatedRanges & Rest).
rewrite Arr in Arr';injection Arr' as ->.
rewrite Link in Link';injection Link' as ->.
exists arr',prev';split;[rewrite Keep;[exact Arr|right;right;left;reflexivity]|].
split;[rewrite Keep;[exact Link|now left]|].
split.
- exact(witness_range_survives_allocation _ _ _ _ _ _ _ SeparatedRanges Fit Fresh Kind).
- apply(IH prev' Tail Rest Fresh Kind).
intros a Seat;apply Keep;right;right;right;exists prev';exact(conj Link Seat).
Qed.
End Qawf.

Module QarZ.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Ast.
Import QbiU QbOU Qawc Qax Qae QQ QaG Qs4 Q2X QkM QpJ QaFv Qbff QeA QZ Qlo QT Qawf.

Open Scope N_scope.

Definition witness_forest {F}(s:state 64 F) (hp:word 64) lo hi kinds live :=
trie_blocks(w2n hp)live kinds /\
holds(trie_graph_assertion kinds live)(memory s) /\
holds(witness_value_slices lo hi kinds live)(memory s).

Theorem preserve_older_witness_graph (before after:word_heap) (base:word 64) kinds live:
trie_blocks(w2n base)live kinds ->
holds(trie_graph_assertion kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
holds(trie_graph_assertion kinds live)after.
Proof.
intros(Fit & _) Graph Frame;apply(holds_local _ before after);[|exact Graph].
intros a (node & In & At);apply Frame.
pose proof(Fit node In)as Bound.
destruct At as[->|Field].
- destruct(kinds node);cbn [trie_block_bytes]in Bound;lia.
- destruct(kinds node)eqn:Kind;cbn [trie_block_bytes]in Bound;try contradiction.
+ subst a;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
+ destruct Field as(i & Small & ->);unfold slot_address.
rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia.
Qed.

Theorem publish_witness_graph_node (before after:word_heap) (base:word 64) next lo hi kinds live kind:
trie_blocks(w2n base)live kinds ->w2n base+trie_block_bytes kind<=next ->
holds(trie_graph_assertion kinds live)before ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
after base=panSem.Word(trie_block_tag kind) ->
stored_edges(fun n=>live n \/n=base)kind after base ->
(forall off,trie_value_offset kind=Some off ->
trie_witness_span lo hi off(theWord(after(base+n2w off)%w))(theWord(after(base+n2w(off+8))%w))) ->
let more:=fun n=>live n \/n=base in let ks:=extended_kind kinds base kind in
trie_blocks next more ks /\holds(trie_graph_assertion ks more)after /\
holds(witness_value_slices lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag NewEdges NewValue more ks.
split;[apply allocate_trie_block;[exact Layout|exact Extent]|split].
- pose proof(preserve_older_witness_graph before after base kinds live Layout Graph Keep)as Old.
intros n [In| ->].
+ assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit & _);specialize(Fit base In).
destruct(kinds base);cbn [trie_block_bytes]in Fit;lia. }
unfold ks,extended_kind;destruct(decide _)as[E|_];[contradiction|].
destruct(Old n In)as(Item & Edges);split;[exact Item|].
apply(inherited_edges live more);[intros x H;left;exact H|exact Edges].
+ unfold ks,extended_kind;destruct(decide _)as[_|Ne];[|contradiction].
split;[rewrite Tag;reflexivity|exact NewEdges].
- exact(publish_witness_values before after base lo hi kinds live kind Layout Values Keep NewValue).
Qed.

Theorem publish_hashed_witness_node (before after:word_heap) (base:word 64) next lo hi kinds live:
trie_blocks(w2n base)live kinds ->w2n base+32<=next ->
holds(trie_graph_assertion kinds live)before ->
holds(witness_value_slices lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
after base=panSem.Word(n2w 0) ->
let more:=fun n=>live n \/n=base in let ks:=extended_kind kinds base hashed_block in
trie_blocks next more ks /\holds(trie_graph_assertion ks more)after /\
holds(witness_value_slices lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag.
exact(publish_witness_graph_node before after base next lo hi kinds live hashed_block
Layout Extent Graph Values Keep Tag Logic.I (fun off H=>False_rect _ ltac:(discriminate H))).
Qed.


Theorem resolved_child_has_witness_graph {F}(s t:state 64 F)
(hp fp sp child:word 64) lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord child;ValWord(n2w 0);ValWord(n2w 0)])),t) ->
exists next ks more,arena_pointers t next fp sp /\ordered_arenas next fp sp /\
trie_blocks(w2n next)more ks /\holds(trie_graph_assertion ks more)(memory t) /\
holds(witness_value_slices lo hi ks more)(memory t) /\live_child more child /\
(forall n,live n ->more n /\ks n=kinds n) /\witness_nodes_added_above(w2n hp)live more.
Proof.
intros M Arena Order Layout Graph Values Run.
destruct(resolve_step_heap s t hp fp sp _ M Arena Order Run)as(Frame & Child).
pose proof(resolve_step_tag s t hp fp sp _ M Arena Order Run)as Tag.
destruct(resolve_step_post s t hp fp sp _ M Arena Order Run)
as(next & Grow & NextOrder & NextArena & _ & Result).
destruct(decide(child=n2w 0))as[->|Nonzero].
- exists next,kinds,live;split;[exact NextArena|split;[exact NextOrder|]].
split.
+ destruct Layout as(A & B);split;[intros n In;specialize(A n In);lia|exact B].
+ exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Frame)
(conj(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Frame)
(conj(or_introl eq_refl)(conj (fun n In=>conj In eq_refl)(fun n In=>or_introl In))))).
- destruct(Child child eq_refl)as[Bad| ->];[contradiction|].
assert(Room:w2n hp+32<=w2n next).
{ destruct Result as[(p & E & Fit)|(p & bytes & hash & E)];[injection E as <-;exact Fit|discriminate E]. }
destruct(publish_hashed_witness_node (memory s)(memory t)hp(w2n next)lo hi kinds live Layout Room
Graph Values Frame (Tag hp eq_refl Nonzero))as(Blocks & Structure & Payload).
exists next,(extended_kind kinds hp hashed_block),(fun n=>live n \/n=hp).
split;[exact NextArena|split;[exact NextOrder|split;[exact Blocks|split;[exact Structure|split;[exact Payload|]]]]].
split;[right;right;reflexivity|split].
+ intros n In;split;[now left|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
destruct Layout as(Fit & _);specialize(Fit hp In);destruct(kinds hp);cbn [trie_block_bytes]in Fit;lia.
+ intros q [In| ->];[now left|right;lia].
Qed.
End QarZ.

Module QbFM.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QarZ Qawf Qs4 Qlo QaFv QaG QpJ QeA QZ QkM.

Open Scope N_scope.

Theorem preserve_witness_forest_in_region {F}(s t:state 64 F) (hp:word 64) floor lo hi kinds live:
witness_forest s hp lo hi kinds live ->
witness_range_separated 0 floor kinds live ->
(forall a,floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
witness_forest t hp lo hi kinds live.
Proof.
intros (Layout & Graph & Values) Sep Keep.
assert(Lower:forall node,live node ->floor<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[trie_block_bytes]in Bad;lia. }
assert(W:forall node off,live node ->off+8<=trie_block_bytes(kinds node) ->
memory t(node+n2w off)%w=memory s(node+n2w off)%w).
{ intros node off In Fit.
pose proof(proj1 Layout node In)as Bound;pose proof(Lower node In)as Low.
assert(Address:w2n(node+n2w off)%w=w2n node+off)
by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
apply Keep;rewrite Address;lia. }
split;[exact Layout|split].
- intros node In;destruct(Graph node In)as(Tag & Edges);split.
+ rewrite Keep;[exact Tag|exact(Lower node In)|].
pose proof(proj1 Layout node In)as Fit;destruct(kinds node);cbn[trie_block_bytes]in Fit;lia.
+ destruct(kinds node)eqn:Kind;cbn [stored_edges]in *;try exact Logic.I.
* rewrite W;[exact Edges|exact In|rewrite Kind;reflexivity].
* intros slot B;unfold slot_at,slot_address;rewrite W.
-- exact(Edges slot B).
-- exact In.
-- rewrite Kind;cbn[trie_block_bytes];lia.
- intros node off In Offset;change(trie_witness_span lo hi off
(theWord(memory t(node+n2w off)%w))(theWord(memory t(node+n2w(off+8))%w))).
assert(Fit:off+16<=trie_block_bytes(kinds node)).
{ destruct(kinds node);cbn[trie_value_offset]in Offset;try discriminate Offset;
injection Offset as <-;cbn[trie_block_bytes];lia. }
rewrite !W by(assumption || lia);exact(Values node off In Offset).
Qed.
End QbFM.

Module QbKk.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaFt Qdn QiS Qt7 QbU Q6u QaN QdF QaJ QbFM Qawf QarZ QjB Qad Qae QQ QZ QaC QaI Qat QaA Qa0 QAw Qbn QJ QU QT QN QaL Qah Qba.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma world_field_address {F}(s:state 64 F) ws off:
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
eval s(global_field(strlit "ws")(n2w off))=Some(ValWord(ws+n2w off)%w).
Proof.
intro W;unfold global_field;cbn [eval extra.OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Local Lemma block_initializer_preserves_earlier {F}:@old_cell_tail F block_creation.
Proof.
change(@old_cell_tail F(Seq(allocate_global_bytes(strlit "bs")80)block_state_fields)).
apply allocate_field_tail;[discriminate|reflexivity|exact block_state_fields_preserve_input].
Qed.

Local Lemma cache_install_shape:
install_witness_cache=Store(global_field(strlit "ws")(n2w 32))(Var Local(strlit "t")).
Proof. reflexivity. Qed.

Theorem world_cache_initializer_keeps_word {F}(s t:state 64 F) ws a ret:
mapped s ->allocated_through(w2n a+8)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->a<>(ws+n2w 32)%w ->
evaluate(witness_cache_initializer,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros M (hp & Hp & Below & Limit) Ws Apart Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)
as(args & body & ls & shape & val & z & last & _ & L & _ & Call & Scalar & _ & Tail & ->).
destruct(shaped_one val Scalar)as(tab & ->).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
set(bound:=set_var (strlit "t")(ValWord tab)(set_locals(locals s)z))in Tail.
assert(Copy:memory z a=memory s a).
{ exact(constructor_heap_prefix callee z hp _ M Hp Limit Call a Below). }
assert(W:FLOOKUP(globals bound)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws)).
rewrite(run_keeps_key (strlit "ws") field_constructors world_state_unchanged_by_tables
(function_body guestFn_htab_new,callee)(proj1 M)ltac:(vm_compute;reflexivity) _ _ Call).
exact Ws. }
assert(Alloc:allocated_through(w2n a+8)(globals bound)).
{ exact(table_run_floor callee z (function_body guestFn_htab_new) _ (w2n a+8)
eq_refl M (ex_intro _ hp(conj Hp(conj Below Limit)))Call(or_intror(ex_intro _ _ eq_refl))). }
destruct(returning_sequence install_witness_cache block_creation bound last ret eq_refl Tail)
as(u & Store & Rest).
rewrite cache_install_shape in Store.
assert(T:has_word bound(strlit "t")tab)by apply bind_same.
destruct(stored_word bound u _ (Var Local(strlit "t")) _ tab(world_field_address bound ws 32 W)T Store)
as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & G).
assert(Map:mapped bound)by exact(mapped_preserved _ _ _ _ Call M).
change(memory last a=memory s a).
rewrite(block_initializer_preserves_earlier u last a ret (mapped_preserved _ _ _ _ Store Map)
ltac:(rewrite G;exact Alloc)Rest),Keep by exact Apart.
exact Copy.
Qed.

Theorem world_fields_install_witness_forest {F}(s t:state 64 F)
(hp ws root:word 64) floor lo hi kinds live ret:
mapped s ->allocated_through(w2n hp)(globals s) ->
allocated_through(w2n ws+40)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
has_word s(strlit "root")root ->w2n ws+40<=floor ->
witness_forest s hp lo hi kinds live ->witness_range_separated 0 floor kinds live ->
evaluate(world_state_fields,s)=(Some(panSem.Return ret),t) ->
memory t(ws+n2w 24)%w=panSem.Word root /\witness_forest t hp lo hi kinds live /\
forall a,allocated_through(w2n a+8)(globals s) ->a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a.
Proof.
intros M Alloc World Ws Root Low Forest Sep Run.
destruct World as(front & H & Fit & Top).
assert(Offsets:forall off,off<40 ->w2n(ws+n2w off)%w=w2n ws+off)
by(intros;apply frame_slot_offset;pose proof(w2n_lt front);lia).
rewrite witness_cache_initializer_shape in Run.
destruct(returning_sequence (Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))
witness_cache_initializer s t ret eq_refl Run)as(u & Put & Rest).
destruct(stored_word s u _ (Var Local(strlit "root")) _ root(world_field_address s ws 24 Ws)Root Put)
as(_ & Value & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(_ & G).
assert(Map:mapped u)by exact(mapped_preserved _ _ _ _ Put M).
assert(W:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws))by(exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ws"))G)Ws)).
assert(Keep:forall a,allocated_through(w2n a+8)(globals s) ->
a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a).
{ intros a Backed Apart24 Apart32.
rewrite(world_cache_initializer_keeps_word u t ws a ret Map ltac:(now rewrite G) W Apart32 Rest).
exact(Other a Apart24). }
split.
- rewrite(world_cache_initializer_keeps_word u t ws (ws+n2w 24)%w ret Map).
+ exact Value.
+ rewrite G;exists front;split;[exact H|rewrite Offsets by lia;lia].
+ exact W.
+ intro E;apply(f_equal w2n)in E;rewrite !Offsets in E by lia;lia.
+ exact Rest.
- split;[|exact Keep].
apply(preserve_witness_forest_in_region s t hp floor lo hi kinds live Forest Sep).
intros a Above Below.
assert(Distinct:forall off,off<40 ->a<>(ws+n2w off)%w).
{ intros off Small ->;rewrite Offsets in Above by exact Small;lia. }
apply Keep;[|exact(Distinct 24 ltac:(lia))|exact(Distinct 32 ltac:(lia))].
destruct Alloc as(top & Ptr & Bound & Ceiling).
exists top;split;[exact Ptr|lia].
Qed.
End QbKk.

Module QbKl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaFw Qa91 QaSF Qwq QaFt QbKk Qt7 QiS QcD QaC QbU Qb7 Qbu QaL QJ QaN QjB Qad Qae QQ QN QT QU Qba Qa0 QZ Qcy QaI QbQ Qat Qag QAw Qab Qci QaA Qax.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition state_init_guest:=function_body guestFn_state_init.
Local Definition world_store off key:prog 64:=Store(global_field(strlit "ws")(n2w off))(loc key).
Local Definition world_root_prefix:=before_mark public_root_mark state_init_guest.

Local Lemma world_root_prefix_shape:world_root_prefix=
Seq(allocate_global_bytes(strlit "ws")40)
(Seq(world_store 0 "nodedb")(Seq(world_store 8 "state_root")
(Seq(world_store 16 "codedb")panLang.Skip))).
Proof. reflexivity. Qed.

Local Lemma world_witness_prefix_keeps {F}(s t:state 64 F) (hp a:word 64):
mapped s ->heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->
evaluate(world_root_prefix,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Hp Range Run;rewrite world_root_prefix_shape in Run.
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Tail).
destruct(seq_done _ _ _ _ Tail)as(v & PutDb & Rest).
destruct(seq_done _ _ _ _ Rest)as(w & PutHash & Last).
destruct(seq_done _ _ _ _ Last)as(z & PutCode & End).
rewrite evaluate_eqn in End;injection End as <-.
destruct(allocate_global_layout s u (strlit "ws")40 hp (proj1 M) Hp(proj2 Range)eq_refl Alloc)
as(Room & Top & Aligned & G).
assert(Ws:FLOOKUP(globals u)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(H:allocated_through(w2n a+8)(globals u)).
{ exists(heap_next hp(n2w 40));rewrite G,!FLOOKUP_UPDATE;split;[reflexivity|lia]. }
destruct(store_keeps_bindings _ _ _ _ PutDb)as(_ & Gv).
destruct(store_keeps_bindings _ _ _ _ PutHash)as(_ & Gw).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mu.
pose proof(mapped_preserved _ _ _ _ PutDb Mu)as Mv.
pose proof(mapped_preserved _ _ _ _ PutHash Mv)as Mw.
rewrite(field_cell_store(strlit "ws")(n2w 16)(loc "codedb")eq_refl w z a hp Mw
ltac:(rewrite Gw,Gv;exact H)ltac:(rewrite Gw,Gv;exact Ws)(proj1 Range)(proj2 Range)PutCode).
rewrite(field_cell_store(strlit "ws")(n2w 8)(loc "state_root")eq_refl v w a hp Mv
ltac:(rewrite Gv;exact H)ltac:(rewrite Gv;exact Ws)(proj1 Range)(proj2 Range)PutHash).
rewrite(field_cell_store(strlit "ws")(n2w 0)(loc "nodedb")eq_refl u v a hp Mu
H Ws(proj1 Range)(proj2 Range)PutDb).
exact(allocated_call_safe Global(strlit "ws")(strlit "alloc")[Const(n2w 40)]
(or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp Range))Alloc).
Qed.

Theorem state_init_witness_entry {F}(s t:state 64 F) (hp db hash descriptors:word 64) n lo hi ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n descriptors+16*n<=w2n hp ->
has_word s(strlit "nodedb")db ->has_word s(strlit "state_root")hash ->
owned_witness_database s db descriptors n lo hi ->
evaluate(state_init_guest,s)=(Some(panSem.Return ret),t) ->
exists en last root (post closed:state 64 F),
reached state_init_guest s (function_body guestFn_decode_witness_to_mpt)en /\
has_word en(strlit "db")db /\has_word en(strlit "root_hash")hash /\
owned_witness_database en db descriptors n lo hi /\
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\
mapped en /\(forall fp sp,arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
arena_pointers en (heap_next hp(n2w 40))fp sp /\ordered_arenas (heap_next hp(n2w 40))fp sp) /\
w2n hp+40<=w2n(heap_next hp(n2w 40)) /\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp) /\memory en hp=panSem.Word db /\
FLOOKUP(locals post)(strlit "root")=Some root /\mapped post /\
memory post=memory last /\globals post=globals last /\
evaluate(world_state_fields,post)=(Some(panSem.Return ret),closed) /\
memory t=memory closed /\globals t=globals closed.
Proof.
intros M Hp Top Descs Db Hash Owner Run.
change(evaluate(Seq(allocate_global_bytes(strlit "ws")40)
(Seq(world_store 0 "nodedb")(Seq(world_store 8 "state_root")
(Seq(world_store 16 "codedb")root_binding))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence (allocate_global_bytes(strlit "ws")40) _ s t ret eq_refl Run)
as(x & Alloc & Rest).
destruct(returning_sequence (world_store 0 "nodedb") _ x t ret eq_refl Rest)as(y & PutDb & Rest').
destruct(returning_sequence (world_store 8 "state_root") _ y t ret eq_refl Rest')as(z & PutHash & Last).
destruct(returning_sequence (world_store 16 "codedb") root_binding z t ret eq_refl Last)as(u & PutCode & Body).
assert(At:reached state_init_guest s root_binding u).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ PutCode)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutHash)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutDb)].
eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Alloc)]. }
assert(Cut:evaluate(world_root_prefix,s)=(None,u)).
{ rewrite world_root_prefix_shape.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Alloc.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,PutDb.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,PutHash.
rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,PutCode.
rewrite evaluate_eqn;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ intros a Low;exact(world_witness_prefix_keeps s u hp a M Hp(conj Low Top)Cut). }
pose proof(table_run_floor s u world_root_prefix None(w2n hp)eq_refl M
ltac:(exists hp;split;[exact Hp|lia])Cut (or_introl eq_refl))as Floor.
destruct(evaluate_invariants _ _ _ _ Cut)as(Dom & _ & Endian & _).
assert(OwnerU:owned_witness_database u db descriptors n lo hi).
{ apply(owned_witness_database_keeps s u db descriptors n lo hi hp Owner Hp Floor).
- exact Dom.
- exact Endian.
- intros a Above Below;exact(Keep a Below).
- apply(descriptor_rows_stay s u descriptors hp n lo hi Descs
(proj2(owned_witness_database_lookup s db descriptors n lo hi Owner))).
intros a Above Below;exact(Keep a Below). }
assert(Locs:locals u=locals s).
{ rewrite(proj1(store_keeps_bindings _ _ _ _ PutCode)),(proj1(store_keeps_bindings _ _ _ _ PutHash)),
(proj1(store_keeps_bindings _ _ _ _ PutDb)).
exact(global_call_locals _ _ _ _ _ Alloc). }
assert(DbU:has_word u(strlit "nodedb")db)by(unfold has_word;rewrite Locs;exact Db).
assert(HashU:has_word u(strlit "state_root")hash)by(unfold has_word;rewrite Locs;exact Hash).
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Body)
as(args & pc & ls & rt & val & last & exit & Args & Look & Visit & Call & _ & _ & Suffix & Exit).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite DbU,HashU in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some
([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in * end.
lazymatch type of Suffix with evaluate(_,?entry)=_=>set(post:=entry)in * end.
destruct(allocate_global_layout s x (strlit "ws")40 hp (proj1 M)Hp Top eq_refl Alloc)
as(Room & Limit & Aligned & G).
assert(Global:globals en=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 40)))) |+
(strlit "ws",ValWord hp)).
{ unfold en;cbn [set_locals dec_clock set_clock globals].
rewrite(proj2(store_keeps_bindings _ _ _ _ PutCode)),
(proj2(store_keeps_bindings _ _ _ _ PutHash)),(proj2(store_keeps_bindings _ _ _ _ PutDb)).
exact G. }
assert(Map:mapped en)by exact(path_mapped _ _ _ _ M Visit).
assert(Arenas:forall fp sp,arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
arena_pointers en (heap_next hp(n2w 40))fp sp /\ordered_arenas (heap_next hp(n2w 40))fp sp).
{ intros fp sp Ptr (Base & _ & FpFloor & Between & High & _ & FpAligned & SpAligned).
split.
- unfold arena_pointers;rewrite Global,!FLOOKUP_UPDATE;exact(conj eq_refl(proj2 Ptr)).
- split;[lia|exact(conj Limit(conj FpFloor(conj Between(conj High(conj Aligned(conj FpAligned SpAligned))))))]. }
assert(Ws:FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp))by(rewrite Global,FLOOKUP_UPDATE;reflexivity).
assert(Installed:memory en hp=panSem.Word db).
{ assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(My:mapped y)by exact(mapped_preserved _ _ _ _ PutDb Mx).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ PutHash My).
assert(Wx:FLOOKUP(globals x)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Wy:FLOOKUP(globals y)(strlit "ws")=Some(ValWord hp))
by(rewrite(proj2(store_keeps_bindings _ _ _ _ PutDb));exact Wx).
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord hp))
by(rewrite(proj2(store_keeps_bindings _ _ _ _ PutHash));exact Wy).
assert(Dx:has_word x(strlit "nodedb")db)by(unfold has_word;rewrite(global_call_locals _ _ _ _ _ Alloc);exact Db).
pose proof(world_field_address x hp 0 Wx)as Addr.
rewrite(proj1 WORD_ADD_0)in Addr.
destruct(stored_word x y _ (loc "nodedb") _ db Addr Dx PutDb)as(_ & Pointer & _).
assert(Offsets:forall off,off<=16 ->w2n(hp+n2w off)%w=w2n hp+off)
by(intros;apply frame_slot_offset;pose proof(w2n_lt(heap_next hp(n2w 40)));lia).
change(memory u hp=panSem.Word db).
rewrite(store_above z u _ _ _ (w2n hp+1) Mz (world_field_address z hp 16 Wz)
ltac:(rewrite Offsets by lia;lia) PutCode hp ltac:(lia)).
rewrite(store_above y z _ _ _ (w2n hp+1) My (world_field_address y hp 8 Wy)
ltac:(rewrite Offsets by lia;lia) PutHash hp ltac:(lia)).
exact Pointer. }
assert(LocalRoot:FLOOKUP(locals post)(strlit "root")=Some val)
by(unfold post;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapPost:mapped post)by exact(mapped_preserved _ _ _ _ Call Map).
exists en,last,val,post,exit.
split;[exact Visit|split;[reflexivity|split;[reflexivity|split]]].
- destruct OwnerU as(keys & nodes & order & cap & Index & Count & Extent & Layout).
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj Extent Layout))).
- split;[exact Call|split;[exact Map|split;[exact Arenas|]]].
split;[exact Room|split;[exact Ws|split;[exact Installed|split;[exact LocalRoot|split;[exact MapPost|]]]]].
split;[reflexivity|split;[reflexivity|split;[exact Suffix|]]].
exact(conj(f_equal (@memory _ _)Exit)(f_equal (@globals _ _)Exit)).
Qed.
End QbKl.

Module Qajv.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbH Qaf Qbo ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbU Qit Qkr QbV Qax Qae QQ QT QaL QaA Qao Qa1 Qau.
Import QU Qie Qat Qux Qes QlG QaG Qa8 QdD.
Local Opaque evaluate guest_table.
Import Qvb QcX Qyz Qg7 Qcs QgO Qaa.
Import QaB.
Lemma returning_binding_state {F} k sh f args q root (start s t:state 64 F) ret :
reached root start (DecCall k sh f args q) s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP (eval s) args=Some vs /\ lookup_code (code s) f vs=Some(b,(ls,rt)) /\
reached root start b (set_locals ls (dec_clock s)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q (set_var k val (set_locals(locals s)z)) /\
evaluate(q,set_var k val (set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate].
destruct (clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct (evaluate(b,_)) as [[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct (evaluate(q,_)) as [r last] eqn:Tail;injection E as -> <-.
assert (Entry:entry_call s f args b ls rt) by (exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
Qed.
Lemma marked_scope_path {F} (s t:state 64 F) key size tail hp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(marked_buffer key size tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F), reached (marked_buffer key size tail) s tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=guest_table /\has_word u(strlit "mark")hp /\has_word u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w size))) /\
w2n hp+size<=w2n(heap_next hp(n2w size)) /\w2n(heap_next hp(n2w size))<=w2n heap_limit /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last /\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s) E) as (v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & _ & Mark & R0 & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as (-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ R0 E0) as (vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & _ & Allocate & R1 & E1 & ->).
unfold lookup_code in L1;rewrite (C:code m=guest_table),alloc_lookup_fields in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a) in * end.
assert(Bytes:has_word alloc(strlit "n")(n2w size)) by (unfold alloc,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return alloc z1 _ tmp C Bytes Allocate) as (base & At & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact R1|];split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)|]].
unfold has_word,m;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8 (split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
End Qajv.

Module QbUI.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaSF Qa78 Qbn QJ Qaf QaL Qac QkD Qnt QUk Qat QU QN QT QaA Qajv Qaw1 QpF Qax Qae QQ.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition witness_root_body:=function_body guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=function_body guestFn__decode_witness_node.

Definition witness_hash_suffix:prog 64:=
match witness_root_body with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ q))))=>q
|_=>Skip end.

Local Lemma return_nonempty_root_prefix {F}(s t:state 64 F) g tail v:
v<>ValWord(n2w 0) ->
evaluate(Seq(If g (panLang.Return(Const(n2w 0)))panLang.Skip)tail,s)=
(Some(panSem.Return v),t) ->
evaluate(If g (panLang.Return(Const(n2w 0)))panLang.Skip,s)=(None,s) /\
evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros Nonzero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run|-*;cbn[evaluate_body]in Run|-*.
destruct(eval s g)as[[[test]| |]|];try discriminate Run.
destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run.
destruct(_<=?_)in Run;[injection Run as Eq _;congruence|discriminate Run].
- rewrite(evaluate_eqn panLang.Skip)in Run|-*;auto.
Qed.

Local Example decode_root_lookup_names:
FLOOKUP guest_table(strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],
(function_body guestFn_memeq,One)) /\
FLOOKUP guest_table(strlit "nodedb_lookup")=
Some([(strlit "db",One);(strlit "hash",One)],
(function_body guestFn_nodedb_lookup,Comb[One;One;One])) /\
FLOOKUP guest_table(strlit "_decode_witness_node")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(decode_root_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem returned_witness_root_input {F}(s t:state 64 F) db hash arr count lo hi ret:
code s=guest_table ->has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
witness_database_rows s db arr count lo hi ->
evaluate(witness_root_body,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->
exists en final p n child (post closed:state 64 F),
reached witness_root_body s decode_root_body en /\
has_word en(strlit "db")db /\has_word en(strlit "p")p /\has_word en(strlit "n")n /\
lo<=w2n p /\w2n p+w2n n<=hi /\
evaluate(decode_root_body,en)=(Some(panSem.Return child),final) /\
(forall hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
QpF.framed s en hp fp sp) /\
FLOOKUP(locals post)(strlit "nd")=Some child /\has_word post(strlit "root_hash")hash /\
code post=guest_table /\memory post=memory final /\globals post=globals final /\
evaluate(witness_hash_suffix,post)=(Some(panSem.Return ret),closed) /\
memory t=memory closed /\globals t=globals closed.
Proof.
intros C DB H Owned Run Nonzero.
destruct(decode_root_lookup_names)as(EqualDecl & LookupDecl & DecodeDecl).
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root witness_root_body s) Run)
as(args & body & ls & shape & eq & compared & last & _ & Found & _ & Compare & AtComp & Rest & ExitCompare).
unfold lookup_code in Found;rewrite C,EqualDecl in Found.
destruct(_ && _)%bool;[injection Found as <- <- <-|discriminate Found].
lazymatch type of Compare with evaluate(_,?st)=_ =>
pose proof(comparison_preserves_frame st compared _ C Compare)as Frame end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(comp:=st) in * end.
assert(Ccomp:code comp=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)C).
destruct(return_nonempty_root_prefix comp last _ _ _ Nonzero Rest)as(Skip & Query).
assert(DbComp:has_word comp(strlit "db")db)
by(unfold comp,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DB).
assert(Hcomp:has_word comp(strlit "root_hash")hash)
by(unfold comp,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
lazymatch type of Rest with evaluate(Seq ?a ?b,_)=_ =>
pose proof(reached_child _ _ _ _ _ _ AtComp(seq_right_run a b comp comp Skip))as AtQuery
end.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ AtQuery Query)
as(vs & qb & qls & qsh & result & found & final & Args & Look & _ & Read & AtNear & Tail & ExitQuery).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbComp,Hcomp in Args;injection Args as <-.
rewrite Ccomp in Look;pose proof Look as LookupFrame.
unfold lookup_code in Look;rewrite LookupDecl in Look.
destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(witness_database_result_shape entry found result Read)as[Miss|(vp & vn & Hit)].
{ subst result.
lazymatch type of Tail with evaluate(Seq(If ?g ?ok _) _,?st)=_ =>
set(at_guard:=st) in *;
assert(Yes:eval at_guard g=Some(ValWord(n2w 1)))by
(unfold at_guard;cbn[eval set_var set_locals locals witness_leaf_value];rewrite FLOOKUP_UPDATE;reflexivity);
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Yes in Tail;
destruct(evaluate(ok,at_guard))as[[out|]done]eqn:Fail
end.
all:assert(Cguard:code at_guard=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
- injection Tail as CodeFail _;subst out;exfalso;exact(mpt_fail_cannot_finish _ _ _ _ Cguard Fail I).
- exfalso;exact(mpt_fail_cannot_finish _ _ _ _ Cguard Fail I). }
subst result.
lazymatch type of Tail with evaluate(_,?st)=_=>set(near_decode:=st)in * end.
assert(Cnear:code near_decode=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
lazymatch type of Tail with evaluate(Seq(If ?g ?ok panLang.Skip) ?q,near_decode)=_ =>
destruct(returning_sequence (If g ok panLang.Skip)q near_decode final ret eq_refl Tail)
as(guarded & Guard & Decode);
pose proof(mpt_fail_guard g _ near_decode guarded Cnear Guard)as Same;
subst guarded;
pose proof(reached_child _ _ _ _ _ _ AtNear
(seq_right_run (If g ok panLang.Skip)q near_decode near_decode Guard))as DecoderCall
end.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ DecoderCall Decode)
as(vs & dbd & dls & dsh & child & decoded & wrapper_tail & DArgs & DLook & AtDecode & DRun & _ & After & ExitDecode).
assert(R:FLOOKUP(locals near_decode)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))
by(unfold near_decode;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(DbNear:has_word near_decode(strlit "db")db)
by(unfold near_decode,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DbComp).
cbn[extra.OPT_MMAP eval]in DArgs;rewrite DbNear,R in DArgs;injection DArgs as <-.
unfold lookup_code in DLook;rewrite Cnear,DecodeDecl in DLook.
destruct(_ && _)%bool eqn:Shape in DLook;[injection DLook as <- <- <-|discriminate DLook].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
assert(Shapes:shape_of vp=One /\shape_of vn=One).
{ inversion Shape as[|a b xs ys _ Next];subst.
inversion Next as[|c d cs ds P Last];subst.
inversion Last as[|e h es hs N _];split;symmetry;assumption. }
destruct(shaped_one vp(proj1 Shapes))as(p & ->).
destruct(shaped_one vn(proj2 Shapes))as(n & ->).
assert(Rows: witness_database_rows entry db arr count lo hi).
{ change(witness_database_rows(state_frame entry)db arr count lo hi).
change(state_frame compared=state_frame s)in Frame.
change(witness_database_rows(state_frame compared)db arr count lo hi).
rewrite Frame;exact Owned. }
destruct(returned_witness_database_hit entry found db hash arr count lo hi p n Ccomp
eq_refl eq_refl Rows Read)as(_ & _ & _ & Bounds).
lazymatch type of DRun with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of After with evaluate(_,?st)=_=>set(post:=st) in * end.
assert(Orig:state_frame entry=state_frame s)
by(change(state_frame compared=state_frame s);exact Frame).
assert(EntryFrame:forall hp fp sp,mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
QpF.framed s en hp fp sp).
{ intros hp fp sp Map Arena Order.
pose proof(f_equal (@memory _ _)Orig)as Mem;change(memory entry=memory s)in Mem.
pose proof(f_equal (@globals _ _)Orig)as G;change(globals entry=globals s)in G.
pose proof(f_equal (@memaddrs _ _)Orig)as Dom;change(memaddrs entry=memaddrs s)in Dom.
pose proof(f_equal (@be _ _)Orig)as Endian;change(be entry=be s)in Endian.
assert(E:QpF.framed s entry hp fp sp).
{ split;[exact(conj Ccomp(eq_trans Dom(proj2 Map)))|split;[exact Order|]].
split;[unfold arena_pointers;rewrite G;exact Arena|].
split;[exact(conj Dom(conj Endian(fun a _=>f_equal(fun m=>m a)Mem)))|
intros a _;exact(f_equal(fun m=>m a)Mem)]. }
exact(database_lookup_frame _ _ _ _ LookupFrame s entry found hp fp sp _ E Read). }
assert(HashPost:has_word post(strlit "root_hash")hash).
{ unfold post,near_decode,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hcomp. }
assert(NodePost:FLOOKUP(locals post)(strlit "nd")=Some child).
{ unfold post;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cpost:code post=guest_table).
{ unfold post;cbn [set_var set_locals code].
rewrite(evaluate_code_invariant _ _ _ _ DRun);exact Cnear. }
assert(Mem:memory t=memory wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
assert(Glob:globals t=globals wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
exists en,decoded,p,n,child,post,wrapper_tail;split;[exact AtDecode|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
split;[tauto|split;[tauto|split;[exact DRun|split;[exact EntryFrame|]]]].
exact(conj NodePost(conj HashPost(conj Cpost(conj eq_refl(conj eq_refl(conj After(conj Mem Glob))))))).
Qed.
End QbUI.

Module QbKm.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbKj Qa35 QbOV Qqp QbuJ QbiT QaAe QaET QbFf Qaj9 QaBx Qa9L QZv QaxL Qax Qae Qa6 QgO QaAC QaWq QarZ Qbff QaFv QaG QpJ QkM QeA Qs4 Qlo Qawf QZ QQ Qad QT QU.

Open Scope N_scope.

Definition witness_step_fields {F}(s:state 64 F) (hp:word 64) lo hi kinds live out:Prop:=
(exists node,out=panSem.RStruct[ValWord(n2w 0);ValWord node] /\live_child live node) \/
(exists frame record arr,out=built_record record /\
(frame=ExtensionFrame \/frame=BranchFrame 0) /\
w2n arr+16*witness_record_rows frame<=w2n hp /\
record_descriptor_array s record arr(witness_record_rows frame)lo hi /\
witness_record_branch s kinds live record frame /\frame_fields(memory s)record frame /\
witness_range_separated(w2n arr)(w2n arr+16*witness_record_rows frame)kinds live).

Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->trie_blocks hp live kinds ->trie_blocks upper live kinds.
Proof.
intros Grow [Fit Sep];split;[intros n In;exact(N.le_trans _ _ _ (Fit n In)Grow)|exact Sep].
Qed.

Local Lemma fresh_kind_extends (hp base:word 64) kinds live kind:
trie_blocks(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\extended_kind kinds base kind node=kinds node.
Proof.
intros(Fit & _) Grow n In;split;[left;exact In|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn [trie_block_bytes]in Fit;lia.
Qed.

Theorem decoded_step_publishes_witness_forest {F}(s t:state 64 F)
(hp fp sp input size:word 64) lo hi kinds live out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
witness_forest s hp lo hi kinds live ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next ks more,heap_ptr_at t next /\w2n hp<=w2n next /\
witness_forest t next lo hi ks more /\
(forall n,live n ->more n /\ks n=kinds n) /\
witness_nodes_added_above(w2n hp)live more /\
witness_step_fields t next lo hi ks more out.
Proof.
intros M Arena Order P N Low High Upper (Layout & Graph & Values) Run.
pose proof(decode_step_old_heap s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(preserve_older_witness_graph _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(decoded_step_witness_rows_state s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty & End)|(count & entry & final & Map & Pointers & ArenaOrder & Size & Arr & Rows & Pe & Ne & Mem & G & Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
left;exists(n2w 0);split;[exact Empty|left;reflexivity]. }
destruct Case as[(-> & Pair)|(-> & Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=heap_next hp(n2w 32))in *.
destruct(pair_prefix_old_heap entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm & end_arm & base & path & plen & flag & MappedArm & PtrArm & OrderArm & GrowArm &
OldCells & A & Ps & Ns & Compact & GArm & MArm & Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(older_heap_keeps_descriptors entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(pair_arms arm end_arm out Arm)as[Leaf|Extension].
+ destruct(decoded_witness_leaf_fields arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia) Compact Ps Ns Leaf)
as(ptr & len & Answer & Value & Length & L & H & Tag).
destruct(decode_leaf_node arm end_arm base fp sp path plen flag input size out MappedArm
PtrArm OrderArm Compact Ps Ns Leaf)as(_ & Room & Next & _ & _).
set(next:=heap_next base(n2w 64))in *.
set(ks:=extended_kind kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live leaf_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload (fun _ _=>eq_refl)
ltac:(rewrite Mem,MArm;exact Tag) Logic.I
(fresh_witness_leaf_value (memory t)base lo hi ptr len
ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))
as(New & NewGraph & NewValue).
exists next,ks,more;split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
left;exists base;split;[exact Answer|right;right;reflexivity].
+ destruct(returned_witness_extension_record arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record & Answer & Record & _).
destruct(extension_record_owner arm end_arm base fp sp(n2w 0)[]hp input size path plen
(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)
as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)(conj Structure Payload))|
split;[intros q Q;auto|]].
split;[intros q Q;now left|].
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
* unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem,MArm;exact Record.
* split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=heap_next hp(n2w 272))in *.
change(w2n hp+272<=w2n base)in Size.
destruct(returned_witness_branch_fields entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record & Answer & Record & Link & Tag & Zeros).
destruct(decode_branch_node entry final base fp sp(n2w 0)[]hp input size out Map Pointers
ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
set(next:=heap_next base(n2w 176))in *.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(rounded_heap_interval base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:stored_edges(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold slot_at,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live branch_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload(fun _ _=>eq_refl)
ltac:(rewrite Mem;exact Tag)NextEdges(fresh_witness_branch_value _ _ _ _ Zero))
as(New & NewGraph & NewValue).
exists next,(extended_kind kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold heap_ptr_at;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+ unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem;exact Record.
+ split.
* exists base;split;[right;reflexivity|split;[unfold extended_kind;destruct(decide _);congruence|rewrite Mem;exact Link]].
* split;[rewrite Mem;exact Fields|].
intros q [Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
End QbKm.

Module QbFN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbKm QaI4 Qa7V QaET Qa6 QaB0 Qaj9 QaBx Q2V QaWq Qa35 QaEf QeR QZv Qax9 Qax Qae QbiT QaxL QaAe QarZ Qbff QaFv QaG Qs4 Qlo QaFw Qa91 Qad QZ QT QQ QN QU QaB Qa0 Qaj QaNN Qqp QbuJ Qba QaC QaI QbQ Qawf.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma decode_arm_shape:
decode_arm=DecCall(strlit "d") (Comb [One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")] decode_tail.
Proof. reflexivity. Qed.

Local Lemma decoder_step_lookup:
FLOOKUP guest_table(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_step,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma step_same_frame (m:word_heap) q f g:
frame_fields m q f ->frame_fields m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn [frame_fields];try reflexivity.
- intros A (_ & B & _);rewrite A in B;discriminate B.
- intros (_ & A & _) B;rewrite A in B;discriminate B.
- intros (I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.

Local Lemma install_preserves_word {F}(s t:state 64 F) q top frame name w:
name<>top_key ->name<>strlit "slot" ->name<>empty_mode ->
FLOOKUP(locals s)(strlit "d")=Some(built_record q) ->
frame_fields(memory s)q frame ->w2n q+88<=dimword 64 ->
has_word s top_key top ->has_word s name w ->
evaluate(install_witness,s)=(None,t) ->has_word t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(seq_done _ _ _ _ Run)as(u & Link & More).
destruct(seq_done _ _ _ _ More)as(v & PutTop & More').
destruct(seq_done _ _ _ _ More')as(z & Select & PutMode).
destruct(store_keeps_bindings _ _ _ _ Link)as(L & _).
destruct(assignment_state _ _ _ _ PutTop)as(value & Value & ->).
cbn [eval] in Value;rewrite L,D in Value;injection Value as <-.
set(entry:=set_var top_key(ValWord q)u)in *.
assert(T:has_word entry top_key q)by apply bind_same.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn [set_var set_locals memory].
assert(Addr:eval s (Op Add [pushed_pointer;Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_word s u _ (Var Local top_key) q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
assert(Fields':frame_fields(memory entry)q frame).
{ destruct frame;cbn [frame_fields]in *;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(select_slot entry z q frame T Fields' Select)in PutMode.
destruct(assignment_state _ _ _ _ PutMode)as(value & _ & ->).
apply(bind_other _ empty_mode value name w ltac:(congruence)).
apply(bind_other _ (strlit "slot") (ValWord(first_slot frame)) name w ltac:(congruence)).
unfold entry;apply(bind_other _ top_key (ValWord q) name w ltac:(congruence)).
unfold has_word in *;rewrite L;exact W.
Qed.

Theorem decode_iteration_keeps_graph {F}(s t:state 64 F)
(hp fp sp db originals top input size:word 64)n lo hi frames kinds live:
witness_configuration s hp fp sp top frames 1 ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
witness_forest s hp lo hi kinds live ->
has_word s(strlit "db")db ->
has_word s(strlit "cur_p")input ->has_word s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next scratch top' frames' mode ks more,
w2n hp<=w2n next /\witness_configuration t next fp scratch top' frames' mode /\
owned_witness_database t db originals n lo hi /\
active_witness_records t next lo hi ks more top' frames' /\
separated_record_arrays (memory t) top' frames' ks more /\
witness_forest t next lo hi ks more /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\
(forall n0,live n0 ->ks n0=kinds n0) /\
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) /\
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,frames'=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))).
Proof.
intros (M & Ptrs & Order & Top & Mode & Chain & Owners & _) Owned Size Rows Separated Forest
Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(enter_decode s Mode),decode_arm_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & L & Call & Tail & Exit).
rewrite(proj1 M)in L.
destruct(decode_step_call _ _ _ _ (dec_clock s) z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next & Grow & Post).
cbn [extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as <-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock s))in Call.
assert(P:has_word callee(strlit "p")input).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:has_word callee(strlit "n")size).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)
by(exact(decode_step_old_heap callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(decoded_step_publishes_witness_forest callee z hp fp sp input size lo hi kinds live val
M Ptrs Order P N Low High Cap Forest Call)
as(forest_heap & ks & more & Heap & _ & (Blocks & Graph & Values) & Extends & NewAbove & Fields).
destruct(decode_iteration_slice s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)
as(ScratchKeep & _).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(active_record_observations_in_scratch top frames (memory s)(w2n sp)scratchEnd a
Chain ltac:(vm_compute;discriminate) A);lia. }
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->has_word s k w ->has_word entry k w).
{ intros k w Diff W;unfold entry;apply bind_other;[congruence|exact W]. }
assert(T:has_word entry top_key top)by exact(EntryWord top_key top ltac:(discriminate) Top).
assert(Leave:forall k w,k<>strlit "d" ->has_word u k w ->has_word t k w).
{ intros k w Diff W;rewrite Exit;apply leave_word;[congruence|exact W]. }
match goal with |- ?goal => assert(Finish:forall scratch new_top new_frames mode,
arena_pointers t next fp scratch ->ordered_arenas next fp scratch ->
heap_ptr_at z next ->
witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->
branch_owners(memory t)new_top new_frames(w2n next) ->
has_word t top_key new_top ->has_word t empty_mode(n2w mode) ->
live_mode t next new_frames mode ->
(forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->
active_witness_records t next lo hi ks more top frames /\
separated_record_arrays (memory t) top frames ks more /\
(active_witness_records t next lo hi ks more new_top new_frames ->
separated_record_arrays (memory t) new_top new_frames ks more ->
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) ->
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,new_frames=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))) ->
goal)) end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more
top frames Rows Separated NewAbove (fun n0 H=>proj2(Extends n0 H)) KeepRecords)|].
intros Active Sep Locals Choice.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(owned_witness_database_keeps s t db originals n lo hi hp Owned (proj1 Ptrs)
_ Dom Endian _ _).
+ exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+ intros a _ Fits;exact(Old a Fits).
+ refine(descriptor_rows_stay s t originals hp n lo hi Size
(proj2(owned_witness_database_lookup s db originals n lo hi Owned)) _).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj (fun n0 H=>proj2(Extends n0 H))(conj Locals Choice))))].
exact(conj Blocks(conj(preserve_older_witness_graph _ _ next _ _ Blocks Graph Keep)
(preserve_older_witness_values _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with |- ?goal =>
assert(ReturnChild:forall child,val=panSem.RStruct [ValWord(n2w 0);ValWord child] ->
w2n child+32<=w2n next ->arena_pointers z next fp sp ->ordered_arenas next fp sp ->
witness_chain(memory z)(w2n sp)scratchEnd top frames ->
branch_owners(memory z)top frames(w2n next) ->goal)
end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(child_decode_tail entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:arena_pointers t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:has_word t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) (strlit "result") child
ltac:(discriminate));apply bind_same. }
assert(Result:live_child more child).
{ destruct Fields as[(child' & Ans & In)|(f & rec & arr & Ans & _)];
rewrite Answer in Ans;[injection Ans as <-;exact In|unfold built_record in Ans;discriminate Ans]. }
assert(Top':has_word t top_key top).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) top_key top ltac:(discriminate)).
apply(bind_other _ (strlit "result") (ValWord child) top_key top ltac:(discriminate));exact T. }
assert(Mode':has_word t empty_mode(n2w 0))
by(apply Leave;[discriminate|rewrite U;apply bind_same]).
destruct(Finish sp top frames 0 End Ord (proj1 Arena)
ltac:(rewrite Mem;exact Ch) ltac:(rewrite Mem;exact Own) Top' Mode'
ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal (fun m=>m a)Mem))
as(Active & Sep & Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) k w ltac:(congruence)).
apply(bind_other _ (strlit "result") (ValWord child) k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V & Arena & Ord & Ch & Own)|
[(child & V & Fit & Arena & Ord & Ch & Own)|(f & (q & V & NZ & Floor & Room & Arena & Ord & PhysicalFields & Ch) & Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child & Ans & _)|(frame & record & arr & Ans & Fresh & Extent & Desc & Branch & Frame & SepNew)].
{ rewrite V in Ans;unfold built_record in Ans;discriminate Ans. }
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame (memory z) q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record & Ans & Own & OldOwn).
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(record_decode_tail entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(install_witness_state entry u (ValWord(n2w 1)) q top (w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)
as(Ch' & Top' & Mode' & Slot & G & _).
pose proof(install_branch_owners entry u (ValWord(n2w 1)) q top
(w2n sp)scratchEnd frames f (w2n next) D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)
as Own'.
destruct(install_write_address entry u (ValWord(n2w 1)) q top D T Install)as(Link & Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_ & B & A & C & _);lia. }
assert(End:arena_pointers t next fp q).
{ rewrite Exit;change(arena_pointers u next fp q);unfold arena_pointers;rewrite G;exact Arena. }
assert(TopFinal:has_word t top_key q)by exact(Leave top_key q ltac:(discriminate) Top').
assert(MdFinal:has_word t empty_mode(n2w 2))by exact(Leave empty_mode (n2w 2) ltac:(discriminate) Mode').
assert(SlotFinal:has_word t(strlit "slot")(first_slot f))
by exact(Leave (strlit "slot") (first_slot f) ltac:(discriminate) Slot).
destruct(Finish q q (f::frames) 2 End Ord (proj1 Arena)
ltac:(rewrite Exit;exact Ch') ltac:(rewrite Exit;exact Own') TopFinal MdFinal
ltac:(left;split;[reflexivity|discriminate]) KeepNew)as(Old & SepOld & Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
apply Finish'.
+ change(exists a prev,w2n a+16*witness_record_rows f<=w2n next /\
record_descriptor_array t q a(witness_record_rows f)lo hi /\
witness_record_branch t ks more q f /\memory t q=panSem.Word prev /\
active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
* destruct Desc as(A & B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
--
exact(older_heap_keeps_descriptors z t arr (witness_record_rows f)next lo hi KeepNew Extent B).
* split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br & In & K & Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+ exists arr,top;split.
* rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
* split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+ intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
* rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
* apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields
ltac:(pose proof(w2n_lt sp);lia) T (EntryWord k w Diff W) Install).
+ right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
Qed.
End QbFN.

Module QbKn.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qax Qat QaT Qnt Qawc QpF QanD Qagz QaSF Qa78.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition resolved_reference (ptr len hash:word 64):panSem.v 64:=
panSem.RStruct[ValWord(n2w 1);ValWord ptr;ValWord len;ValWord hash].

Local Example reference_database_lookup:
FLOOKUP guest_table(strlit "nodedb_lookup")=
Some([(strlit "db",One);(strlit "hash",One)],
(function_body guestFn_nodedb_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem returned_witness_reference_span {F}(s t:state 64 F) hp fp sp db arr count lo hi
input size ptr len hash:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "db")db ->has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->
(forall en,framed s en hp fp sp ->witness_database_rows en db arr count lo hi) ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(resolved_reference ptr len hash)),t) ->
lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros M Arena Order Db P N Low High Owned Run.
unfold function_body in Run;cbn[guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & u & _ & Prefix & ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(after_caught_rlp _ _ _ _ start u _ (proj1 M) Prefix)
as(args & pc & ls & rt & item & z & _ & Look & Read & Rest).
set(entry:=set_locals ls(dec_clock start))in *.
assert(Pre:framed s entry hp fp sp)
by(split;[exact M|split;[exact Order|split;[exact Arena|split;repeat split;intros;reflexivity]]]).
pose proof(item_framed _ _ _ _ Look s entry z hp fp sp item Pre Read)as Post.
destruct(returned_item_words _ _ _ _ entry z item Look(proj1 M)Read)
as(tag & key & keylen & total & ->).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st) in * end.
assert(It:FLOOKUP(locals parsed)(strlit "it")=
Some(panSem.RStruct[ValWord tag;ValWord key;ValWord keylen;ValWord total]))
by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply return_path_split in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(return_four _ _ _ _ parsed _ _ Inline)as(a & b & c & d & _ & B & C & _ & Val & _).
unfold resolved_reference in Val;injection Val as _ BP CN _.
assert(Pt:has_word parsed(strlit "p")input)
by(unfold parsed,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:has_word parsed(strlit "n")size)
by(unfold parsed,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn[eval]in B,C;rewrite Pt in B;rewrite Nt in C;injection B as VB;injection C as VC;subst b c;injection BP as WP;injection CN as WN;subst ptr len;exact(conj Low High). }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(return_four _ _ _ _ _ _ _ Empty)as(a & b & c & d & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
assert(Code:code parsed=guest_table)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DBCall.
destruct(returned_bind_state _ _ _ _ _ _ _ _ DBCall)
as(vs & body & db_ls & db_sh & ret & looked & final & Args & DbLook & DbRun & Tail & ->).
assert(DbP:has_word parsed(strlit "db")db)
by(unfold parsed,start,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Db).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbP,It in Args;injection Args as <-.
unfold lookup_code in DbLook;rewrite Code,reference_database_lookup in DbLook.
destruct(_ && _)%bool;[injection DbLook as <- <- <-|discriminate DbLook].
lazymatch type of DbRun with evaluate(_,?st)=_=>set(db_entry:=st) in * end.
destruct(witness_database_result_shape db_entry looked ret DbRun)as[Miss|(vp & vn & Hit)].
{ subst ret.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,?st)=_ =>
set(current:=st) in *;
assert(Guard:eval current g=Some(ValWord(n2w 1))) by
(unfold current;cbn[eval set_var set_locals locals witness_leaf_value];
rewrite FLOOKUP_UPDATE;reflexivity)
end.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Guard in Tail.
lazymatch type of Tail with context[evaluate(DecCall ?k ?sh ?f ?es ?body,?st)] =>
destruct(evaluate(DecCall k sh f es body,st))as[[out|]res]eqn:MissRun
end.
2:{ exfalso;eapply ends_path_sound;[|exact MissRun];reflexivity. }
injection Tail as CodeMiss Last;rewrite CodeMiss,Last in MissRun.
destruct(returned_bind_state _ _ _ _ _ _ _ _ MissRun)
as(As & f & Ls & Rt & n & a & b & _ & _ & _ & End & _).
destruct(return_four _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
subst ret.
apply return_path_split in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Missing)
as(As & f & Ls & Rt & n & a & b & _ & _ & _ & End & _).
destruct(return_four _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st) in * end.
destruct(return_four _ _ _ _ current _ _ Found)as(a & b & c & d & _ & B' & C' & _ & Val & _).
assert(R:FLOOKUP(locals current)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))
by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in B',C';rewrite R in B',C';injection B' as <-;injection C' as <-.
unfold resolved_reference in Val;injection Val as _ Pv Nv _;subst vp vn.
assert(Keep:framed s db_entry hp fp sp)by exact Post.
destruct(returned_witness_database_hit db_entry looked db key arr count lo hi ptr len
Code eq_refl eq_refl (Owned _ Keep) DbRun)as(_ & _ & _ & Span).
exact Span.
Qed.
End QbKn.

Module Qch6.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QaFw Qa91 QaSF QpF Qau QLF Qax Qae Qad QaN.

Open Scope N_scope.

Theorem rlp_frame_keeps_registered_database {F}(orig en:state 64 F)
(hp fp sp db arr:word 64)n lo hi:
heap_ptr_at orig hp ->w2n hp<=w2n heap_limit ->w2n arr+16*n<=w2n hp ->
owned_witness_database orig db arr n lo hi ->
QpF.framed orig en hp fp sp ->
owned_witness_database en db arr n lo hi.
Proof.
intros Hp Top Size Owner (_ & Order & Pointers & (Dom & Endian & Kept) & _).
destruct Order as(_ & Bound & Below & _).
assert(Floor:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact(proj1 Pointers)|lia]).
apply(owned_witness_database_keeps orig en db arr n lo hi hp Owner Hp Floor Dom Endian).
- intros a Above Low;apply Kept;lia.
- apply(descriptor_rows_stay orig en arr hp n lo hi Size
(proj2(owned_witness_database_lookup orig db arr n lo hi Owner))).
intros a Above BelowHp;apply Kept;lia.
Qed.
End Qch6.

Module QbOW.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa35 QaB0 QaWb QeR QbBG Qbhd Qqp QbKn Qch6 QaFw Qax Qae Qad QQ QN QT QU Qba Qa0 QZ Qcy QY Qci QbQ QaB Qgu Qac.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition slot_row_index:exp 64:=Panop Mul[loc "slot";Const(n2w 16)].
Local Definition slot_row_address:=Op Add[loc "arr";slot_row_index].
Local Definition slot_size_address:=Op Add[loc "arr";slot_row_index;Const(n2w 8)].
Local Definition resolve_slot_args:=[loc "db";panLang.Load One slot_row_address;
panLang.Load One slot_size_address].
Local Definition resolve_slot_call:=DecCall(strlit "r")(Comb[One;One;One;One])
(strlit "_resolve_step")resolve_slot_args resolve_tail.

Local Lemma resolution_arm_shape:resolve_arm=
Dec(strlit "arr")One(panLang.Load One(increment top_key(n2w 24)))resolve_slot_call.
Proof. reflexivity. Qed.

Local Lemma slot_rows_eval {F}(s:state 64 F) arr j:
has_word s(strlit "arr")arr ->has_word s(strlit "slot")(n2w j) ->
eval s slot_row_address=Some(ValWord(slice_address arr(n2w j))) /\
eval s slot_size_address=Some(ValWord(slice_address arr(n2w j)+n2w 8)%w).
Proof.
intros A J;unfold slot_row_address,slot_size_address,slot_row_index.
cbn [loc eval extra.OPT_MMAP];rewrite !A,!J;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w j*n2w 16)%w) /\
Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w j*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.

Theorem resolved_witness_slot_bounds {F}(s t:state 64 F)
(hp fp sp db originals record descriptors:word 64)n dcount j lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->w2n originals+16*n<=w2n hp ->
owned_witness_database s db originals n lo hi ->
record_descriptor_array s record descriptors dcount lo hi ->j<dcount ->
has_word s top_key record ->has_word s(strlit "slot")(n2w j) ->has_word s(strlit "db")db ->
evaluate(resolve_arm,s)=(None,t) ->
exists (en mid finish:state 64 F) value input size,
state_frame en=state_frame s /\has_word en(strlit "db")db /\
t=leave_local s (leave_local (set_var(strlit "arr")(ValWord descriptors)s)finish(strlit "r"))(strlit "arr") /\
lo<=w2n input /\w2n input+w2n size<=hi /\
has_word en(strlit "p")input /\has_word en(strlit "n")size /\
evaluate(function_body guestFn__resolve_step,en)=(Some(panSem.Return value),mid) /\
evaluate(resolve_tail,set_var(strlit "r")value
(set_locals(locals(set_var(strlit "arr")(ValWord descriptors)s))mid))=(None,finish) /\
(forall ptr len hash,value=resolved_reference ptr len hash ->lo<=w2n ptr /\w2n ptr+w2n len<=hi).
Proof.
intros M Arena Order Top OldSize Owner (Descriptor & Rows) Index TopLocal Slot Db Run.
rewrite resolution_arm_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Read & Body & ->).
destruct(scalar_load_word _ _ _ Read)as(a & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ _ TopLocal) Read)as Cell.
rewrite Descriptor in Cell;injection Cell as <-.
set(entry:=set_var(strlit "arr")(ValWord descriptors)s)in *.
change(evaluate(resolve_slot_call,entry)=(None,u))in Body.
destruct(normal_bind _ _ _ _ _ _ _ Body)
as(args & pc & ls & rt & value & mid & finish & Args & Look & Call & Tail & ->).
assert(DbE:has_word entry(strlit "db")db)by(apply bind_other;[discriminate|exact Db]).
assert(SlotE:has_word entry(strlit "slot")(n2w j))by(apply bind_other;[discriminate|exact Slot]).
destruct(slot_rows_eval entry descriptors j (bind_same _ _ _)SlotE)as(A & B).
cbn [resolve_slot_args extra.OPT_MMAP loc]in Args.
change(eval entry(loc "db"))with(FLOOKUP(locals entry)(strlit "db"))in Args.
rewrite DbE in Args;cbn [option.OPTION_BIND]in Args.
destruct(eval entry(panLang.Load One slot_row_address))as[x|]eqn:X in Args;[|discriminate Args].
destruct(eval entry(panLang.Load One slot_size_address))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(scalar_load_word _ _ _ X)as(input & ->).
destruct(scalar_load_word _ _ _ Y)as(size & ->).
injection Args as <-.
pose proof(read_cell_word _ _ _ _ A X)as PX.
pose proof(read_cell_word _ _ _ _ B Y)as PY.
destruct(Rows j Index)as(q & n0 & Old & Span).
destruct Old as(OldP & OldN).
change(memory s(slice_address descriptors(n2w j))=panSem.Word input)in PX.
change(memory s(slice_address descriptors(n2w j)+n2w 8)%w=panSem.Word size)in PY.
rewrite OldP in PX;injection PX as EqP;subst q.
rewrite OldN in PY;injection PY as EqN;subst n0.
assert(Fn:FLOOKUP guest_table(strlit "_resolve_step")=Some
([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code entry)with(code s)in Look.
rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;
[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st) in * end.
destruct Span as(L & _ & H).
exists callee,mid,finish,value,input,size.
do 3 (split;[reflexivity|]).
split;[exact L|split;[exact H|split;[reflexivity|split;[reflexivity|split;[exact Call|split;[exact Tail|]]]]]].
intros ptr len hash Eq;rewrite Eq in Call.
refine(returned_witness_reference_span callee mid hp fp sp db originals n lo hi input size ptr len hash
M Arena Order eq_refl eq_refl eq_refl L H _ Call).
intros en Framed.
apply(owned_witness_database_lookup en db originals n lo hi).
exact(rlp_frame_keeps_registered_database callee en hp fp sp db originals n lo hi
(proj1 Arena) Top OldSize Owner Framed).
Qed.
End QbOW.

Module QdaO.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qb8s QT Qci Qa78.

Open Scope N_scope.

Local Definition lookup_miss:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition lookup_pointer:=panLang.Load One(RField 1(Var Local(strlit "r"))):exp 64.
Local Definition lookup_length:exp 64:=panLang.Load One(Op Add[RField 1(Var Local(strlit "r"));Const(n2w 8)]).
Local Definition lookup_hit:exp 64:=panLang.RStruct[Const(n2w 1);lookup_pointer;lookup_length].

Theorem witness_database_word_result {F}(s t:state 64 F) out:
evaluate(function_body guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->
out=witness_leaf_value (n2w 0)(n2w 0)(n2w 0) \/
exists p n,out=witness_leaf_value (n2w 1)p n.
Proof.
intro Run.
destruct(reaches_lexical_return (function_body guestFn_nodedb_lookup)s t out eq_refl Run)
as(e & entry & In & _ & Return).
change(List.In e[lookup_miss;lookup_hit])in In.
destruct In as[<-|[<-|[]]].
- left;injection Return as <-;reflexivity.
- right;unfold lookup_hit in Return;cbn [eval extra.OPT_MMAP]in Return.
destruct(eval entry lookup_pointer)as[a|]eqn:A in Return;[|discriminate Return].
destruct(eval entry lookup_length)as[b|]eqn:B in Return;[|discriminate Return].
destruct(scalar_load_word _ _ _ A)as(p & ->).
destruct(scalar_load_word _ _ _ B)as(n & ->).
exists p,n;injection Return as <-;reflexivity.
Qed.
End QdaO.

Module QbOX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdaO Qnt Qawc Qa78 QaT Qat QT QN QU Qba Qa0 QZ Qcy QanD Q0X.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma loaded_row_result_words {F}(s t entry:state 64 F)answer:
evaluate(function_body guestFn_nodedb_lookup,s)=(Some(panSem.Return answer),t) ->
FLOOKUP(locals entry)(strlit "r")=Some answer ->
exists p n,eval entry(RField 1(loc "r"))=Some(ValWord p) /\
eval entry(RField 2(loc "r"))=Some(ValWord n).
Proof.
intros Run Binding.
destruct(witness_database_word_result s t answer Run)as[->|(p & n & ->)].
- exists(n2w 0),(n2w 0);cbn [eval loc];rewrite Binding;split;reflexivity.
- exists p,n;cbn [eval loc];rewrite Binding;split;reflexivity.
Qed.

Theorem resolved_reference_payload_words {F}(s t:state 64 F) input size (p n:panSem.v 64) hash:
code s=guest_table ->has_word s(strlit "p")input ->has_word s(strlit "n")size ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);p;n;ValWord hash])),t) ->
exists ptr len,p=ValWord ptr /\n=ValWord len.
Proof.
intros C P N Run.
unfold function_body in Run;cbn [guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & u & _ & Prefix & ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st) in * end.
destruct(after_caught_rlp _ _ _ _ start u _ C Prefix)
as(args & pc & ls & rt & item & z & _ & Look & Read & Rest).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st) in * end.
apply return_path_split in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(return_four _ _ _ _ parsed _ _ Inline)as(a & b & c & d & _ & B & L & _ & Val & _).
assert(Pt:has_word parsed(strlit "p")input)
by(unfold parsed,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:has_word parsed(strlit "n")size)
by(unfold parsed,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn [eval]in B,L;rewrite Pt in B;rewrite Nt in L;injection B as <-;injection L as <-.
injection Val as _ BP NL _;exists input,size;split;congruence. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(return_four _ _ _ _ _ _ _ Empty)as(a & b & c & d & [= <-] & _ & _ & _ & Value & _).
discriminate Value. }
assert(Code:code parsed=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DbCall.
destruct(returned_bind_state _ _ _ _ _ _ _ _ DbCall)
as(vs & body & db_ls & db_sh & answer & looked & final & _ & DbLook & DbRun & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "nodedb_lookup")=Some
([(strlit "db",One);(strlit "hash",One)],(function_body guestFn_nodedb_lookup,Comb[One;One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in DbLook;rewrite Code,Fn in DbLook.
destruct(_ && _)%bool in DbLook;[injection DbLook as <- <- <-|discriminate DbLook].
apply return_path_split in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Missing)
as(As & f & Ls & Rt & n0 & a & b & _ & _ & _ & End & _).
destruct(return_four _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _).
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st) in * end.
destruct(return_four _ _ _ _ current _ _ Found)as(a & b & c & d & _ & B & L & _ & Val & _).
assert(Binding:FLOOKUP(locals current)(strlit "r")=Some answer)
by(unfold current;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(loaded_row_result_words _ _ current answer DbRun Binding)as(ptr & len & R & W).
change(eval current(RField 1(loc "r"))=Some b)in B.
change(eval current(RField 2(loc "r"))=Some c)in L.
rewrite R in B;rewrite W in L;injection B as <-;injection L as <-.
injection Val as _ BP NL _;exists ptr,len;split;congruence.
Qed.
End QbOX.

Module Qbrp.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbOW QbOX QbKn QarZ QbiU Qawc QaB0 QaWb QaWq Qa35 QaFw Qa91 QaSF QeR QZv Q2V Qax Qae Qad QQ QaG QaFv Qs4 Qlo Qbff QN QT QU Qba Qa0 QZ Qcy QaB Qac QLF Qau QaNN Qawf QaM.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition witness_frame_item(frame:witness_frame):N:=
match frame with ExtensionFrame=>1|BranchFrame i=>i end.

Definition witness_next_payload {F}(s:state 64 F) lo hi live descends :=
if descends:bool then exists p n,has_word s(strlit "cur_p")p /\has_word s(strlit "cur_n")n /\
lo<=w2n p /\w2n p+w2n n<=hi
else exists child,has_word s(strlit "result")child /\live_child live child.

Theorem resolve_iteration_keeps_graph {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
witness_forest s hp lo hi kinds live ->
has_word s top_key top ->has_word s empty_mode(n2w 2) ->has_word s(strlit "db")db ->
has_word s(strlit "slot")(n2w(witness_frame_item frame)) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next ks more descends,w2n hp<=w2n next /\
arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key top /\has_word t empty_mode(n2w(resolve_mode descends)) /\
witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\
active_witness_records t next lo hi ks more top(frame::rest) /\
separated_record_arrays (memory t) top(frame::rest) ks more /\
owned_witness_database t db originals n lo hi /\
witness_forest t next lo hi ks more /\witness_next_payload t lo hi more descends /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\(forall n0,live n0 ->ks n0=kinds n0) /\
has_word t(strlit "db")db /\(forall v,has_word s go_key v ->has_word t go_key v).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(enter_resolution s Mode)in Run.
assert(HpRange:w2n hp<=w2n heap_limit)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array & prev & _ & Descriptor & _ & _ & _).
assert(Small:witness_frame_item frame<witness_record_rows frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_ & _ & _ & (Fits & _) & _);cbn;lia. }
destruct(resolved_witness_slot_bounds s t hp fp sp db originals top rec_array n
(witness_record_rows frame)(witness_frame_item frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee & mid & finish & value & input & size & Layout & DbC & Exit & InL & InH &
P & N & Call & Tail & Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in *.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in *.
assert(Code:code callee=guest_table)by exact(eq_trans(f_equal (@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal (@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal (@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal (@globals _ _)Layout).
assert(Ptrs:arena_pointers callee hp fp sp)by(unfold arena_pointers;rewrite G;exact Arena).
destruct(resolve_step_post callee mid hp fp sp value Map Ptrs Order Call)
as(next & Grow & NextOrder & Next & High & Choice).
assert(T:has_word enter top_key top)
by(unfold has_word,enter,before,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Above _];change(memory mid a=memory s a);rewrite <-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(resolve_tail_footprint enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_ & Low & End & _);apply frame_slot_offset;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_ & Low & _);destruct NextOrder as(_ & A & B & C & _);lia. }
destruct(resolve_step_heap callee mid hp fp sp value Map Ptrs Order Call)as(Old & _).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ _ Chain Ceiling Seat (or_intror(or_intror eq_refl)))].
destruct(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)
as(Above & _);rewrite <-Mem;apply High;exact Above. }
assert(Incoming:witness_forest callee hp lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct Incoming as(Blocks & Graph & Values).
assert(Outcome:exists ks more descends,witness_forest mid next lo hi ks more /\
(forall n0,live n0 ->more n0 /\ks n0=kinds n0) /\witness_nodes_added_above(w2n hp)live more /\
has_word finish top_key top /\has_word finish empty_mode(n2w(resolve_mode descends)) /\
witness_next_payload finish lo hi more descends /\
globals finish=globals mid /\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child & Result & ChildBound)|(p0 & n0 & hash & Result)].
- rewrite Result in Call,R.
destruct(resolved_child_has_witness_graph callee mid hp fp sp child lo hi kinds live
Map Ptrs Order Blocks Graph Values Call)
as(end_heap & ks & more & Ptr & _ & NewBlocks & NewGraph & NewValues & Live & Monotone & Growth).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as <-.
destruct(resolved_witness_state false enter finish top child (n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & Child & Global & Ch & _).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(resolved_reference_payload_words callee mid input size p0 n0 hash Code P N Call)
as(ptr & len & -> & ->).
destruct(Bounds ptr len hash Result)as(L & H).
rewrite Result in R.
destruct(resolved_witness_state true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & (CurP & CurN) & Global & Ch & _).
exists kinds,live,true;split.
+ split.
* destruct Blocks as(Fit & Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
* exact(conj(preserve_older_witness_graph _ _ hp _ _ Blocks Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Blocks Values Old)).
+ split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks & more & descends & (LayoutMid & GraphMid & ValuesMid) &
Extends & NewAbove & FinalTop & Md & Payload & Global & Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
has_word finish key w ->has_word t key w).
{ intros key w Diff Arr W;rewrite Exit;apply leave_word;[congruence|apply leave_word;[congruence|exact W]]. }
assert(NextT:arena_pointers t next fp sp).
{ rewrite Exit;change(arena_pointers finish next fp sp);unfold arena_pointers;rewrite Global;exact Next. }
assert(Owned:owned_witness_database t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
refine(owned_witness_database_keeps s t db originals n lo hi hp Db (proj1 Arena)
_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(descriptor_rows_stay s t originals hp n lo hi DbSize
(proj2(owned_witness_database_lookup s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more top(frame::rest)
Records Separated NewAbove (fun j J=>proj2(Extends j J)) KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(witness_forest finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(preserve_older_witness_graph _ _ next _ _ LayoutMid GraphMid KeepNew)
(preserve_older_witness_values _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold has_word;rewrite(QaM.framed_sound (strlit "db") resolve_arm eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ intros v V;unfold has_word;rewrite(QaM.framed_sound go_key resolve_arm eq_refl s t None Run Logic.I);exact V. }
destruct descends.
+ destruct Payload as(p & n0 & CurP & CurN & L & H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+ destruct Payload as(child & Returned & Live);exists child;split.
* apply Final;[discriminate|discriminate|exact Returned].
* exact Live.
Qed.
End Qbrp.

Module QbOY.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaFv QaG QeA Qs4 QZ QpJ.

Open Scope N_scope.

Local Lemma separated_witness_words limit kinds live (a b:word 64) i j:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live a ->live b ->i+8<=trie_block_bytes(kinds a) ->j+8<=trie_block_bytes(kinds b) ->
(a<>b \/i<>j) ->(a+n2w i)%w<>(b+n2w j)%w.
Proof.
intros (Fit & SeparatedRanges) Limit A B FitsA FitsB Different Eq.
apply(f_equal w2n)in Eq.
pose proof(Fit a A)as Ba;pose proof(Fit b B)as Bb.
rewrite !frame_slot_offset in Eq by lia.
destruct(decide(a=b))as[->|Ne];[destruct Different;[contradiction|lia]|].
destruct(SeparatedRanges a b A B Ne);lia.
Qed.

Local Lemma structural_observation_offset kinds live addr:
structural_cell kinds live addr ->
exists node off,live node /\addr=(node+n2w off)%w /\
off+8<=trie_block_bytes(kinds node) /\
(off=0 \/ (kinds node=extension_block /\off=48) \/
(kinds node=branch_block /\exists i,i<16 /\off=32+i*8)).
Proof.
intros(node & In & At);destruct At as[->|At].
- exists node,0;split;[exact In|split;[rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[destruct(kinds node);cbn [trie_block_bytes];lia|left;reflexivity].
- destruct(kinds node)eqn:Kind;try contradiction.
+ exists node,48;split;[exact In|split;[exact At|split;[rewrite Kind;cbn [trie_block_bytes];lia|]]].
right;left;split;[exact Kind|reflexivity].
+ destruct At as(i & Lt & ->).
exists node,(32+i*8);split;[exact In|split;[reflexivity|split;[rewrite Kind;cbn [trie_block_bytes];lia|]]].
right;right;split;[exact Kind|exists i;auto].
Qed.

Local Lemma value_observation_offset kinds live addr:
trie_value_cells kinds live addr ->
exists node off,live node /\addr=(node+n2w off)%w /\
off+8<=trie_block_bytes(kinds node) /\48<=off.
Proof.
intros(node & start & In & Point & Seat).
destruct(kinds node)eqn:Kind;cbn [trie_value_offset]in Point;try discriminate Point;
injection Point as <-;destruct Seat as[->| ->].
all:do 2 eexists;split;[exact In|split;[reflexivity|rewrite Kind;cbn [trie_block_bytes];lia]].
Qed.

Lemma structural_observation_avoids_metadata limit kinds live (node addr:word 64) off:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live node ->off+8<=trie_block_bytes(kinds node) ->
(off=8 \/off=16 \/off=24 \/off=160 \/off=168) ->
structural_cell kinds live addr ->addr<>(node+n2w off)%w.
Proof.
intros Layout Limit Live Offset Metadata Observe.
destruct(structural_observation_offset kinds live _ Observe)as(old & i & In & -> & Room & Role).
apply(separated_witness_words limit kinds live old node i off Layout Limit In Live Room Offset).
right;intros ->;destruct Role as[Zero|[(_ & Ext)|(K & j & J & Eq)]];
destruct Metadata as[->|[->|[->|[->| ->]]]];lia.
Qed.

Theorem witness_metadata_preserves_graph (before after:word_heap) limit kinds live
(node:word 64) off lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live node ->off+8<=trie_block_bytes(kinds node) ->(off=8 \/off=16 \/off=24) ->
holds(trie_graph_assertion kinds live)before ->holds(witness_value_slices lo hi kinds live)before ->
(forall a,a<>(node+n2w off)%w ->after a=before a) ->
holds(trie_graph_assertion kinds live)after /\holds(witness_value_slices lo hi kinds live)after.
Proof.
intros Layout Limit Live Offset Meta Graph Values Keep;split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
eapply structural_observation_avoids_metadata;[exact Layout|exact Limit|exact Live|exact Offset| |exact Read].
destruct Meta as[->|[->| ->]];auto 8.
- apply(holds_local _ before after);[|exact Values].
intros a Observe;apply Keep.
destruct(value_observation_offset _ _ _ Observe)as(old & i & In & -> & Room & Lower).
apply(separated_witness_words limit kinds live old node i off Layout Limit In Live Room Offset).
right;destruct Meta as[->|[->| ->]];lia.
Qed.

Theorem witness_branch_writes_value (before after:word_heap) limit kinds live
(branch:word 64) lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
live branch ->kinds branch=branch_block ->
holds(trie_graph_assertion kinds live)before ->holds(witness_value_slices lo hi kinds live)before ->
trie_witness_span lo hi 160
(theWord(after(branch+n2w 160)%w))(theWord(after(branch+n2w 168)%w)) ->
(forall a,w2n a+8<=limit ->a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->after a=before a) ->
holds(trie_graph_assertion kinds live)after /\holds(witness_value_slices lo hi kinds live)after.
Proof.
intros Layout Limit Live Kind Graph Values Span Keep.
assert(A:160+8<=trie_block_bytes(kinds branch))by(rewrite Kind;cbn [trie_block_bytes];lia).
assert(B:168+8<=trie_block_bytes(kinds branch))by(rewrite Kind;cbn [trie_block_bytes];lia).
assert(Below:forall node off,live node ->off+8<=trie_block_bytes(kinds node) ->
w2n(node+n2w off)%w+8<=limit).
{ intros node off In Room;pose proof(proj1 Layout node In)as Extent.
rewrite frame_slot_offset by lia;lia. }
split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
+ destruct(structural_observation_offset kinds live a Read)as(node & off & In & -> & Room & _).
exact(Below node off In Room).
+ exact(structural_observation_avoids_metadata limit kinds live branch a 160
Layout Limit Live A (or_intror(or_intror(or_intror(or_introl eq_refl))))Read).
+ exact(structural_observation_avoids_metadata limit kinds live branch a 168
Layout Limit Live B (or_intror(or_intror(or_intror(or_intror eq_refl))))Read).
- intros node off In Value;change(trie_witness_span lo hi off
(theWord(after(node+n2w off)%w))(theWord(after(node+n2w(off+8))%w))).
destruct(decide(node=branch))as[->|Ne].
+ rewrite Kind in Value;injection Value as <-.
exact Span.
+ assert(Fits:off+16<=trie_block_bytes(kinds node)).
{ destruct(kinds node)eqn:NodeKind;cbn [trie_value_offset]in Value;try discriminate Value;
injection Value as <-;cbn [trie_block_bytes];lia. }
assert(Old:forall i,i+8<=trie_block_bytes(kinds node) ->after(node+n2w i)%w=before(node+n2w i)%w).
{ intros i Room;apply Keep;[exact(Below node i In Room)| |].
- exact(separated_witness_words _ _ _ _ _ _ _ Layout Limit In Live Room A (or_introl Ne)).
- exact(separated_witness_words _ _ _ _ _ _ _ Layout Limit In Live Room B (or_introl Ne)). }
rewrite !Old by lia;exact(Values node off In Value).
Qed.
End QbOY.

Module Qb8u.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaCA Q2V QU QZ QaC QaI QT Qs4 Qlo QbOY QaFv QaG QarZ.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition nonzero_word(k:mlstring):exp 64:=
Cmp NotEqual(Const(n2w 0))(Cmp NotEqual(Var Local k)(Const(n2w 0))).

Local Lemma write_hash_shape:
write_hash=If(Op And[nonzero_word(strlit "hash");nonzero_word(strlit "result")])
(Store(increment (strlit "result")(n2w 24))(Var Local(strlit "hash"))) Skip.
Proof. reflexivity. Qed.

Theorem returning_witness_hash_footprint {F}(s t:state 64 F) result:
has_word s(strlit "result")result ->evaluate(write_hash,s)=(None,t) ->
globals t=globals s /\locals t=locals s /\
((result<>n2w 0 /\forall a,a<>(result+n2w 24)%w ->memory t a=memory s a) \/
memory t=memory s).
Proof.
intros R Run;rewrite write_hash_shape,evaluate_eqn in Run.
cbn [evaluate_body nonzero_word eval extra.OPT_MMAP]in Run;rewrite R in Run.
destruct(FLOOKUP(locals s)(strlit "hash"))as[[[hash]| | ]|]eqn:H;try discriminate Run.
cbn [ValWord option.OPTION_BIND word_cmp]in Run.
destruct(bool_decide(hash=n2w 0))eqn:HashZero;
destruct(bool_decide(result=n2w 0))eqn:ResultZero;cbn [negb]in Run.
all:assert(A:bool_decide((n2w 0:word 64)=n2w 0)=true)by reflexivity.
all:assert(B:bool_decide((n2w 0:word 64)=n2w 1)=false)by reflexivity.
all:rewrite ?A,?B in Run.
all:cbn [negb andb list.EVERY List.map option_map ValWord wordLang.word_op]in Run.
all:lazymatch type of Run with context[list.FOLDR word_and ?seed ?values] =>
let result := eval vm_compute in (w2n(list.FOLDR word_and seed values)) in
replace (list.FOLDR word_and seed values) with (n2w result:word 64) in Run
by(apply(proj1(w2n_11 _ _));vm_compute;reflexivity)
end.
all:cbn [andb ValWord]in Run.
all:assert(C:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
all:rewrite ?A,?C in Run;cbn [negb]in Run.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- assert(Ne:result<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(stored_word s t (increment(strlit "result")(n2w 24)) (Var Local(strlit "hash"))
_ hash (increment_eval s _ _ (n2w 24)R) H Run)
as(_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G).
exact(conj G(conj L(or_introl(conj Ne Other)))).
Qed.

Theorem witness_resume_hash_keeps_forest {F}(s t:state 64 F) (hp result:word 64) lo hi kinds live:
witness_forest s hp lo hi kinds live ->
live_child live result ->has_word s(strlit "result")result ->
evaluate(write_hash,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
globals t=globals s /\locals t=locals s /\
(forall a,memory t a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w).
Proof.
intros (Layout & Graph & Values) Child R Run.
destruct(returning_witness_hash_footprint s t result R Run)as(G & L & Writes).
destruct Writes as[(Nonzero & Keep)|Mem].
- assert(Live:live result)by(destruct Child as[Z|In];[contradiction|exact In]).
assert(Room:24+8<=trie_block_bytes(kinds result))by(destruct(kinds result);cbn[trie_block_bytes];lia).
split.
+ split;[exact Layout|].
exact(witness_metadata_preserves_graph (memory s)(memory t)(w2n hp)kinds live
result 24 lo hi Layout ltac:(pose proof(w2n_lt hp);lia) Live Room
(or_intror(or_intror eq_refl))Graph Values Keep).
+ split;[exact G|split;[exact L|]].
intros a Change;exists result;split;[exact Live|].
destruct(decide(a=(result+n2w 24)%w))as[Eq|Other];[exact Eq|].
exfalso;exact(Change(Keep a Other)).
- split;[unfold witness_forest;rewrite Mem;exact(conj Layout(conj Graph Values))|].
split;[exact G|split;[exact L|intros a Change;rewrite Mem in Change;contradiction]].
Qed.
End Qb8u.

Module Qa92.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qawf QaWq Qa35 Qqp QZ QZv Qs4 Qlo QaxL QaG.

Open Scope N_scope.

Definition witness_node_destination kinds live (addr:word 64):Prop:=
exists node off,live node /\off+8<=trie_block_bytes(kinds node) /\addr=(node+n2w off)%w.

Theorem descriptor_array_avoids_witness_writes {F}(s t:state 64 F) arr count (hp:word 64) lo hi kinds live:
bounded_descriptors s arr count lo hi ->
w2n arr+16*count<=w2n hp ->trie_blocks(w2n hp)live kinds ->
witness_range_separated(w2n arr)(w2n arr+16*count)kinds live ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a) ->
bounded_descriptors t arr count lo hi.
Proof.
intros Rows Extent Layout Disjoint Writes.
assert(Keep:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*count ->memory t a=memory s a).
{ intros a Low High;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Room & Eq).
exact(False_rect _(witness_node_word_avoids_range _ _ _ _ _ node a off Layout
ltac:(pose proof(w2n_lt hp);lia)In Room Disjoint Low High Eq)). }
intros i I;destruct(Rows i I)as(ptr & len & Data & Span);exists ptr,len;split;[|exact Span].
assert(Start:w2n(slice_address arr(n2w i))=w2n arr+16*i).
{ rewrite(proj1(descriptor_offset arr i 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Length:w2n(slice_address arr(n2w i)+n2w 8)%w=w2n arr+16*i+8).
{ rewrite(proj2(descriptor_offset arr i 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Data as(P & L);unfold descriptor;split.
- rewrite Keep;[exact P|rewrite Start;lia|rewrite Start;lia].
- rewrite Keep;[exact L|rewrite Length;lia|rewrite Length;lia].
Qed.

Theorem active_records_avoid_witness_writes {F}(s t:state 64 F) hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
trie_blocks(w2n hp)live kinds ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
active_witness_records t hp lo hi kinds live top frames /\
separated_record_arrays (memory t) top frames kinds live.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active SeparatedRanges Layout Writes Keep;
[exact(conj Logic.I Logic.I)|].
destruct Active as(arr & prev & Extent & (Pointer & Rows) & Branch & Link & Tail).
destruct SeparatedRanges as(other & earlier & Ptr & L & Range & Ranges).
rewrite Pointer in Ptr;injection Ptr as Eq;subst other.
rewrite Link in L;injection L as Eq;subst earlier.
destruct(IH prev Tail Ranges Layout Writes)as(Remaining & RemainingRanges).
{ intros a Cell;apply Keep;right;right;right;exists prev;exact(conj Link Cell). }
assert(Arr:memory t(top+n2w 24)%w=panSem.Word arr).
{ rewrite Keep;[exact Pointer|right;right;left;reflexivity]. }
assert(Older:memory t top=panSem.Word prev).
{ rewrite Keep;[exact Link|now left]. }
split.
- exists arr,prev;split;[exact Extent|split].
+ split;[exact Arr|].
exact(descriptor_array_avoids_witness_writes s t arr (witness_record_rows frame) hp lo hi
kinds live Rows Extent Layout Range Writes).
+ split;[|exact(conj Older Remaining)].
destruct frame;[exact Logic.I|].
destruct Branch as(node & In & Kind & Field).
exists node;split;[exact In|split;[exact Kind|]].
rewrite Keep;[exact Field|right;left;reflexivity].
- exists arr,prev;exact(conj Arr(conj Older(conj Range RemainingRanges))).
Qed.

Theorem active_records_have_branch_owners {F}(s:state 64 F) hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
trie_blocks(w2n hp)live kinds ->
branch_owners(memory s)top frames(w2n hp).
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Layout;[exact Logic.I|].
destruct Active as(arr & prev & _ & _ & Branch & Link & Tail).
split.
- destruct frame;[exact Logic.I|].
destruct Branch as(node & In & Kind & Field).
exists node;split;[exact Field|].
pose proof(proj1 Layout node In)as Bound;rewrite Kind in Bound;exact Bound.
- exists prev;exact(conj Link(IH prev Tail Layout)).
Qed.

Lemma live_child_header_bound kinds live (hp child:word 64):
32<=w2n hp ->trie_blocks(w2n hp)live kinds ->live_child live child ->
w2n child+32<=w2n hp.
Proof.
intros Min (Fit & _) [->|In];[exact Min|].
specialize(Fit child In);destruct(kinds child);cbn[trie_block_bytes]in Fit;lia.
Qed.
End Qa92.

Module Qa2W.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import QaFw QaSF Qa91 Qawf Qad QaN Qs4 Qlo Qb8t Qch5.

Open Scope N_scope.

Definition protected_witness_database {F}(s:state 64 F) tab arr n lo hi (end_db:word 64):Prop:=
exists keys nodes order cap,
database_index_owned s tab keys nodes order cap n (database_row_address arr n) /\
2*n<=cap /\w2n order+(cap+1)*8<=w2n end_db /\
w2n arr+16*n<=w2n end_db /\bounded_witness_rows s arr n lo hi.

Theorem protect_existing_witness_database {F}(s:state 64 F) tab arr n lo hi end_db:
owned_witness_database s tab arr n lo hi ->heap_ptr_at s end_db ->
w2n arr+16*n<=w2n end_db ->protected_witness_database s tab arr n lo hi end_db.
Proof.
intros(keys & nodes & order & cap & Index & Count & (hp & Ptr & Fit) & Rows) End Room.
unfold heap_ptr_at in End;rewrite End in Ptr;injection Ptr as Same;subst hp.
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj(proj1 Fit)(conj Room Rows)))).
Qed.

Theorem protected_witness_database_owned {F}(s:state 64 F) tab arr n lo hi end_db:
protected_witness_database s tab arr n lo hi end_db ->
allocated_through(w2n end_db)(globals s) ->owned_witness_database s tab arr n lo hi.
Proof.
intros(keys & nodes & order & cap & Index & Count & Fit & _ & Rows)(hp & Ptr & Span).
exists keys,nodes,order,cap;split;[exact Index|split;[exact Count|split;[|exact Rows]]].
exists hp;split;[exact Ptr|lia].
Qed.

Theorem protected_witness_database_keeps {F}(s t:state 64 F) tab arr n lo hi end_db:
protected_witness_database s tab arr n lo hi end_db ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n end_db ->memory t a=memory s a) ->
protected_witness_database t tab arr n lo hi end_db.
Proof.
intros(keys & nodes & order & cap & Index & Count & Extent & Size & Rows) Dom Endian Keep.
exists keys,nodes,order,cap;split.
- exact(database_owned_interval_frame s t tab keys nodes order cap n _ end_db
Index Extent Count Dom Endian (fun a _ Fit=>Keep a Fit)).
- split;[exact Count|split;[exact Extent|split;[exact Size|]]].
exact(descriptor_rows_stay s t arr end_db n lo hi Size Rows(fun a _ Fit=>Keep a Fit)).
Qed.

Theorem witness_database_survives_node_writes {F}(s t:state 64 F) tab arr n lo hi end_db
limit kinds live:
protected_witness_database s tab arr n lo hi end_db ->
trie_blocks limit live kinds ->limit<=dimword 64 ->
witness_range_separated 0 (w2n end_db) kinds live ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->
exists node off,live node /\off+8<=trie_block_bytes(kinds node) /\a=(node+n2w off)%w) ->
protected_witness_database t tab arr n lo hi end_db.
Proof.
intros Db Layout Limit Sep Dom Endian Writes.
apply(protected_witness_database_keeps s t tab arr n lo hi end_db Db Dom Endian).
intros a Fits;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a Changed)as(node & off & Live & Room & Eq).
exact(False_rect _(witness_node_word_avoids_range 0 (w2n end_db) limit kinds live
node a off Layout Limit Live Room Sep ltac:(lia) Fits Eq)).
Qed.
End Qa2W.

Module QbKo.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaCA QZk QhA Qb8u Qa92 Qa2W Qawf QaWq QZv Q2V QeR Qax Qae QarZ Qs4 Qlo QaB Qba Qa0 QU QQ.

Open Scope N_scope.
Local Opaque evaluate.

Definition selected_resume frame:prog 64:=
match frame with ExtensionFrame=>resume_extension|BranchFrame _=>resume_branch end.

Local Definition resume_dispatch:prog 64:=
match resume_nonempty with Dec _ _ _ (Seq _ p)=>p|_=>Skip end.

Local Lemma resume_dispatch_shape:
resume_dispatch=If (Cmp asm.Equal (panLang.Load One(increment top_key(n2w 8))) (Const(n2w 1)))
resume_extension resume_branch.
Proof. reflexivity. Qed.

Theorem witness_resume_hash_entry {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
evaluate(snd witness_loop,s)=(None,t) ->
exists entry last,
evaluate(selected_resume frame,entry)=(None,last) /\t=leave_local s last(strlit "hash") /\
mapped entry /\arena_pointers entry hp fp sp /\
witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\
witness_forest entry hp lo hi kinds live /\
active_witness_records entry hp lo hi kinds live top(frame::rest) /\
separated_record_arrays (memory entry) top(frame::rest) kinds live /\
protected_witness_database entry db arr n lo hi end_db /\
(forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(hash & last & _ & Body & ->).
set(start:=set_var (strlit "hash")hash s)in Body.
destruct(seq_done _ _ _ _ Body)as(entry & Store & Dispatch).
assert(S:forall key w,key<>strlit "hash" ->has_word s key w ->has_word start key w).
{ intros key w Ne W;unfold start;apply bind_other;[congruence|exact W]. }
destruct(witness_resume_hash_keeps_forest start entry hp child lo hi kinds live Forest Live
(S (strlit "result")child ltac:(discriminate)Child) Store)as(New & G & L & Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base & Heap & Fp & Sp & _).
change(2701131776<=w2n hp)in Base.
pose proof(live_child_header_bound kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(hash_store_effect start entry child sp
(S (strlit "result")child ltac:(discriminate)Child) HeadBound Store)
as(_ & _ & Above).
assert(Locs:forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w).
{ intros key w Ne W;unfold has_word;rewrite L;exact(S key w Ne W). }
assert(T:has_word entry top_key top)by exact(Locs top_key top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a (Low & _);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->witness_node_destination kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node & In & At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[trie_block_bytes];lia. }
destruct(active_records_avoid_witness_writes s entry hp lo hi kinds live top(frame::rest)
Records Separated (proj1 Forest)(fun a _=>NewWrites a))as(NewRecords & NewSeparated).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd
a Chain Limit A);lia. }
assert(FinalDb:protected_witness_database entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
exact(witness_database_survives_node_writes s entry db arr n lo hi end_db
(w2n hp)kinds live Db (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia) Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(selected_resume frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_ & _ & _ & Fields & _).
destruct frame;[eapply extension_kind_dispatch|eapply branch_kind_dispatch];
[exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(mapped_preserved _ _ _ _ Store M)|split;[unfold arena_pointers;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb Locs))))).
Qed.
End QbKo.

Module QbUJ.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import Qa5l QbOY QbeW Qaqs QeR QarZ QZ Qaj QbQ Qs4 Qlo QaFv QaG QU Qa0.

Open Scope N_scope.
Local Opaque evaluate.

Theorem finish_witness_fields_keep_forest {F}(s t:state 64 F) key (hp node top:word 64) lo hi kinds live:
has_word s key node ->has_word s top_key top ->live node ->
witness_forest s hp lo hi kinds live ->
evaluate(finish_node_fields key,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\globals t=globals s /\
(forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->memory t a=memory s a).
Proof.
intros Node Top Live (Layout & Graph & Values) Run.
unfold finish_node_fields in Run.
destruct(seq_done _ _ _ _ Run)as(u & PutPtr & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & PutLen & Tail).
destruct(copy_frame_field_effect key 8 48 s u node top Node Top PutPtr)
as(Lu & Gu & _ & KeepU).
assert(Nu:has_word u key node)by(unfold has_word;rewrite Lu;exact Node).
assert(Tu:has_word u top_key top)by(unfold has_word;rewrite Lu;exact Top).
destruct(copy_frame_field_effect key 16 56 u v node top Nu Tu PutLen)
as(_ & Gv & _ & KeepV).
assert(Fit:forall off,off<=24 ->off+8<=trie_block_bytes(kinds node)).
{ intros off H;destruct(kinds node);cbn[trie_block_bytes];lia. }
destruct(witness_metadata_preserves_graph (memory s)(memory u)(w2n hp)kinds live
node 8 lo hi Layout ltac:(pose proof(w2n_lt hp);lia) Live (Fit 8 ltac:(lia))
(or_introl eq_refl)Graph Values KeepU)as(GraphU & ValuesU).
destruct(witness_metadata_preserves_graph (memory u)(memory v)(w2n hp)kinds live
node 16 lo hi Layout ltac:(pose proof(w2n_lt hp);lia) Live (Fit 16 ltac:(lia))
(or_intror(or_introl eq_refl))GraphU ValuesU KeepV)as(GraphV & ValuesV).
unfold finish_witness_node,restore_slot in Tail.
destruct(seq_done _ _ _ _ Tail)as(last & SetTop & SetResult).
destruct(assignment_state _ _ _ _ SetTop)as(next & _ & ->).
destruct(assignment_state _ _ _ _ SetResult)as(result & _ & ->).
split;[exact(conj Layout(conj GraphV ValuesV))|].
split;[change(globals v=globals s);congruence|].
intros a Ptr Len;change(memory v a=memory s a).
rewrite KeepV,KeepU;[reflexivity|exact Ptr|exact Len].
Qed.
End QbUJ.

Module Qch7.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZk QZv QeR Qax Qae QarZ QbUJ Qa5l QUk Qat QZ QO9 QT QU QQ Qs4 Qlo Q2X QaFv QaG QpJ Qa0 QaB Qba QY Qad QaNN QN Qci.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem fresh_extension_witness_forest {F}(s t:state 64 F) hp fp sp nib len child ret lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->
has_word s(strlit "child")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
let ks:=extended_kind kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
fresh_node s t hp 56 ret /\witness_forest t (heap_next hp(n2w 56)) lo hi ks more.
Proof.
intros M Arena Order Nib Len Child Valid (Blocks & Graph & Values) Run ks more.
assert(Args:scalar_bindings(List.map strlit["nib";"nlen";"child"])s)
by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret (proj1 M)(proj1 Arena)(proj1(proj2 Order))Args Run)as Fresh.
destruct(extension_publishes_child s t hp nib len child ret (proj1 M)(proj1 Arena)Nib Len Child Run)
as(Tag & Link).
split;[exact Fresh|].
destruct Fresh as(_ & Extent & _ & _ & Outside).
assert(Edge:stored_edges more extension_block(memory t)hp).
{ cbn [stored_edges];rewrite Link;destruct Valid as[->|In];[left;reflexivity|right;left;exact In]. }
assert(Old:old_heap_words s t hp).
{ intros a Fit;apply Outside;left;lia. }
exact(publish_witness_graph_node (memory s)(memory t)hp(w2n(heap_next hp(n2w 56)))lo hi
kinds live extension_block Blocks Extent Graph Values
Old Tag Edge
(fun off H=>False_rect _ ltac:(discriminate H))).
Qed.

Theorem witness_extension_resume_keeps_forest {F}(s t:state 64 F) hp fp sp top child lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_extension,s)=(None,t) ->
let ks:=extended_kind kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
witness_forest t (heap_next hp(n2w 56)) lo hi ks more /\
old_heap_words s t hp.
Proof.
intros M Arena Order Top Child Live Forest Run ks more.
destruct(seq_done _ _ _ _ Run)as(u & Guard & Rest).
pose proof(mpt_fail_guard _ _ s u (proj1 M)Guard)as ->.
destruct(normal_decl _ _ _ _ _ _ Rest)as(ck & z & _ & Tail & ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(seq_done _ _ _ _ Tail)as(v & Check & Build).
pose proof(mpt_fail_guard _ _ start v (proj1 M)Check)as ->.
destruct(normal_bind _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Call & Finish & ->).
assert(R:has_word start(strlit "result")child).
{ unfold start;exact(bind_other s (strlit "ck") ck (strlit "result") child ltac:(discriminate) Child). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment top_key(n2w 64));panLang.Load One(increment top_key(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment top_key(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment top_key(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(scalar_load_word _ _ _ P)as(nib & ->).
destruct(scalar_load_word _ _ _ Q)as(len & ->).
cbn [eval option.OPTION_BIND]in A;rewrite R in A;injection A as <-.
change(lookup_code (code s) (strlit "node_new_ext")[ValWord nib;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite (proj1 M),ext_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock start))in Call.
assert(Nib:has_word callee(strlit "nib")nib).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord nib)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:has_word callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:has_word callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(fresh_extension_witness_forest callee alloc hp fp sp nib len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> & Room & _ & _ & Keep) & Allocated).
set(entry:=set_var (strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:has_word entry(strlit "ex")hp)by apply bind_same.
assert(T:has_word entry top_key top).
{ unfold entry,start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(finish_witness_fields_keep_forest entry y (strlit "ex") (heap_next hp(n2w 56)) hp
top lo hi ks more Ex T (or_intror eq_refl) Allocated Finish)as(End & _ & Bound).
split;[exact End|].
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite frame_slot_offset in Older by(pose proof(w2n_lt(heap_next hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a (or_introl OldAddr)).
Qed.
End Qch7.

Module Qbx5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qch7 QZk QaNK Qa92 Qawf Qa2W QaWq Qa35 QZv QeR Qax Qae QarZ Qs4 Qlo QZ QQ QpJ QU Qat QaT.

Open Scope N_scope.

Theorem returning_witness_extension_state {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->
separated_record_arrays (memory s) top(ExtensionFrame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
w2n end_db<=w2n hp ->
evaluate(resume_extension,s)=(None,t) ->
let next:=heap_next hp(n2w 56) in
let ks:=extended_kind kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
exists parent,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w 0) /\
has_word t(strlit "result")hp /\
witness_chain(memory t)(w2n sp)scratchEnd parent rest /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent rest /\
separated_record_arrays(memory t)parent rest ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Run next ks more.
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(witness_extension_resume_keeps_forest s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New & Kept).
destruct(extension_resume_pops s t hp fp sp top scratchEnd rest 0 M Arena Order Top Mode
Ceiling Chain Run)as(parent & P & Result & Md & Ptr & Ord & Grow & Ch & _).
destruct Chain as(_ & Low & High & _ & saved & Link & Tail).
destruct(extension_resume_footprint s t hp fp sp top saved M Arena Order Top Link Low Run)as(Saved & Above).
assert(Same:parent=saved).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
subst saved.
destruct Record as(d & prev & _ & _ & _ & Link' & Older).
rewrite Link in Link';injection Link' as Eq;subst prev.
destruct Sep as(_ & prev & _ & Link' & _ & Ranges).
rewrite Link in Link';injection Link' as Eq;subst prev.
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,extended_kind;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia. }
assert(NewNodes:witness_nodes_added_above(w2n hp)live more).
{ intros node [In| ->];[now left|right;lia]. }
assert(Scratch:forall a,active_witness_record_cell(memory s)parent rest a ->memory t a=memory s a).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch parent rest (memory s)(w2n top+88)scratchEnd a
Tail Ceiling A);lia. }
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;apply Kept;lia. }
assert(Rise:w2n hp<=w2n next)by(unfold next;lia).
exists parent;split;[exact Rise|split;[exact Ptr|split;[exact Ord|]]].
split;[exact P|split;[exact Md|split;[exact Result|split;[exact Ch|split;[exact New|]]]]].
split.
- apply(preserve_active_witness_records s t hp next lo hi kinds live ks more parent rest Older);
[exact Rise|intros node In;exact(conj(or_introl In)(OldKinds node In))|exact Kept|exact Scratch].
- split.
+ exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more parent rest Older Ranges
NewNodes OldKinds Scratch).
+ split;[exact Database|].
exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more
Prefix DbEnd NewNodes OldKinds).
Qed.
End Qbx5.

Module Qch8.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QUk QaFv Qaj QaC QaI QU Qag QT QN Qa0.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition branch_payload_store off field:prog 64:=
Store(increment branch_node_key(n2w off))(RField field(Var Local branch_value_key)).
Definition branch_payload_occupancy:prog 64:=
match last_value_updates with If _ (Seq _ (Seq _ p)) _=>p|_=>Skip end.
Local Example branch_payload_program:
last_value_updates=If(Cmp Equal(RField 0(Var Local branch_value_key))(Const(n2w 0)))
(Seq(branch_payload_store 160 1)(Seq(branch_payload_store 168 2)branch_payload_occupancy))
Skip.
Proof. reflexivity. Qed.
Local Example branch_occupancy_read_only:read_only(fun _=>false)branch_payload_occupancy=true.
Proof. reflexivity. Qed.

Theorem last_branch_value_cells {F}(s t:state 64 F) br tag ptr len total:
code s=guest_table ->
bv_bindings s br ptr len (ValWord tag)(ValWord total) ->
evaluate(last_value_updates,s)=(None,t) ->
(forall a,a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory t a=memory s a) /\
((tag=n2w 0 /\memory t(br+n2w 160)%w=panSem.Word ptr /\
memory t(br+n2w 168)%w=panSem.Word len) \/
(tag<>n2w 0 /\memory t=memory s)).
Proof.
intros C (Node & Fields) Run.
assert(G:eval s(Cmp Equal(RField 0(Var Local branch_value_key))(Const(n2w 0)))=
Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Fields;reflexivity. }
rewrite branch_payload_program,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(bool_decide(tag=n2w 0))eqn:Kind;cbn[ValWord]in Run.
- apply bool_decide_spec in Kind.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
destruct(seq_done _ _ _ _ Run)as(u & WritePtr & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & WriteLen & Finish).
assert(Ptr:eval s(RField 1(Var Local branch_value_key))=Some(ValWord ptr))by(cbn[eval];now rewrite Fields).
destruct(stored_word s u _ _ _ _ (increment_eval s _ _ (n2w 160)Node) Ptr WritePtr)as(_ & Cell & KeepPtr).
destruct(store_keeps_bindings _ _ _ _ WritePtr)as(L & _).
assert(N:has_word u branch_node_key br)by(unfold has_word;now rewrite L).
assert(Sz:eval u(RField 2(Var Local branch_value_key))=Some(ValWord len))by(cbn[eval];now rewrite L,Fields).
destruct(stored_word u v _ _ _ _ (increment_eval u _ _ (n2w 168)N) Sz WriteLen)as(_ & Size & Other).
assert(Cv:code v=guest_table).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ WriteLen)
(eq_trans(evaluate_code_invariant _ _ _ _ WritePtr)C)). }
pose proof(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad)
branch_payload_occupancy branch_occupancy_read_only v t None Cv Finish)as Frame.
pose proof(f_equal fst Frame:memory t=memory v)as Mem.
split.
+ intros a P L';rewrite Mem,Other,KeepPtr;assumption || reflexivity.
+ left;split;[exact Kind|split;[rewrite Mem,Other;[exact Cell|]|now rewrite Mem]].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- rewrite(proj2(bool_decide_spec _)eq_refl)in Run;cbn[negb]in Run.
rewrite evaluate_eqn in Run;injection Run as <-.
split;[intros;reflexivity|].
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|reflexivity].
Qed.

Import extra.
Import Qaof QbBG Qqp QpF Qax QLF QaB QQ QZ.

Definition branch_value_scope:prog 64:=
match advance_branch with Seq _ (If _ _ (Dec _ _ _ p))=>p|_=>Skip end.
Definition branch_payload_finish:prog 64:=
match last_branch_tail with Dec _ _ _ (Seq _ p)=>p|_=>Skip end.
Local Example branch_value_scope_shape:
branch_value_scope=DecCall branch_value_key(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr2")16)last_branch_tail.
Proof. reflexivity. Qed.
Local Example branch_value_tail_shape:
last_branch_tail=Dec occupancy_key One
(panLang.Load One(increment (strlit "top")(n2w 40)))
(Seq last_value_updates branch_payload_finish).
Proof. reflexivity. Qed.

Theorem decoded_witness_branch_value {F}(s t:state 64 F) hp fp sp arr br lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr2")arr ->bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
has_word s branch_node_key br ->w2n br+176<=w2n fp ->
trie_witness_span lo hi 160
(theWord(memory s(br+n2w 160)%w))(theWord(memory s(br+n2w 168)%w)) ->
evaluate(branch_value_scope,s)=(None,t) ->
exists (written last:state 64 F),
trie_witness_span lo hi 160
(theWord(memory written(br+n2w 160)%w))(theWord(memory written(br+n2w 168)%w)) /\
has_word written branch_node_key br /\code written=guest_table /\
evaluate(branch_payload_finish,written)=(None,last) /\memory t=memory last /\
(forall key word,key<>branch_value_key ->key<>occupancy_key ->
has_word last key word ->has_word t key word) /\
(forall key word,key<>branch_value_key ->key<>occupancy_key ->
has_word s key word ->has_word written key word) /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->
a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory written a=memory s a).
Proof.
intros Map Arena Ord Arr Rows Limit Node Before InitialSpan Run.
rewrite branch_value_scope_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & end_ & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr2") arr 16 17 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QpF.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & _ & _ & (_ & _ & Keep) & KeptAbove).
rewrite branch_value_tail_shape in Tail.
destruct(normal_decl _ _ _ _ _ _ Tail)as(occ & last & _ & R & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(to_write:=st)in * end.
destruct(seq_done _ _ _ _ R)as(written & Write & Finish).
assert(B:has_word to_write branch_node_key br)
by(unfold to_write,has_word,branch_node_key,branch_value_key,occupancy_key;
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Fields:bv_bindings to_write br ptr len (ValWord tag)(ValWord total)).
{ split;[exact B|unfold to_write,branch_value_key,occupancy_key;cbn[set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity]. }
assert(C:code to_write=guest_table)by exact(proj1 Mapped).
pose proof(value_prefix_sound _ guest_last_value_updates to_write written br ptr len
(ValWord tag)(ValWord total) ltac:(pose proof(w2n_lt fp);lia) Fields Write)as Preserved.
pose proof(proj1(value_bindings_preserved _ _ _ _ _ _ _ Preserved Fields))as Ws.
assert(Cw:code written=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Write)C).
destruct(last_branch_value_cells to_write written br tag ptr len total C Fields Write)
as(Frame & Choice).
exists written,last;split.
- destruct Choice as[(_ & P & N)|(_ & Mem)];[rewrite P,N;right;exact(conj Lo Hi)|].
rewrite Mem;change(trie_witness_span lo hi 160
(theWord(memory parsed(br+n2w 160)%w))(theWord(memory parsed(br+n2w 168)%w))).
rewrite !Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt fp);lia);lia).
exact InitialSpan.
- split;[exact Ws|split;[exact Cw|split;[exact Finish|split;[reflexivity|]]]].
split.
+ intros key w NotValue NotOcc W.
apply leave_word;[congruence|apply leave_word;[congruence|exact W]].
+ split.
* intros key w NotValue NotOcc W;unfold has_word.
destruct Preserved as[L _ _];rewrite L by exact NotOcc.
unfold to_write;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[congruence|].
destruct(decide _)as[E|_];[congruence|exact W].
* intros a [Below|Above] P' N';rewrite Frame by assumption;
[exact(Keep a Below)|exact(KeptAbove a Above)].
Qed.

Import Ast.
Import QAh Qay Qbo QbH QJ Qaf Qci.
End Qch8.

Module Qcuz.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qch8 QUk QbUJ Qa5l QbOY QarZ QZ QT QaNK QU Qa0 QeR Qax Qae QQ Qqp Qs4 Qlo QaFv QaG.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma branch_fields_suffix:
exists guard,branch_payload_finish=
Seq(If guard (Call (Some(None,None))(strlit "mpt_fail")[Const(n2w 9)]) Skip)
(finish_node_fields branch_node_key).
Proof. eexists;reflexivity. Qed.

Theorem last_witness_branch_keeps_forest {F}(s t:state 64 F) hp fp sp arr branch top lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr2")arr ->bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
has_word s branch_node_key branch ->has_word s top_key top ->
live branch ->kinds branch=branch_block ->
witness_forest s hp lo hi kinds live ->
evaluate(branch_value_scope,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->has_word t top_key prev) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->
a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Arr Rows Hi Br Top Live Kind (Layout & Graph & Values) Run.
assert(Room:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Size;rewrite Kind in Size;exact Size. }
assert(Floor:w2n hp<=w2n fp).
{ destruct Order as(_ & Low & High & _);change(w2n heap_limit)with scratchStart in Low;lia. }
assert(Span:trie_witness_span lo hi 160
(theWord(memory s(branch+n2w 160)%w))(theWord(memory s(branch+n2w 168)%w))).
{ exact(Values branch 160 Live ltac:(rewrite Kind;reflexivity)). }
destruct(decoded_witness_branch_value s t hp fp sp arr branch lo hi M Arena Order
Arr Rows Hi Br ltac:(lia) Span Run)
as(written & last & Value & Node & Code & Finish & Mem & Leave & Locals & Keep).
assert(New:witness_forest written hp lo hi kinds live).
{ split;[exact Layout|].
refine(witness_branch_writes_value(memory s)(memory written)(w2n hp)kinds live
branch lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Kind Graph Values Value _).
intros a Fit P L;apply Keep;[left;lia|exact P|exact L]. }
destruct branch_fields_suffix as(guard & Suffix);rewrite Suffix in Finish.
destruct(seq_done _ _ _ _ Finish)as(u & Valid & End).
pose proof(mpt_fail_guard _ _ written u Code Valid)as ->.
assert(T:has_word written top_key top)by exact(Locals top_key top ltac:(discriminate) ltac:(discriminate) Top).
destruct(finish_witness_fields_keep_forest written last branch_node_key hp branch top lo hi
kinds live Node T Live New End)as(Forest & _ & Fields).
split;[unfold witness_forest;rewrite Mem;exact Forest|].
split.
- intros prev Low Link.
assert(Space:w2n branch+176<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
assert(LinkW:memory written top=panSem.Word prev).
{ rewrite Keep;[exact Link|now right| |].
all:intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt sp);lia);lia. }
apply Leave;[discriminate|discriminate|].
exact(proj1(finished_frame_footprint branch_node_key written last top branch prev (w2n sp)
Node T LinkW ltac:(lia) Low End)).
- intros a Position P L V N;rewrite Mem,Fields by assumption.
apply Keep;[destruct Position;[left;lia|now right]|exact V|exact N].
Qed.
End Qcuz.

Module QcLL.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaFv QaG QeA Qs4 QZ QpJ QkM QO2 QhA Qcy Qba QaC Qa0 Qlo QU.

Open Scope N_scope.

Local Lemma node_word_address (n:word 64) off kind limit:
w2n n+trie_block_bytes kind<=limit ->limit<=dimword 64 ->
off+8<=trie_block_bytes kind ->
w2n(n+n2w off)%w=w2n n+off.
Proof. intros;apply frame_slot_offset;lia. Qed.

Theorem write_witness_branch_child (before after:word_heap) limit kinds live
(branch child:word 64) index lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
holds(trie_graph_assertion kinds live)before ->
holds(witness_value_slices lo hi kinds live)before ->
live branch ->kinds branch=branch_block ->index<16 ->live_child live child ->
after(QpJ.slot_address branch index)=panSem.Word child ->
(forall a,a<>QpJ.slot_address branch index ->after a=before a) ->
holds(trie_graph_assertion kinds live)after /\holds(witness_value_slices lo hi kinds live)after.
Proof.
intros (Fit & SeparatedRanges) Limit Graph Values Live Kind Index Child Put Keep.
assert(Width:forall n,live n ->forall off,off+8<=trie_block_bytes(kinds n) ->
w2n(n+n2w off)%w=w2n n+off).
{ intros n In off H;exact(node_word_address n off (kinds n)limit(Fit n In)Limit H). }
assert(At:w2n(QpJ.slot_address branch index)=w2n branch+32+index*8).
{ unfold QpJ.slot_address;rewrite Width;[lia|exact Live|rewrite Kind;cbn [trie_block_bytes];lia]. }
assert(Different:forall n,live n ->n<>branch ->forall off,off+8<=trie_block_bytes(kinds n) ->
(n+n2w off)%w<>QpJ.slot_address branch index).
{ intros n In Ne off H Eq;apply(f_equal w2n)in Eq;rewrite(Width n In off H),At in Eq.
destruct(SeparatedRanges n branch In Live Ne)as[Earlier|Later];[lia|rewrite Kind in Later;cbn [trie_block_bytes]in Later;lia]. }
split.
- intros n In;destruct(Graph n In)as(Tag & Edges);split.
+ rewrite Keep;[exact Tag|intro Eq;apply(f_equal w2n)in Eq;rewrite At in Eq].
destruct(decide(n=branch))as[->|Ne];[lia|].
destruct(SeparatedRanges n branch In Live Ne)as[E|E];[destruct(kinds n);cbn [trie_block_bytes]in E;lia|].
rewrite Kind in E;cbn [trie_block_bytes]in E;lia.
+ destruct(kinds n)eqn:K;cbn [stored_edges]in *;try exact I.
* rewrite Keep;[exact Edges|].
apply Different;[exact In|congruence|rewrite K;reflexivity].
* intros j J;unfold slot_at.
destruct(decide(QpJ.slot_address n j=QpJ.slot_address branch index))as[->|Ne].
-- rewrite Put;exact Child.
-- rewrite Keep;[exact(Edges j J)|exact Ne].
- apply(holds_local _ before after);[|exact Values].
intros a (n & off & In & Offset & Seat).
destruct(kinds n)eqn:K;cbn [trie_value_offset]in Offset;try discriminate Offset;
injection Offset as <-.
all:destruct Seat as[->| ->];apply Keep.
all:try solve[apply Different;[exact In|congruence|rewrite K;cbn [trie_block_bytes];lia]].
all:destruct(decide(n=branch))as[->|Ne].
all:try solve[apply Different;[exact In|exact Ne|rewrite K;cbn [trie_block_bytes];lia]].
all:try solve[congruence].
all:intro Eq;apply(f_equal w2n)in Eq;rewrite Width,At in Eq;
[lia|exact Live|rewrite Kind;cbn [trie_block_bytes];lia].
Qed.

Definition witness_branch_child_store:prog 64:=Store child_address(loc "result").

Theorem evaluated_witness_branch_child {F}(s t:state 64 F) limit kinds live branch child index lo hi:
trie_blocks limit live kinds ->limit<=dimword 64 ->
holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->
live branch ->kinds branch=branch_block ->index<16 ->live_child live child ->
has_word s(strlit "br")branch ->has_word s(strlit "i")(n2w index) ->
has_word s(strlit "result")child ->
evaluate(witness_branch_child_store,s)=(None,t) ->
holds(trie_graph_assertion kinds live)(memory t) /\
holds(witness_value_slices lo hi kinds live)(memory t).
Proof.
intros Layout Limit Graph Values Live Kind Index Child Br I R Put.
destruct(stored_word s t child_address (loc "result") _ child
(child_address_eval s branch index Br I) R Put)as(_ & Cell & Frame).
exact(write_witness_branch_child (memory s)(memory t)limit kinds live branch child index lo hi
Layout Limit Graph Values Live Kind Index Child Cell Frame).
Qed.
End QcLL.

Module Qb0T.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qcuz Qaof QhA Qagz QUk QeR Qax Qae QZv Qch8 QcLL QarZ Qbff QaG Qs4 Qlo QaFv QQ Qqp QaI QaC QZ Qaj QY QbQ Qa0 QU Qba QaB QpJ Qfn Qawf Qa35.

Open Scope N_scope.
Local Opaque evaluate.

Local Lemma advancing_branch_occupancy {F}(s t:state 64 F) top guard:
has_word s top_key top ->
evaluate(If guard (Store(increment top_key(n2w 40))
(Op Add[panLang.Load One(increment top_key(n2w 40));Const(n2w 1)])) Skip,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\
(forall a,a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros Top Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(eval s guard)as[[[test]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(stored_value _ _ _ _ Run)as(value & Value).
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 40)Top) Value Run)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G);exact(conj L(conj G Keep)).
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
Qed.

Definition witness_branch_value_offset off:Prop:=
off=8 \/off=16 \/off=160 \/off=168.

Theorem witness_advance_branch_keeps_forest {F}(s t:state 64 F)
(hp fp sp branch top arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s branch_node_key branch ->
has_word s(strlit "i")(n2w slot) ->slot<16 ->
memory s(top+n2w 24)%w=panSem.Word arr ->
bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
live branch ->kinds branch=branch_block ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(advance_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>(top+n2w 32)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Br Idx Index Arr Rows Hi Live Kind Above Room Forest Run.
destruct(seq_done _ _ _ _ Run)as(u & Inc & Test).
destruct(assignment_state _ _ _ _ Inc)as(index & Step & ->).
pose proof(increment_eval s _ _ (n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in Step;injection Step as <-.
set(start:=set_var (strlit "i")(ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test.
assert(I:has_word start(strlit "i")(n2w(slot+1)))by apply bind_same.
assert(T:has_word start top_key top)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))top_key top ltac:(discriminate) Top)).
assert(B:has_word start branch_node_key branch)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))branch_node_key branch ltac:(discriminate)Br)).
rewrite I in Test;cbn [ValWord word_cmp]in Test.
destruct(N.lt_ge_cases slot 15)as[Small|Last].
- assert(Comparison:word_lt(n2w(slot+1):word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Comparison in Test.
destruct(seq_done _ _ _ _ Test)as(v & PutSlot & Finish).
pose proof(increment_eval start _ _ (n2w 32)T)as Addr;unfold increment,top_key in Addr.
destruct(stored_word start v _ (Var Local(strlit "i")) _ _ Addr I PutSlot)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ PutSlot)as(L & _).
destruct(seq_done _ _ _ _ Finish)as(z & StepSlot & StepMode).
destruct(assignment_state _ _ _ _ StepSlot)as(new_slot & _ & ->).
destruct(assignment_state _ _ _ _ StepMode)as(new_mode & _ & ->).
assert(Old:forall a,w2n a+8<=w2n hp ->memory v a=memory s a).
{ intros a Fit;apply Keep;intros ->;rewrite frame_slot_offset in Fit by lia.
destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct Forest as(Layout & Graph & Values).
split.
+ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Old)).
+ split.
* intros prev _;rewrite(proj2(N.ltb_lt _ _)Small).
unfold has_word,top_key in *;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,L;exact T.
* intros a _ _ D;exact(Keep a D).
- assert(slot=15)by lia;subst slot.
change(15+1)with 16 in Test.
change(evaluate(last_slot,start)=(None,t))in Test.
destruct(normal_decl _ _ _ _ _ _ Test)as(src & v & Read & Rest & ->).
rewrite(frame_load_value start top 24 arr src T Arr Read)in Rest.
set(entry:=set_var (strlit "arr2")(ValWord arr)start)in Rest.
assert(A:has_word entry(strlit "arr2")arr)by apply bind_same.
assert(T':has_word entry top_key top)
by(exact(bind_other start (strlit "arr2")(ValWord arr)top_key top ltac:(discriminate)T)).
assert(B':has_word entry branch_node_key branch)
by(exact(bind_other start (strlit "arr2")(ValWord arr)branch_node_key branch ltac:(discriminate)B)).
destruct(last_witness_branch_keeps_forest entry v hp fp sp arr branch top lo hi kinds live
M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End & Parent & Keep).
split;[exact End|].
split.
+ intros prev Link;change(has_word (leave_local start v(strlit "arr2"))top_key prev).
apply leave_word;[discriminate|exact(Parent prev Above Link)].
+ intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|
apply Off;now right;right;left|apply Off;now right;right;right].
Qed.

Theorem witness_branch_resume_keeps_forest {F}(s t:state 64 F)
(hp fp sp branch top child arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->
memory s(top+n2w 16)%w=panSem.Word branch ->
frame_fields(memory s)top(BranchFrame slot) ->
record_descriptor_array s top arr 17 lo hi ->
w2n arr+272<=w2n hp ->
witness_range_separated(w2n arr)(w2n arr+272)kinds live ->
hi<dimword 64 ->live branch ->kinds branch=branch_block ->live_child live child ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->
a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->
memory t a=memory s a).
Proof.
intros M Arena Order Top Child Br (Index & Tag & Cursor) (Arr & Rows)
Extent SeparatedRanges Hi Live Kind Valid Low Upper (Layout & Graph & Values) Run.
assert(Floor:w2n hp<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct(normal_decl _ _ _ _ _ _ Run)as(b & u & BRead & Body & ->).
rewrite(frame_load_value s top 16 branch b Top Br BRead)in Body.
set(outer:=set_var (strlit "br")(ValWord branch)s)in Body.
assert(T:has_word outer top_key top)
by(exact(bind_other s (strlit "br")(ValWord branch)top_key top ltac:(discriminate)Top)).
destruct(normal_decl _ _ _ _ _ _ Body)as(i & v & Read & Updates & ->).
rewrite(frame_load_value outer top 32 (n2w slot) i T Cursor Read)in Updates.
set(entry:=set_var (strlit "i")(ValWord(n2w slot))outer)in Updates.
assert(Ready:has_word entry top_key top /\has_word entry(strlit "i")(n2w slot) /\
has_word entry branch_node_key branch /\has_word entry(strlit "result")child).
{ unfold entry,outer,has_word,top_key,branch_node_key;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Ready as(Te & I & B & Ch).
destruct(seq_done _ _ _ _ Updates)as(linked & PutChild & Rest).
destruct(seq_done _ _ _ _ Rest)as(ready & Occ & Advance).
destruct(evaluated_witness_branch_child entry linked (w2n hp)kinds live branch child slot lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)Graph Values Live Kind Index Valid B I Ch PutChild)
as(Linked & VLinked).
destruct(stored_word entry linked child_address(Var Local(strlit "result")) _ child
(child_address_eval entry branch slot B I)Ch PutChild)as(_ & _ & KeepChild).
destruct(store_keeps_bindings _ _ _ _ PutChild)as(L & G).
assert(Tl:has_word linked top_key top)by(unfold has_word;rewrite L;exact Te).
destruct(advancing_branch_occupancy linked ready top _ Tl Occ)as(Lr & Gr & KeepOcc).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room.
change(w2n branch+176<=w2n hp)in Room.
unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BranchFits:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room;exact Room. }
assert(KeepHeap:forall a,w2n a+8<=w2n hp ->memory ready a=memory linked a).
{ intros a Fit;apply KeepOcc;intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Forest:witness_forest ready hp lo hi kinds live).
{ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Linked KeepHeap)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout VLinked KeepHeap)). }
assert(Saved:memory ready(top+n2w 24)%w=panSem.Word arr).
{ rewrite KeepOcc,KeepChild.
- exact Arr.
- change((top+n2w 24)%w<>slot_address branch slot).
intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
assert(KeepRow:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+272 ->memory ready a=memory s a).
{ intros a From To;rewrite KeepHeap by lia.
apply KeepChild.
change(a<>(branch+n2w(32+slot*8))%w).
exact(witness_node_word_avoids_range (w2n arr)(w2n arr+272)(w2n hp)kinds live
branch a (32+slot*8) Layout ltac:(pose proof(w2n_lt hp);lia)Live
ltac:(rewrite Kind;cbn [trie_block_bytes];lia)SeparatedRanges From To). }
assert(ReadyRows:bounded_descriptors ready arr 17 lo hi).
{ intros j J;destruct(Rows j J)as(ptr & len & Data & Span).
exists ptr,len;split;[|exact Span].
unfold descriptor in *;rewrite !KeepRow;[exact Data| | | |].
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Map:mapped ready)
by(exact(mapped_preserved _ _ _ _ Occ(mapped_preserved _ _ _ _ PutChild M))).
assert(Ptrs:arena_pointers ready hp fp sp)by(unfold arena_pointers;rewrite Gr,G;exact Arena).
assert(Locs:forall k w,has_word entry k w ->has_word ready k w).
{ intros k w W;unfold has_word;rewrite Lr,L;exact W. }
destruct(witness_advance_branch_keeps_forest ready v hp fp sp branch top arr slot lo hi kinds live
Map Ptrs Order (Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind
Low Upper Forest Advance)as(End & Parent & Last).
split;[exact End|].
split.
- intros prev Link.
assert(Link':memory ready top=panSem.Word prev).
{ rewrite KeepOcc,KeepChild.
- exact Link.
- change(top<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot in E;lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;lia. }
apply leave_word;[discriminate|apply leave_word;[discriminate|exact(Parent prev Link')]].
- intros a In Off Slot Cursor' Occ'.
change(memory v a=memory s a).
rewrite Last by assumption;rewrite KeepOcc by exact Occ';apply KeepChild;exact Slot.
Qed.
End Qb0T.

Module QbKp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb0T Qbob QhA Qa92 Qawf Qa2W QaWq Qa35 QZv QeR Qax Qae QarZ Qs4 Qlo QZ QQ QpJ QU.

Open Scope N_scope.

Theorem returning_witness_branch_state {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays (memory s) top(BranchFrame slot::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
evaluate(resume_branch,s)=(None,t) ->
exists parent frames mode,
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
arena_pointers t hp fp sp /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t hp lo hi kinds live /\
active_witness_records t hp lo hi kinds live parent frames /\
separated_record_arrays (memory t) parent frames kinds live /\
protected_witness_database t db arr n lo hi end_db /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child live node) \/
(mode=2 /\exists j,frames=BranchFrame j::rest /\has_word t(strlit "slot")(n2w j))).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix Hi DatabaseEnd Run.
pose proof Record as (ds & saved & Extent & Desc & (branch & Branch & Kind & Br) & Link & Older).
pose proof Desc as (Ds & _).
pose proof Sep as (ds' & saved' & D & L & Ranges & OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_ & Low & High & Fields & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
assert(Width:w2n branch+176<=w2n hp).
{ pose proof(proj1(proj1 Forest)branch Branch)as Size;rewrite Kind in Size;exact Size. }
destruct(witness_branch_resume_keeps_forest s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)
Branch Kind Live Low ltac:(lia) Forest Run)as(New & Parent & Keep).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Fields;lia);lia. }
assert(OffsetRoom:forall off,witness_branch_value_offset off ->off+8<=trie_block_bytes(kinds branch)).
{ intros off H;unfold witness_branch_value_offset in H;rewrite Kind;cbn [trie_block_bytes].
destruct H as[->|[->|[->| ->]]];lia. }
assert(Writes:forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a).
{ intros a Fit Changed.
destruct(decide(a=slot_address branch slot))as[EqSlot|Other].
- exists branch,(32+slot*8);split;[exact Branch|split;[|exact EqSlot]].
destruct Fields as(Index & _);rewrite Kind;cbn [trie_block_bytes];lia.
- destruct(classical_dec(exists off,witness_branch_value_offset off /\a=(branch+n2w off)%w))
as[(off & Off & Equal)|Outside].
+ exists branch,off;exact(conj Branch(conj(OffsetRoom off Off)Equal)).
+ exfalso;apply Changed,Keep;[left;lia| |exact Other| |].
* intros off Off Eq;apply Outside;exists off;auto.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Scratch:forall a,active_witness_record_cell(memory s)top(BranchFrame slot::rest)a ->memory t a=memory s a).
{ intros a A.
destruct(active_record_observations_in_scratch top (BranchFrame slot::rest)
(memory s)(w2n sp)scratchEnd a Chain Ceiling A)as(Above & _).
apply Keep;[now right| | | |].
- intros off Off ->;rewrite frame_slot_offset in Above by
(pose proof(OffsetRoom off Off);rewrite Kind in *;cbn [trie_block_bytes]in *;lia).
pose proof(OffsetRoom off Off)as Room;rewrite Kind in Room;cbn [trie_block_bytes]in Room;lia.
- intros ->;rewrite ExactSlot in Above;destruct Fields as(I & _);lia.
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 32 Chain Ceiling A (or_introl eq_refl)).
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 40 Chain Ceiling A (or_intror(or_introl eq_refl))). }
destruct(active_records_avoid_witness_writes s t hp lo hi kinds live top (BranchFrame slot::rest)
Record Sep (proj1 Forest)Writes Scratch)as(After & Separated).
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Space & Eq).
exact(False_rect _(witness_node_word_avoids_range 0 (w2n end_db)(w2n hp)kinds live
node a off (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)In Space Prefix ltac:(lia)Fit Eq)). }
destruct(resume_branch_decreases s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent & frames & mode & P & Md & End & Current & _ & Cases).
pose proof(Parent saved Link)as Saved.
assert(ParentEq:parent=(if slot <? 15 then top else saved)).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
exists parent,frames,mode;split;[exact P|split;[exact Md|split;[exact End|split;[exact Current|split;[exact New|]]]]].
destruct Cases as[(Small & Slot & -> & ->)|(Last & Result & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in ParentEq;subst parent.
split;[exact(advance_owned_branch_record _ _ _ _ _ _ _ _ slot (slot+1) After)|].
split;[exact Separated|split;[exact Database|right;split;[reflexivity|exists(slot+1);auto]]].
- assert(LtFalse:(slot <? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in ParentEq;subst parent.
destruct After as(_ & older & _ & _ & _ & Stored & Tail).
assert(Link':memory t top=panSem.Word saved)by(rewrite Scratch;[exact Link|now left]).
rewrite Link' in Stored;injection Stored as Eq;subst older.
destruct Separated as(_ & older & _ & Stored & _ & TailRanges).
rewrite Link' in Stored;injection Stored as Eq;subst older.
split;[exact Tail|split;[exact TailRanges|split;[exact Database|left;split;[reflexivity|]]]].
exists branch;split;[exact Result|now right].
Qed.
End QbKp.

Module Qbx6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QbKo Qbx5 QbKp QaCA QZv QeR Qax Qae Q2V QarZ Qa92 Qawf Qa2W QaWq Qs4 Qlo Qbrp QaB QU QaM QQ Qat QaT.

Open Scope N_scope.

Theorem resume_witness_iteration {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
has_word s(strlit "db")db ->has_word s go_key(n2w 1) ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next parent frames mode ks more,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
has_word t(strlit "db")db /\has_word t go_key(n2w 1) /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent frames /\
separated_record_arrays (memory t) parent frames ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child more node) \/
(mode=2 /\exists f tail,frames=f::tail /\has_word t(strlit "slot")(n2w(witness_frame_item f)))).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Run.
destruct(witness_resume_hash_entry s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)
as(entry & last & Arm & Exit & Map & Ptrs & Ch & Trees & Records' & Sep & Owned' & Locals).
assert(Final:forall name w,name<>strlit "hash" ->has_word last name w ->has_word t name w).
{ intros name w Ne W;rewrite Exit;apply leave_word;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,
active_witness_records last heap lo hi ks more parent frames ->
active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(preserve_active_witness_records last t heap heap lo hi ks more ks more parent frames Recorded);
[reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:protected_witness_database last db arr n lo hi end_db ->
protected_witness_database t db arr n lo hi end_db).
{ intros H;apply(protected_witness_database_keeps last t db arr n lo hi end_db H);
[rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
assert(Db':has_word t(strlit "db")db).
{ unfold has_word;rewrite(QaM.framed_sound (strlit "db") resume_nonempty eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':has_word t go_key(n2w 1)).
{ unfold has_word;rewrite(QaM.framed_sound go_key resume_nonempty eq_refl s t None Run Logic.I).
exact Go. }
assert(T:has_word entry top_key top)by exact(Locals top_key top ltac:(discriminate)Top).
assert(Md:has_word entry empty_mode(n2w 0))by exact(Locals empty_mode (n2w 0) ltac:(discriminate)Mode).
assert(R:has_word entry(strlit "result")child)by exact(Locals (strlit "result") child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(returning_witness_extension_state entry last hp fp sp top child db arr end_db n lo hi
rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End Arm)
as(parent & Rise & A & O & P & Mode' & Result & C & New & Active & S & Database & Disjoint).
exists(heap_next hp(n2w 56)),parent,rest,0,(extended_kind kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]].
- destruct(returning_witness_branch_state entry last hp fp sp top child db arr end_db n lo hi
slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End Arm)
as(parent & frames & mode & P & Mode' & A & C & New & Active & S & Database & Cases).
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> & node & Node & In)|(-> & j & Frames & Slot)].
+ left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]].
+ right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|]].
apply Final;[discriminate|exact Slot].
Qed.
End Qbx6.

Module QbFO.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QbFN Qbrp Qbx6 QarZ Qa92 Qawf Qa2W QaFw QaWq QaEf Qcs Qaih QZv QeR Q2V Qax Qae Qax9 QaWb QaB0 Qad Qs4 Qlo QU QaM Qba QQ QaNN QbQ Qa0.

Open Scope N_scope.
Local Opaque evaluate.

Definition witness_assembly_payload {F}(s:state 64 F) lo hi live frames mode:Prop:=
(mode=0 /\exists child,has_word s(strlit "result")child /\live_child live child) \/
(mode=1 /\exists p n,has_word s(strlit "cur_p")p /\has_word s(strlit "cur_n")n /\
lo<=w2n p /\w2n p+w2n n<=hi) \/
(mode=2 /\exists frame rest,frames=frame::rest /\
has_word s(strlit "slot")(n2w(witness_frame_item frame))).

Record witness_assembly {F}(s:state 64 F) db arr end_db n lo hi fp hp sp top frames mode kinds live:Prop:={
assembly_mapped:mapped s;
assembly_pointers:arena_pointers s hp fp sp;
assembly_order:ordered_arenas hp fp sp;
assembly_top:has_word s top_key top;
assembly_mode:has_word s empty_mode(n2w mode);
assembly_go:has_word s go_key(n2w 1);
assembly_db_word:has_word s(strlit "db")db;
assembly_chain:witness_chain(memory s)(w2n sp)scratchEnd top frames;
assembly_forest:witness_forest s hp lo hi kinds live;
assembly_records:active_witness_records s hp lo hi kinds live top frames;
assembly_ranges:separated_record_arrays (memory s) top frames kinds live;
assembly_db:protected_witness_database s db arr n lo hi end_db;
assembly_db_range:witness_range_separated 0 (w2n end_db)kinds live;
assembly_end:w2n end_db<=w2n hp;
assembly_cap:hi<=w2n hp;
assembly_payload:witness_assembly_payload s lo hi live frames mode
}.

Definition witness_building {F}(s:state 64 F) db arr end_db n lo hi fp:Prop:=
exists hp sp top frames mode kinds live,
witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live.

Definition witness_built {F}(s:state 64 F) (end_db fp:word 64) lo hi:Prop:=
exists hp sp kinds live root,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
witness_forest s hp lo hi kinds live /\
witness_range_separated 0 (w2n end_db)kinds live /\
has_word s go_key(n2w 0) /\has_word s(strlit "result")root /\live_child live root.

Local Lemma witness_database_rows_fit {F}(s:state 64 F) db arr n lo hi end_db:
protected_witness_database s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & Fit & _);exact Fit. Qed.

Theorem witness_assembly_step {F}(s t:state 64 F) db arr end_db n lo hi fp:
witness_building s db arr end_db n lo hi fp ->
evaluate(snd witness_loop,s)=(None,t) ->
witness_building t db arr end_db n lo hi fp \/witness_built t end_db fp lo hi.
Proof.
intros(hp & sp & top & frames & mode & kinds & live &
[M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload])Run.
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)
by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:owned_witness_database s db arr n lo hi).
{ apply(protected_witness_database_owned _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:old_heap_words s t hp ->protected_witness_database t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> & child & Result & Live)|[(-> & p & length & P & N & Lo & Hi)|(-> & frame & rest & -> & Slot)]].
- destruct frames as[|frame rest].
+ change(top=n2w 0)in Chain;subst top.
rewrite(empty_witness_body s Mode Top)in Run.
destruct(assignment_state _ _ _ _ Run)as(value & [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply bind_same|]]]]].
split;[exact(bind_other _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|exact Live].
+ destruct(resume_witness_iteration s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Run)
as(next & parent & frames & mode & ks & more & Rise & P & O & T & Md & D & G & Ch & Trees &
Rs & S & Database & Sep & Choice).
left;exists next,sp,parent,frames,mode,ks,more.
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:witness_configuration s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(decode_iteration_keeps_graph s t hp fp sp db arr top p length n lo hi frames kinds live
Config Owned DbFit Records Ranges Forest DbWord P N Lo Hi Cap Run)
as(next & scratch & parent & frames' & mode & ks & more & Rise &
(_ & Ptr & Ord' & T & Md & Ch & _ & _) & _ & Rs & S & Trees & Added & Old & Same & Locals & Choice).
left;exists next,scratch,parent,frames',mode,ks,more.
constructor;try assumption;try lia.
+ exact(Locals go_key (n2w 1) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Go).
+ exact(Locals (strlit "db") db ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) DbWord).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct Choice as[Child|(-> & f & Frames & Shape & Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(resolve_iteration_keeps_graph s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)
as(next & ks & more & descends & Rise & P & O & T & Md & Ch & Rs & S & _ & Trees &
NewPayload & Added & Old & Same & DbWord' & Go').
left;exists next,sp,top,(frame::rest),(resolve_mode descends),ks,more.
constructor;try assumption;try lia.
+ exact(Go' _ Go).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct descends.
* right;left;exact(conj eq_refl NewPayload).
* left;exact(conj eq_refl NewPayload).
Qed.

Local Lemma witness_assembly_after_tick {F}(s:state 64 F)db arr end_db n lo hi fp:
witness_building s db arr end_db n lo hi fp ->
witness_building (dec_clock s) db arr end_db n lo hi fp.
Proof.
intros(hp & sp & top & frames & mode & kinds & live & Inv).
exists hp,sp,top,frames,mode,kinds,live.
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(preserve_active_witness_records s (dec_clock s) hp hp lo hi kinds live kinds live
top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.

Theorem returning_witness_loop_builds_forest {F}(s t:state 64 F)db arr end_db n lo hi fp:
witness_building s db arr end_db n lo hi fp ->
evaluate(witness_scan,s)=(None,t) ->
witness_built t end_db fp lo hi.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build Run.
pose proof Build as (_ & _ & _ & _ & _ & _ & _ & [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _]).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
assert(Guard:eval s(fst witness_loop)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn [eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn [ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd witness_loop,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(witness_ordinary _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(witness_assembly_step (dec_clock s)u db arr end_db n lo hi fp
(witness_assembly_after_tick _ _ _ _ _ _ _ _ Build)Body)as[Next|Finished].
+ pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn [dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next Run).
+ destruct Finished as(hp & sp & ks & more & root & Arena & Ord & Forest & Sep & Stop & R & Live).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(stopped_witness u Stop)in Run;injection Run as <-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R Live)))))).
Qed.
End QbFO.

Module QbBH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbFO Qaih Qcs QaEf Q2V QarZ Qax Qae QZv QeR Qa2W QaFw Qawf QaWq Qs4 Qlo QT QU Qad QQ QgB Qa0 QaB QiT QaB0 QaT.

Open Scope N_scope.
Local Opaque evaluate.

Definition returns_witness_forest {F}(s:state 64 F) program (initial fp:word 64) lo hi:Prop:=
forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->
exists hp sp kinds live root,
ret=ValWord root /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\
witness_forest t hp lo hi kinds live /\witness_range_separated 0 (w2n initial)kinds live /\live_child live root.

Local Lemma witness_forest_declarations {F} p (s:state 64 F) initial fp lo hi:
after_declarations s p (fun u=>returns_witness_forest u (drop_declarations p) initial fp lo hi) ->
returns_witness_forest s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn [after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg & u & V & Eval & ->).
exact(IH p _ (H _ V) ret u Eval).
Qed.

Theorem returning_witness_body_graph {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
returns_witness_forest s (function_body guestFn__decode_witness_node_body) hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply witness_forest_declarations.
change(drop_declarations(function_body guestFn__decode_witness_node_body))with
(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold returns_witness_forest.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp PV curn NV mode [= <-] slot [= <-] go [= <-].
cbn [eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as <-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as <-.
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st) end.
assert(T:has_word entry top_key(n2w 0)).
{ unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:has_word entry empty_mode(n2w 1)).
{ unfold entry,has_word,empty_mode;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:witness_building entry db arr hp n lo hi fp).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
constructor.
- exact M.
- exact Arena.
- exact Order.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+ split;[intros node []|intros a b []].
+ split;[intros node []|intros node off []].
- exact Logic.I.
- exact Logic.I.
- apply(protected_witness_database_keeps s entry db arr n lo hi hp
(protect_existing_witness_database s db arr n lo hi hp Db (proj1 Arena)Extent));reflexivity.
- intros node [].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:witness_ranked entry(decoder_rank(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:ordered_at_frame entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad & _);discriminate Bad.
- destruct(returning_witness_loop_builds_forest entry u db arr hp n lo hi fp Build Loop)
as(next & scratch & kinds & live & root & Pointers & ArenaOrder & Forest & Sep & _ & Result & Live).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep Live))))).
Qed.
End QbBH.

Module Qch9.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbBH QhX QaCE Qax Qae Qa2W QaFw Qa91 QaSF Qawf Qad Qcs QarZ QaT Qa0 QU QT QN QQ Qba QZ QaB Qau Qaj Qboi Qlo Qat.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail (s t:state 64 F) out:
evaluate(Seq (panLang.Call (Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key cleanup cleanup_args)))) f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,
extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn [evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate Run.
- destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);[|discriminate Run].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate Run.
destruct(_ && _)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(releasing_handler _ _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(releasing_handler _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply releasing_handler_exit;[exact H|exact Logic.I].
Qed.

Local Lemma witness_database_same_frame {F}(s t:state 64 F) hp db arr n lo hi:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n arr+16*n<=w2n hp ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owned_witness_database s db arr n lo hi ->owned_witness_database t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(owned_witness_database_keeps s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(descriptor_rows_stay s t arr hp n lo hi Fits
(proj2(owned_witness_database_lookup s db arr n lo hi Db))
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.

Theorem mpt_cleanup_returns_witness_forest {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
returns_witness_forest s (function_body guestFn__decode_witness_node_mpt) hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap ret t Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(nd & z & _ & Tail & ->).
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(args & pc & ls & shape & value & mid & Args & Look & Call & Finish).
cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,DB,P,N in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node_body")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:owned_witness_database callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi (proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:has_word callee(strlit "db")db /\has_word callee(strlit "p")input /\has_word callee(strlit "n")size).
{ unfold callee,has_word;cbn [set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(returning_witness_body_graph callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap value mid Call)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In).
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(Ret:has_word returning(strlit "nd")root)
by(unfold returning,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_cached_local returning z (strlit "nd")root ret Ret Finish)as(-> & ->).
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Ptrs(conj Ord(conj Forest(conj Sep In))))).
Qed.

Theorem returning_witness_node_graph {F}(s t:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return ret),t) ->
exists next kinds live root,
ret=ValWord root /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
witness_forest t next lo hi kinds live /\witness_range_separated 0 (w2n hp)kinds live /\live_child live root.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & mark & z & u & [= <-] & Look & Call & Rest & ->).
rewrite(proj1 M)in Look.
destruct(mark_result pc ls rt s z sp mark Look (proj2(proj2 Arena))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(e & y & _ & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(nd & exit & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(returning_cleanup_arguments _ _ _ _ _ _ _ _ _ _ _ Tail)
as(vs & block & bindings & shape & item & parsed & Args & Lookup & Parse & After).
assert(A:extra.OPT_MMAP(eval start)
[Var Local(strlit "db");Var Local(strlit "p");Var Local(strlit "n");Var Local(strlit "mark")]=
Some[ValWord db;ValWord input;ValWord size;ValWord sp]).
{ unfold start;cbn [extra.OPT_MMAP eval set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,DB,P,N;reflexivity. }
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node_mpt")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],
(function_body guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
assert(C:code start=guest_table)by exact(proj1 M).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Parse with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Dbc:owned_witness_database callee db arr n lo hi).
{ apply(witness_database_same_frame s callee hp db arr n lo hi (proj1 Arena)(proj1(proj2 Order))Extent);
try reflexivity;exact Db. }
assert(W:has_word callee(strlit "db")db /\has_word callee(strlit "p")input /\has_word callee(strlit "n")size).
{ unfold callee,has_word;cbn [set_locals locals]. repeat split;rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(mpt_cleanup_returns_witness_forest callee hp fp sp db arr input size n lo hi M Arena Order Dbc Extent
(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Low High Cap item parsed Parse)
as(next & scratch & kinds & live & root & -> & Ptrs & Ord & Forest & Sep & In).
assert(NoReturn:forall (a b:state 64 F) w,
evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "mark")],a)<>
(Some(panSem.Return w),b)).
{ intros a b w H.
destruct(ordinary_call_exit _ _ _ _ _ H Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _).
discriminate Bad. }
destruct(seq_return_after _ _ _ _ _ NoReturn After)as(released & Rel & Finish).
destruct(ordinary_call_exit _ _ _ _ _ Rel Logic.I)
as(args' & pc' & ls' & rt' & value & done0 & Args' & Look' & Ran & _ & ->).
set(before:=set_var (strlit "nd")(ValWord root)(set_locals(locals start)parsed))in *.
assert(Mark:has_word before(strlit "mark")sp).
{ unfold before,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(extra.OPT_MMAP(eval before)[Var Local(strlit "mark")]=Some args')in Args'.
cbn [extra.OPT_MMAP eval]in Args';rewrite Mark in Args';injection Args' as <-.
unfold before in Look';cbn [set_var set_locals code]in Look'.
rewrite(proj1(mapped_preserved _ _ _ _ Parse M))in Look'.
destruct(release_result _ _ _ _ _ _ _ Look' Ran)as[G Mem].
lazymatch type of Finish with evaluate(_,?st)=_=>set(returning:=st)in * end.
assert(R:has_word returning(strlit "nd")root).
{ unfold returning,before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(returned_cached_local returning exit (strlit "nd")root ret R Finish)as(-> & ->).
exists next,kinds,live,root;split;[reflexivity|split;[|split]].
- change(arena_pointers done0 next fp sp).
destruct Ptrs as(Hp & Fp & _);unfold arena_pointers;rewrite G,!FLOOKUP_UPDATE;exact(conj Hp(conj Fp eq_refl)).
- destruct Ord as(Base & Limit & _ & _ & _ & Al & _).
destruct Order as(_ & _ & Floor & Between & High' & _ & Fp & Sp).
exact(conj Base(conj Limit(conj Floor(conj Between(conj High'(conj Al(conj Fp Sp))))))).
- split;[|exact(conj Sep In)].
change(witness_forest done0 next lo hi kinds live);unfold witness_forest in *.
rewrite Mem;exact Forest.
Qed.
End Qch9.

Module QcuA.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbUI QarZ QbOY QaCE QeR Qax Qae QZ QaI QaC Qad QaT Qat QU QT QN Qa0 QaB Qba QaA Qbx QJ Qac QlC QcP Qa8 Qs4 Qlo QaFv QaG QaN Qbff.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition root_hash_copy:prog 64:=
Call(Some(None,None))(strlit "memcpy")
[Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].

Local Definition root_hash_bind:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq root_hash_copy
(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).

Local Definition root_hash_guard:exp 64:=
Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).

Local Lemma witness_suffix_shape:
witness_hash_suffix=Seq(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.

Local Lemma witness_hash_copy_frame {F}(s t:state 64 F) dst src:
code s=guest_table ->has_word s(strlit "h")dst ->has_word s(strlit "root_hash")src ->
w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 32.
Proof.
intros C D H Space Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & rv & z & (args & A & L & _) & Call & Frame & Locals).
cbn [extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Destination:has_word callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(copied_range callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(state_frame t)=globals(state_frame callee));rewrite Frame.
exact(memcpy_globals callee z _ C Call).
- intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.

Theorem returning_root_hash_suffix {F}(s t:state 64 F) (hp node hash:word 64) lo hi kinds live ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nd")node ->has_word s(strlit "root_hash")hash ->
live_child live node ->witness_forest s hp lo hi kinds live ->
evaluate(witness_hash_suffix,s)=(Some(panSem.Return ret),t) ->
ret=ValWord node /\witness_forest t hp lo hi kinds live /\allocated_through(w2n hp)(globals t).
Proof.
intros C Hp Limit Nd Hash Live Forest Run.
rewrite witness_suffix_shape in Run.
destruct(returning_sequence (If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))) s t ret eq_refl Run)as(u & Cache & Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn [eval];rewrite Nd;cbn [ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite take_false in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as <-.
destruct(returned_cached_local s t (strlit "nd")node ret Nd Return)as(-> & ->).
split;[reflexivity|split;[exact Forest|exists hp;exact(conj Hp(conj(N.le_refl _)Limit))]].
- rewrite take_true in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(normal_bind _ _ _ _ _ _ _ Cache)as(args & b & ls & rt & v & z & finish & A & L & Alloc & Tail & ->).
injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Bytes:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(heap_alloc_return callee z (n2w 32)v C Bytes Alloc)as(allocated & Old & Room & Top & -> & Mem & Global).
change(heap_ptr_at s allocated)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(heap_next hp(n2w 32)))as WordLimit.
set(entry:=set_var (strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:has_word entry(strlit "h")hp)by apply bind_same.
assert(Hs:has_word entry(strlit "root_hash")hash)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:has_word entry(strlit "nd")node)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(seq_done _ _ _ _ Tail)as(copied & Copy & Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc & CopyG & Keep).
assert(Nc:has_word copied(strlit "nd")node)by(unfold has_word;rewrite Loc;exact Node).
assert(Who:has_word copied(strlit "h")hp)by(unfold has_word;rewrite Loc;exact H).
destruct(stored_word copied finish _ (Var Local(strlit "h")) _ hp
(increment_eval copied _ _ (n2w 24)Nc) Who Put)as(_ & _ & Write).
destruct(store_keeps_bindings _ _ _ _ Put)as(Same & StoreG).
assert(Ret:has_word(leave_local s finish(strlit "h"))(strlit "nd")node).
{ apply leave_word;[discriminate|unfold has_word;rewrite Same;exact Nc]. }
destruct(returned_cached_local _ t (strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout & Graph & Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
split;[reflexivity|split].
+ split;[exact Layout|].
exact(witness_metadata_preserves_graph (memory copied)(memory finish)(w2n hp)kinds live node 24 lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)In
ltac:(destruct(kinds node);cbn[trie_block_bytes];lia)(or_intror(or_intror eq_refl))
(preserve_older_witness_graph _ _ hp _ _ Layout Graph OldHeap)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values OldHeap)Write).
+ exists(heap_next hp(n2w 32));split;[|lia].
change(heap_ptr_at finish(heap_next hp(n2w 32))).
unfold heap_ptr_at;rewrite StoreG,CopyG.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 32)))).
rewrite Global,FLOOKUP_UPDATE;reflexivity.
Qed.
End QcuA.

Module QbBI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbUI Qch9 QcuA Qax Qae QaSF QaFw Qch6 QpF QarZ Qs4 Qlo QaFv QaG Qawf QQ QT QU QaN Qa90 Qad.

Open Scope N_scope.

Theorem decoded_witness_root_returns_forest {F}(s t:state 64 F)
(hp fp sp db hash arr:word 64)n lo hi ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->hi<=w2n hp ->
has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return ret),t) ->
exists bound kinds live root,ret=ValWord root /\allocated_through(w2n bound)(globals t) /\
witness_forest t bound lo hi kinds live /\witness_range_separated 0 (w2n hp)kinds live /\live_child live root.
Proof.
intros M Arena Order Db Extent Cap D Hash Run.
destruct(decide(ret=ValWord(n2w 0)))as[->|Nonzero].
- exists hp,(fun _=>hashed_block),(fun _=>False),(n2w 0).
split;[reflexivity|split;[exact(public_decoder_heap_floor s t hp fp sp _ M Arena Order Run)|]].
split;[|split;[intros node []|now left]].
split;[split;[intros node []|intros a b []]|split;[intros node []|intros node off []]].
- destruct(returned_witness_root_input s t db hash arr n lo hi ret
(proj1 M)D Hash(owned_witness_database_lookup s db arr n lo hi Db)Run Nonzero)
as(en & decoded & p & length & child & post & closed & _ & DbWord & P & N & Low & High & Decode &
Frame & Nd & H & C & Mem & G & Tail & Memory & GlobalEnd).
pose proof(Frame hp fp sp M Arena Order)as Entry.
assert(Dbc:owned_witness_database en db arr n lo hi).
{ exact(rlp_frame_keeps_registered_database s en hp fp sp db arr n lo hi
(proj1 Arena)(proj1(proj2 Order))Extent Db Entry). }
destruct Entry as(Map & Ord & Pointers & _ & _).
destruct(returning_witness_node_graph en decoded hp fp sp db arr p length n lo hi child
Map Pointers Ord Dbc Extent DbWord P N Low High Cap Decode)
as(next & kinds & live & root & -> & Ptrs & O & Forest & Sep & In).
assert(Heap:heap_ptr_at post next)by(unfold heap_ptr_at;rewrite G;exact(proj1 Ptrs)).
assert(AtPost:witness_forest post next lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct(returning_root_hash_suffix post closed next root hash lo hi kinds live ret
C Heap (proj1(proj2 O))Nd H In AtPost Tail)as(-> & End & Alloc).
exists next,kinds,live,root;split;[reflexivity|split;[rewrite GlobalEnd;exact Alloc|]].
split;[|exact(conj Sep In)].
unfold witness_forest;rewrite Memory;exact End.
Qed.
End QbBI.

Module QaNV.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QarZ Qlo Qawf QbFM QaN Qad QZ.

Open Scope N_scope.

Definition published_witness_forest {F}(s:state 64 F)(ws:word 64)lo hi:Prop:=
exists bound kinds live child,
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
memory s(ws+n2w 24)%w=panSem.Word child /\
allocated_through(N.max(w2n ws+40)(w2n bound))(globals s) /\
witness_forest s bound lo hi kinds live /\
witness_range_separated 0 (w2n ws+40)kinds live /\
live_child live child.

Lemma published_witness_forest_frame {F}(s t:state 64 F)(ws hp:word 64)lo hi:
published_witness_forest s ws lo hi ->heap_ptr_at s hp ->
allocated_through(w2n hp)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
published_witness_forest t ws lo hi.
Proof.
intros (bound & kinds & live & child & Ws & Root & Alloc & Forest & Sep & In)
Heap (stop & Stop & NoShrink & Ceiling) Key Keep.
destruct Alloc as(base & Base & Space & _).
unfold heap_ptr_at in Heap;rewrite Heap in Base;injection Base as <-.
exists bound,kinds,live,child;rewrite Key;split;[exact Ws|split].
- rewrite Keep;[exact Root| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exists stop;split;[exact Stop|lia]|split;[|exact(conj Sep In)]].
apply(preserve_witness_forest_in_region s t bound (w2n ws+40) lo hi kinds live Forest Sep).
intros a Above Below;apply Keep;lia.
Qed.
End QaNV.
