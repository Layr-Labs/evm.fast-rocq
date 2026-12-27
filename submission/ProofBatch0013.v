From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0012 ProofBatch0004 ProofBatch0009 ProofBatch0005 ProofBatch0007 ProofBatch0003 ProofBatch0008 ProofBatch0001 ProofBatch0011 ProofBatch0010.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend Require wordLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qad.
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
Import QT QU Qaj Qft Qdw Qba QfW Qkl QaC QaI QY.
Open Scope N_scope.
Import QfY Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Definition heap_ptr_at {F} (s:state 64 F) p:=FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p).
Lemma heap_bind_range {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
Proof.
intros C Hp Fit V E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct (heap_alloc_return st z bytes val C ltac:(reflexivity) Alloc)
as (base & Start & Room & Lim & -> & Mem & G) end.
change (heap_ptr_at s base) in Start;unfold heap_ptr_at in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(heap_next p bytes) end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans (evaluate_code_invariant _ _ _ _ Alloc) C).
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Definition array_size d:exp 64:=Panop Mul [Op Add [Var Local(strlit "ncap");Const(n2w 1)];Const(n2w d)].
Lemma array_size_eval {F} (s:state 64 F) cap d:has_word s (strlit "ncap") (n2w cap) ->
eval s (array_size d)=Some(ValWord(n2w((cap+1)*d))).
Proof.
intro C;cbn [array_size eval extra.OPT_MMAP];rewrite C.
change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((cap+1)*d))));
rewrite (proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition allocate_arrays:=DecCall (strlit "nodes") One (strlit "alloc") [array_size 32]
(Seq (write_field 40 (Var Local(strlit "nodes"))) (last_allocation (strlit "alloc"))).
Definition order_init:=Seq (write_field 48 (Var Local(strlit "order"))) root_init.
Definition order_writes order cap:field_writes:=(48,order)::root_writes cap.
Lemma order_init_trace {F} (s:state 64 F) tab order cap:
has_word s (strlit "t") tab -> has_word s (strlit "order") order -> has_word s (strlit "ncap") cap ->
store_trace s tab (ValWord tab) (order_writes order cap) order_init.
Proof.
intros T O C;split;[|exact(root_init_trace _ _ _ T C)].
intros u L;split;[apply increment_eval|];unfold has_word in *;cbn [eval];rewrite L;assumption.
Qed.
Definition array_ranges (tab nodes order:word 64) cap :=
w2n tab+88<=w2n nodes /\ w2n nodes+(cap+1)*32<=w2n order /\ w2n order+(cap+1)*8<=w2n heap_limit.
Theorem allocate_arrays_result {F} (s t:state 64 F) tab nodes cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "ncap") (n2w cap) ->
heap_ptr_at s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n heap_limit -> (cap+1)*32<dimword 64 ->
evaluate(allocate_arrays,s)=(Some(panSem.Return ret),t) ->
exists order,ret=ValWord tab /\ array_ranges tab nodes order cap /\
gas_cell t tab 40=panSem.Word nodes /\ gas_cell t tab 48=panSem.Word order /\ gas_cell t tab 56=panSem.Word(n2w 0) /\
gas_cell t tab 64=panSem.Word(n2w 1) /\ gas_cell t tab 72=panSem.Word(n2w 0) /\ gas_cell t tab 80=panSem.Word(n2w cap) /\
(forall off,off<40 -> gas_cell t tab off=gas_cell s tab off).
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct (heap_bind_range _ _ _ _ _ _ _ _ C Hp Fit (array_size_eval _ _ 32 Cap) E)
as (u & final & order & Lu & Mu & Cu & Ou & Room & Limit & Run & Out).
assert (Tu:has_word u (strlit "t") tab /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as (Tu & Nu & Capu).
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "nodes")) _ _ (increment_eval u _ _ (n2w 40) Tu) Nu Put) as (_ & Node & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
assert (Ov:heap_ptr_at v order) by (unfold heap_ptr_at;rewrite Gv;exact Ou).
assert (Cv:code v=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Put) Cu).
assert (Kv:has_word v (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lv;exact Capu).
destruct (heap_bind_range _ _ _ _ _ _ _ _ Cv Ov Limit (array_size_eval v cap 8 Kv) Tail) as (w & z & stop & Lw & Mw & _ & _ & OrdRoom & End & Init & Mfinal).
assert (W:has_word w (strlit "t") tab /\ has_word w (strlit "order") order /\ has_word w (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as (Tw & Ow & Kw).
destruct (store_trace_sound w w z _ _ _ order_init ret eq_refl (order_init_trace _ _ _ _ Tw Ow Kw) Init) as (-> & _ & Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order;split;[reflexivity|split;[unfold array_ranges;lia|]].
assert (Read:forall off,off<dimword 64 -> gas_cell t tab off=offset_value (order_writes order (n2w cap)) off (gas_cell v tab off)).
{ intros off Bound;unfold gas_cell;rewrite <-Out,<-Mfinal,Writes,read_written_offset;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
repeat split.
- rewrite Read by reflexivity;exact Node.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- rewrite Read by reflexivity;reflexivity.
- intros off Small;rewrite Read by (change (off<18446744073709551616);lia).
cbn [order_writes root_writes offset_value];unfold gas_cell;rewrite Other.
+ rewrite Mu;repeat match goal with |-context[if ?i=? ?j then _ else _]=>destruct (N.eqb_spec i j);[lia|] end;reflexivity.
+ intro Eq;apply offset_equal in Eq;[lia|change (off<18446744073709551616);lia|reflexivity].
Qed.
Lemma leaf_allocation_separation tab nodes order cap idx pos :
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
let tag:=node_field_word nodes idx (n2w 24) in let ordinal:=order_slot order pos in
(tab+n2w 48)%w<>tag /\ tag<>ordinal /\ tag<>(tab+n2w 24)%w /\ ordinal<>(tab+n2w 24)%w /\ tag<>(tab+n2w 56)%w.
Proof.
intros (Header & Nodes & Order) Ix Pos tag ordinal.
change (w2n heap_limit) with 2952790016 in Order.
assert (NF:w2n tag=w2n nodes+w2n idx*32+24).
{ apply (bounded_node_field nodes idx (n2w 24) cap);[change (w2n nodes+(cap+1)*32<=18446744073709551616);lia|exact Ix|reflexivity]. }
assert (OF:w2n ordinal=w2n order+w2n pos*8).
{ unfold ordinal,order_slot,word_add,word_mul;rewrite !w2n_n2w;change (w2n(n2w 8:word 64)) with 8;
change (dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert (Field:forall off,off<88 -> w2n(tab+n2w off)%w=w2n tab+off).
{ intros off Small;unfold word_add;rewrite !w2n_n2w;change (dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
repeat split;intro Eq;apply (f_equal w2n) in Eq;rewrite ?Field in Eq by reflexivity;lia.
Qed.
Corollary marked_leaf_in_arrays {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ valid_field t nodes idx 24 (bytes*n2w 8)%w /\
memory t (order_slot order pos)=panSem.Word idx /\ gas_cell t tab 24=panSem.Word(pos+n2w 1)%w.
Proof.
intros R I P T B Id K Ps D O E;destruct (leaf_allocation_separation _ _ _ _ _ _ R I P) as (A & G & H & L & _).
exact (leaf_mark_result _ _ _ _ _ _ _ _ _ T B Id K Ps D O A G H L E).
Qed.
End Qad.

Module Qp4.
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
Import QT QU Qaj Qft Qdw Qba QfW Qkl QaC QaI QY.
Open Scope N_scope.
Import QfY Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Fixpoint header_stores (fs:list (N*exp 64)) (q:prog 64):=match fs with
| []=>q | (off,e)::tail=>Seq(write_field off e)(header_stores tail q) end.
Fixpoint header_values {F} (s:state 64 F) (fs:list (N*exp 64)) (ws:field_writes):Prop:=
match fs,ws with
| [],[]=>True
| (off,e)::tail,(j,w)::rest=>off=j /\ (forall u:state 64 F,locals u=locals s -> eval u e=Some(ValWord w)) /\ header_values s tail rest
| _,_=>False end.
Lemma header_stores_run {F} (orig:state 64 F) tab fs ws tail:
header_values orig fs ws -> forall (s t:state 64 F) ret,locals s=locals orig -> has_word orig (strlit "t") tab ->
evaluate(header_stores fs tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ code u=code s /\
(forall a,memory u a=written_value tab ws a (memory s a)) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
revert ws;induction fs as [|[off e] fs IH];intros ws Check s t ret L T E;destruct ws as [|[j w] ws];try contradiction.
- exists s;repeat split;assumption || reflexivity.
- destruct Check as (<- & W & More);destruct (return_after_store _ _ _ _ _ _ E) as (u & Put & Run).
assert (Ts:has_word s (strlit "t") tab) by (unfold has_word;rewrite L;exact T).
destruct (stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w off) Ts) (W s L) Put) as (_ & New & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
destruct (IH _ More u t ret (eq_trans Lu L) T Run) as (v & Lv & Gv & Cv & Mem & End).
exists v;split;[congruence|split;[congruence|split;[exact(eq_trans Cv (evaluate_code_invariant _ _ _ _ Put))|split;[|exact End]]]].
intro a;rewrite Mem;cbn [written_value];destruct (decide _) as [->|D];[rewrite New|rewrite Old by exact D];reflexivity.
Qed.
Definition basic_fields:list (N*exp 64):=[(0,Var Local(strlit "key_len"));(8,Var Local(strlit "stride"));(16,Var Local(strlit "cap"));(24,Const(n2w 0))].
Definition key_array_size:exp 64:=Panop Mul [Op Add [Var Local(strlit "ncap");Const(n2w 1)];Var Local(strlit "stride")].
Definition allocate_keys:=DecCall (strlit "keys") One (strlit "alloc") [key_array_size]
(Seq(write_field 32 (Var Local(strlit "keys"))) allocate_arrays).
Definition init_table_fields:=header_stores basic_fields allocate_keys.
Definition basic_words len stride cap:field_writes:=[(0,len);(8,stride);(16,cap);(24,n2w 0)].
Definition key_array_fields {F} (t:state 64 F) tab (nodes:word 64) cap:=exists keys stride,
gas_cell t tab 8=panSem.Word stride /\ gas_cell t tab 32=panSem.Word keys /\ w2n tab+88<=w2n keys /\
w2n keys+w2n(n2w(cap+1)*stride)%w<=w2n nodes.
Definition fresh_heap_table {F} (t:state 64 F) tab len cap:=exists nodes order,
array_ranges tab nodes order cap /\ gas_cell t tab 0=panSem.Word len /\ gas_cell t tab 24=panSem.Word(n2w 0) /\
gas_cell t tab 40=panSem.Word nodes /\ gas_cell t tab 48=panSem.Word order /\ gas_cell t tab 56=panSem.Word(n2w 0) /\
gas_cell t tab 64=panSem.Word(n2w 1) /\ gas_cell t tab 72=panSem.Word(n2w 0) /\ gas_cell t tab 80=panSem.Word(n2w cap) /\
key_array_fields t tab nodes cap.
Theorem init_fields_result {F} (s t:state 64 F) tab keys len stride raw cap ret:
code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> ret=ValWord tab /\ fresh_heap_table t tab len cap.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert (Values:header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_range _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
destruct (allocate_arrays_result z last tab nodes cap ret (eq_trans (evaluate_code_invariant _ _ _ _ Put) Cv) Tz Kz Nz ltac:(lia) NodeFit Small Tail)
as (order & -> & Ranges & No & Or & Root & Next & Free & Capacity & Lower).
split;[reflexivity|exists nodes,order;unfold gas_cell in *;rewrite <-End;split;[exact Ranges|]].
assert (Keys:key_array_fields t tab nodes cap).
{ exists keys,stride;unfold gas_cell;rewrite <-End;split.
- rewrite Lower by reflexivity;rewrite Old,Mv,Init,read_written_offset;try reflexivity;try solve [repeat constructor];
intro Eq;apply offset_equal in Eq;try reflexivity;discriminate.
- split;[rewrite Lower by reflexivity;exact KeySlot|auto]. }
repeat split;try assumption;rewrite Lower by reflexivity;rewrite Old,Mv,Init,read_written_offset;try reflexivity;try solve [repeat constructor];
intro Eq;apply offset_equal in Eq;try reflexivity;discriminate.
Qed.
End Qp4.

Module Qbum.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qjt.
Open Scope N_scope.

Import QU.

Import QdQ.

Import QT.
Import string.
Import Ast.
Definition ci:=strlit "i".
Definition cn:=strlit "n".
Definition cmp_shape:=match function_body guestFn_memeq with
| Dec _ _ _ (Seq (If g (Seq a (Seq b (Seq c (Seq (While _ wide) (While _ word))))) _) (Seq (While _ bytes) (Seq (While _ last) (panLang.Return r)))) =>
(Build_scan_parts g wide word bytes last r,(a,b,c))
| _=>(Build_scan_parts (Const(n2w 0)) panLang.Skip panLang.Skip panLang.Skip panLang.Skip (Const(n2w 0)),(panLang.Skip,panLang.Skip,panLang.Skip)) end.
Definition cmp_program:=let parts:=fst cmp_shape in let '(a,b,c):=snd cmp_shape in
Dec ci One (Const(n2w 0)) (Seq (If (alignment_test parts) (Seq a (Seq b (Seq c
(Seq (chunk ci cn 32 (wide_block parts)) (chunk ci cn 8 (word_block parts)))))) panLang.Skip)
(scan_suffix ci cn parts)).
Lemma cmp_program_shape:cmp_program=function_body guestFn_memeq. Proof. reflexivity. Qed.
Fixpoint break_free (p:prog 64):bool:=match p with
| Seq a b | If _ a b=>break_free a && break_free b
| Assign Local _ _ | panLang.Return _ | panLang.Skip=>true | _=>false end.
Lemma break_free_sound {F} p:break_free p=true -> forall (s t:state 64 F),evaluate(p,s)<>(Some panSem.Break,t).
Proof.
induction p;cbn [break_free];intros C st final E;try discriminate C;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
all:try solve [discriminate E].
- destruct v;try discriminate C;destruct (eval st _) in E;try discriminate E;destruct (is_valid_value _ _ _ _) in E;discriminate E.
- rewrite fix_clock_evaluate in E;apply Bool.andb_true_iff in C as [A B].
destruct (evaluate(p1,st)) as [[r|] u] eqn:R in E;[injection E as -> ->;exact(IHp1 A _ _ R)|exact(IHp2 B _ _ E)].
- apply Bool.andb_true_iff in C as [A B];destruct (eval st _) as [[[w]|fs|nm fs]|] in E;try discriminate E;destruct (negb _) in E;[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
- destruct (eval st _) in E;try discriminate E;destruct (_<=?_) in E;discriminate E.
Qed.
Definition comparison_chunk d body:=counter_effect ci body=Some d /\ counter_effect cn body=Some 0 /\ source_cost body=Some 0 /\ break_free body=true.
Lemma comparison_segment {F} x size d full body:x<=size -> 0<d -> size+d<dimword 64 -> (full=false -> d=1) -> comparison_chunk d body ->
@segment F ci cn size x (While(chunk_guard ci cn d full) body) (chunk_count x size d) (chunk_end x size d).
Proof.
intros Le D Fit Unit (I & N & Free & B) s Cur;apply (chunk_scan_until_exit ci cn body d full size D Fit Unit I N Free (break_free_sound _ B) x s Le Cur).
Qed.
Lemma compare_constant {F} size x p:counter_effect ci p=Some 0 -> counter_effect cn p=Some 0 -> source_cost p=Some 0 ->
@segment F ci cn size x p 0 x.
Proof.
intros I N Z s [Ix Len];pose proof(counter_effect_sound _ _ _ I s _ Ix) as J;pose proof(counter_effect_sound _ _ _ N s _ Len) as L;
pose proof(source_cost_sound _ _ Z s) as K;destruct (evaluate(p,s)) as [res u];split;[exact K|intros ->;cbn [effect_post] in J,L;rewrite (proj1 WORD_ADD_0) in J,L;split;assumption].
Qed.
Definition cmp_parts:=fst cmp_shape.
Definition cmp20:=fst(fst(snd cmp_shape)).
Definition cmp32:=snd(fst(snd cmp_shape)).
Definition cmp52:=snd(snd cmp_shape).
Lemma comparison_checks:comparison_chunk 32 (wide_block cmp_parts) /\ comparison_chunk 8 (word_block cmp_parts) /\
comparison_chunk 8 (byte_block cmp_parts) /\ comparison_chunk 1 (last_byte cmp_parts).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma memeq_length_ticks {F} (s:state 64 F) size:has_word s cn (n2w size) -> size+32<dimword 64 ->
clock s<=size/8+size mod 8+clock(snd(evaluate(function_body guestFn_memeq,s))).
Proof.
intros Nw Fit;rewrite <-scan_cost_exact.
destruct comparison_checks as (Wide & Word & Byte & Last).
set (y:=chunk_end 0 size 32);set (z:=chunk_end y size 8).
assert (Y:y<=size) by (apply chunk_end_le;lia).
assert (Z:z<=size) by (apply chunk_end_le;lia).
assert (Suffix:forall x,x<=size -> @segment F ci cn size x (scan_suffix ci cn cmp_parts) (suffix_cost x size) size).
{ intros x Le;unfold scan_suffix,suffix_cost,chunk;eapply join_segment;[apply comparison_segment;[assumption|lia|lia|discriminate|exact Byte]|].
rewrite <- (N.add_0_r (chunk_count (chunk_end x size 8) size 1)) at 1;eapply join_segment.
- apply comparison_segment;[apply chunk_end_le|..];lia || assumption.
- intros st C;rewrite evaluate_eqn;cbn [evaluate_body];destruct (eval _ _);[destruct (_<=?_)|];cbn [clock empty_locals set_locals];split;[lia|discriminate|lia|discriminate|lia|discriminate]. }
set (blocks:=Seq (chunk ci cn 32 (wide_block cmp_parts)) (chunk ci cn 8 (word_block cmp_parts))).
assert (Aligned:@segment F ci cn size 0 blocks (chunk_count 0 size 32+chunk_count y size 8) z).
{ unfold blocks,chunk;eapply join_segment;apply comparison_segment;try assumption;lia || discriminate. }
set (pre:=Seq cmp20 (Seq cmp32 (Seq cmp52 blocks))).
assert (Prefix:@segment F ci cn size 0 pre (chunk_count 0 size 32+chunk_count y size 8) z).
{ unfold pre;do 3 (apply (join_segment ci cn size 0 _ 0 0);[apply compare_constant;reflexivity|]);exact Aligned. }
set (main:=Seq (If (alignment_test cmp_parts) pre panLang.Skip) (scan_suffix ci cn cmp_parts)).
assert (Checked:@segment F ci cn size 0 main (scan_cost size) size).
{ unfold main,scan_cost;fold y z;apply branch_segment.
- eapply join_segment;[exact Prefix|apply Suffix,Z].
- intro st;intro Cur;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);exact(Suffix 0 (N.le_0_l _) st Cur). }
change (clock s<=scan_cost size+clock(snd(evaluate(Dec ci One (Const(n2w 0)) main,s)))).
rewrite evaluate_eqn;cbn [evaluate_body eval];destruct (bool_decide _);[|cbn [snd];lia].
set (entry:=set_locals _ s);assert (C:cursor entry ci cn 0 size).
{ unfold cursor,entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact Nw]. }
specialize (Checked entry C);destruct (evaluate(main,entry)) as [r t];exact(proj1 Checked).
Qed.
End Qbum.

Module QaUe.
Import Base.
Import words.
Import panSem.
Import QT QU Qbum Qq1 QaF QaO.
Import Ast.
Open Scope N_scope.
Definition compare_length_price size :=
match loop_prices statement_steps (function_body guestFn_memeq) with
| Some(base,rate)=>Some(base+rate*(size/8+size mod 8))
| None=>None end.
Lemma compare_length_bound {F} (s:state 64 F) size price k :
compare_length_price size=Some price -> has_word s cn (n2w size) ->
size+32<dimword 64 -> source_work statement_steps (function_body guestFn_memeq) s=Some k -> k<=price.
Proof.
unfold compare_length_price;destruct (loop_prices _ _) as [[base rate]|] eqn:Quote;[|discriminate].
intros [= <-] N Fit Work;pose proof (reflected_loop_work _ _ _ _ s k Quote Work) as Bound.
pose proof (memeq_length_ticks s size N Fit);nia.
Qed.
End QaUe.

Module QbJz.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qjt.
Open Scope N_scope.

Import QU.

Import QdQ.

Import QT.
Import string.
Import Ast.
Import Qbum QaUe QaF Qq1 QaO QgT.
Import panProps.
Definition comparison_site:=match function_body guestFn_htab_del with
| Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ q))))=>q
| _=>panLang.Skip end.
Definition comparison_tail:=match comparison_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition comparison_args:=match comparison_site with DecCall _ _ _ es _=>es|_=>[] end.
Definition compare_and_repair_price size:=
match compare_length_price size,loop_prices statement_steps comparison_tail with
| Some c,Some(b,0)=>Some(statement_steps comparison_site+(c+b))
| _,_=>None end.
Definition comparison_code {F} (s:state 64 F):=FLOOKUP (code s) (strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One)).
Lemma deletion_comparison_work {F} (s:state 64 F) size price k :
comparison_code s -> has_word s (strlit "klen") (n2w size) -> size+32<dimword 64 ->
compare_and_repair_price size=Some price -> source_work statement_steps comparison_site s=Some k -> k<=price.
Proof.
intros Fn Len Fit;unfold compare_and_repair_price.
destruct (compare_length_price size) as [cp|] eqn:CP;[|discriminate].
destruct (loop_prices statement_steps comparison_tail) as [[base rate]|] eqn:Q;[|discriminate].
destruct rate;[|discriminate];intros [= <-] W.
change comparison_site with (DecCall (strlit "eq") One (strlit "memeq") comparison_args comparison_tail) in W.
change (statement_steps comparison_site) with (statement_steps (DecCall (strlit "eq") One (strlit "memeq") comparison_args comparison_tail)).
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A in W;[|injection W as <-;change (statement_steps comparison_site<=statement_steps comparison_site+(cp+base));lia].
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in W;[|injection W as <-;change (statement_steps comparison_site<=statement_steps comparison_site+(cp+base));lia].
unfold lookup_code in L;unfold comparison_code in Fn;rewrite Fn in L.
cbv beta iota zeta delta [comparison_args comparison_site function_body guestFn_htab_del body] in A.
cbn [extra.OPT_MMAP] in A.
repeat match type of A with context [eval s ?e] => first [change (eval s e) with (FLOOKUP(locals s)(strlit "klen")) in A;rewrite Len in A
| destruct (eval s e) eqn:? in A;try discriminate A] end.
injection A as <-;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
destruct (clock s=?0) in W;[injection W as <-;change (statement_steps comparison_site<=statement_steps comparison_site+(cp+base));lia|].
lazymatch type of W with context [evaluate(?p,?st)]=>set (entry:=st) in *;destruct (evaluate(p,entry)) as [res u] eqn:Run in W end.
lazymatch type of W with context [source_work _ ?p entry]=>change p with (function_body guestFn_memeq) in W end.
destruct (source_work_total statement_steps (function_body guestFn_memeq) entry) as [h H];rewrite H in W.
assert (Arg:has_word entry cn (n2w size)) by reflexivity.
pose proof (compare_length_bound entry size cp h CP Arg Fit H) as Bound.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;change (statement_steps comparison_site+(h+0)<=statement_steps comparison_site+(cp+base));lia].
destruct (_ && _)%bool in W;[|injection W as <-;change (statement_steps comparison_site+(h+0)<=statement_steps comparison_site+(cp+base));lia].
lazymatch type of W with context [source_work _ comparison_tail ?st]=>destruct (source_work_total statement_steps comparison_tail st) as [j J];rewrite J in W;pose proof (reflected_loop_work _ _ _ _ st j Q J) as Tail end.
injection W as <-;change (statement_steps comparison_site+(h+j)<=statement_steps comparison_site+(cp+base));lia.
Qed.
End QbJz.

Module Qa1o.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import Qjt.
Open Scope N_scope.

Import QU.

Import QdQ.

Import QT.
Import string.
Import Ast.
Import Qbum QaUe QaF Qq1 QaO QgT.
Import panProps.
Import QbJz.
Definition field_of_table n:exp 64:=panLang.Load One (increment (strlit "t") (n2w n)).
Definition no_leaf:exp 64:=Cmp Equal (Var Local (strlit "leaf")) (Const(n2w 0)).
Definition leaf_guard:=If no_leaf (panLang.Return (Const(n2w 0))) panLang.Skip.
Definition after_lookup:=Seq leaf_guard (Dec (strlit "keys") One (field_of_table 32) comparison_site).
Definition lookup_site:=DecCall (strlit "leaf") One (strlit "htab_find_leaf") [Var Local (strlit "t");Var Local (strlit "key")] after_lookup.
Lemma deletion_shape:function_body guestFn_htab_del=
Dec (strlit "klen") One (field_of_table 0) (Dec (strlit "stride") One (field_of_table 8) lookup_site).
Proof. reflexivity. Qed.
Lemma after_lookup_work {F} (s:state 64 F) size price k :
comparison_code s -> has_word s (strlit "klen") (n2w size) -> size+32<dimword 64 ->
compare_and_repair_price size=Some price -> source_work statement_steps after_lookup s=Some k -> k<=11+price.
Proof.
intros Fn Len Fit Quote W;rewrite source_work_unfold in W;unfold after_lookup in W;cbn [work_layer] in W.
rewrite (evaluate_eqn leaf_guard) in W;cbn [leaf_guard evaluate_body] in W.
destruct (eval s no_leaf) as [[[w]|fs|nm fs]|] eqn:G in W;cbn [leaf_guard work_layer] in W;rewrite ?G in W;
try (injection W as <-;change (5<=11+price);lia).
destruct (negb _) in W.
- rewrite (evaluate_eqn (panLang.Return _)) in W;cbn [evaluate_body eval] in W;destruct (_<=?_) in W;injection W as <-;change (7<=11+price);lia.
- rewrite (evaluate_eqn panLang.Skip) in W;cbn [evaluate_body] in W.
destruct (eval s (field_of_table 32)) as [v|] eqn:V in W;[destruct (bool_decide _) in W|];try (injection W as <-;change (11<=11+price);lia).
set (entry:=set_var (strlit "keys") v s).
assert (Le:has_word entry (strlit "klen") (n2w size)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct (source_work_total statement_steps comparison_site entry) as [h H].
pose proof (deletion_comparison_work entry size price h Fn Le Fit Quote H) as Bound.
rewrite source_work_unfold in H;fold entry in W.
change (work_layer statement_steps (source_work statement_steps) comparison_site (set_locals (locals s |+ (strlit "keys",v)) s)) with (work_layer statement_steps (source_work statement_steps) comparison_site entry) in W.
rewrite H in W;injection W as <-;change (1+(5+(5+h))<=11+price);lia.
Qed.
Definition lookup_code_binding {F} (s:state 64 F):=FLOOKUP (code s) (strlit "htab_find_leaf")=
Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One)).
Definition lookup_bound_at {F} (s:state 64 F) tab price:=forall ls,
let entry:=set_locals ls (dec_clock s) in
has_word entry (strlit "t") tab -> forall r u h,
evaluate(function_body guestFn_htab_find_leaf,entry)=(r,u) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_find_leaf) entry=Some h -> h<=price.
Lemma deletion_lookup_work {F} (s:state 64 F) tab size price leaf_price r t k :
comparison_code s -> lookup_code_binding s -> has_word s (strlit "t") tab -> has_word s (strlit "klen") (n2w size) ->
size+32<dimword 64 -> compare_and_repair_price size=Some price -> lookup_bound_at s tab leaf_price ->
evaluate(lookup_site,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps lookup_site s=Some k ->
k<=3+(leaf_price+(11+price)).
Proof.
intros Fn Lfn T K Fit Quote Paid E Good W;unfold lookup_site in E,W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
cbn [extra.OPT_MMAP eval] in W,E;rewrite T in W,E;destruct (FLOOKUP (locals s) (strlit "key")) as [key|] eqn:Key;[|injection W as <-;change (3<=3+(leaf_price+(11+price)));lia].
cbn [option.OPTION_BIND Basics.compose] in W,E;unfold lookup_code in W,E;unfold lookup_code_binding in Lfn;rewrite Lfn in W,E.
destruct (_ && _)%bool;[|injection W as <-;change (3<=3+(leaf_price+(11+price)));lia].
destruct (clock s=?0);[injection W as <-;change (3<=3+(leaf_price+(11+price)));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?p,?st)]=>set (entry:=st) in *;destruct (evaluate(p,entry)) as [out mid] eqn:Run end.
assert (Ok:out<>Some TimeOut) by (intro Eq;subst out;injection E as <- _;contradiction).
destruct (source_work_total statement_steps (function_body guestFn_htab_find_leaf) entry) as [h H];rewrite H in W.
lazymatch type of Run with evaluate(_,entry)=_=>unfold entry in Run at 1 end.
lazymatch type of Run with evaluate(_,set_locals ?ls _)=_=>pose proof (Paid ls ltac:(reflexivity) out mid h Run Ok H) as Bound end.
destruct out as [out|];[destruct out|];cbn beta iota in W;try (injection W as <-;change (3+(h+0)<=3+(leaf_price+(11+price)));lia).
destruct (_ && _)%bool in W;[|injection W as <-;change (3+(h+0)<=3+(leaf_price+(11+price)));lia].
lazymatch type of W with context [source_work _ after_lookup ?st]=>set (cont:=st) in W end.
assert (Code:comparison_code cont).
{ unfold comparison_code in *;change (code cont) with (code mid);rewrite (evaluate_code_invariant _ _ _ _ Run);exact Fn. }
assert (Len:has_word cont (strlit "klen") (n2w size)) by (unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct (source_work_total statement_steps after_lookup cont) as [j J];rewrite J in W.
pose proof(after_lookup_work cont size price j Code Len Fit Quote J);injection W as <-;change (3+(h+j)<=3+(leaf_price+(11+price)));lia.
Qed.
Definition deletion_key_price lookup size:=option_map (fun c=>5+(5+(3+(lookup+(11+c))))) (compare_and_repair_price size).
Theorem full_deletion_work {F} (s:state 64 F) tab size lookup price r t k :
comparison_code s -> lookup_code_binding s -> has_word s (strlit "t") tab ->
eval s (field_of_table 0)=Some(ValWord(n2w size)) -> size+32<dimword 64 ->
lookup_bound_at s tab lookup -> deletion_key_price lookup size=Some price ->
evaluate(function_body guestFn_htab_del,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_del) s=Some k -> k<=price.
Proof.
intros Fn Lfn T Size Fit Paid;unfold deletion_key_price;destruct (compare_and_repair_price size) as [c|] eqn:Quote;[|discriminate].
intros [= <-] E Good W;rewrite deletion_shape in W,E;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Size in E,W;cbn [ValWord shape_of] in W,E.
rewrite (proj2 (bool_decide_spec (One=One)) eq_refl) in W,E;cbn iota in W,E.
set (first:=set_var (strlit "klen") (ValWord(n2w size)) s).
change (set_locals (locals s |+ (strlit "klen",ValWord(n2w size))) s) with first in E,W.
lazymatch type of E with context[evaluate(?p,first)]=>destruct (evaluate(p,first)) as [out u] eqn:Run in E end;injection E as -> _.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval first (field_of_table 8)) as [stride|] eqn:V;[|injection W as <-;change (10<=5+(5+(3+(lookup+(11+c)))));lia].
destruct (bool_decide _) eqn:Sh in Run;rewrite Sh in W;[|injection W as <-;change (10<=5+(5+(3+(lookup+(11+c)))));lia].
set (entry:=set_var (strlit "stride") stride first).
change (set_locals (locals first |+ (strlit "stride",stride)) first) with entry in W,Run.
destruct (evaluate(lookup_site,entry)) as [res z] eqn:Site in Run;injection Run as -> _.
assert (Te:has_word entry (strlit "t") tab /\ has_word entry (strlit "klen") (n2w size)).
{ unfold entry,first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact T|reflexivity]. }
destruct (source_work_total statement_steps lookup_site entry) as [h H].
pose proof (deletion_lookup_work entry tab size c lookup r z h Fn Lfn (proj1 Te) (proj2 Te) Fit Quote Paid Site Good H) as Bound.
rewrite source_work_unfold in H;rewrite H in W;injection W as <-;change (5+(5+h)<=5+(5+(3+(lookup+(11+c)))));lia.
Qed.
End Qa1o.

Module QcgN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QN Qft QY QQ QaF QaO QtW Qf4 QfW Qkl Qa1o QbJz QDt QgF.
Open Scope N_scope.
Theorem ordered_deletion_price {F} (s:state 64 F) tab size nodes root live tag price r t k :
mapped s -> has_word s (strlit "t") tab -> size+32<dimword 64 ->
(forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w) ->
(root<>n2w 0 -> ordered_nodes s nodes (n2w size*n2w 8)%w live tag /\ live root) ->
deletion_key_price (lookup_table_price root (size*8)) size=Some price ->
evaluate(function_body guestFn_htab_del,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_del) s=Some k -> k<=price.
Proof.
intros M T Fit H O Calc E Nt W.
apply (full_deletion_work s tab size (lookup_table_price root (size*8)) price r t k);try assumption.
- unfold comparison_code;rewrite (proj1 M);vm_compute;reflexivity.
- unfold lookup_code_binding;rewrite (proj1 M);vm_compute;reflexivity.
- destruct (H 0 (n2w size) ltac:(auto)) as [D V];exact(header_read_at _ _ _ _ T D V).
- intros ls entry Te;apply (lookup_table_at entry tab (n2w size) nodes root live tag (size*8));[exact M|exact Te|exact H|exact O|].
rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.


Import QdG.
End QcgN.

Module QH4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoD QaI Qhz.
Import QGD Qgu.
Import Qdw.
Import Qba.
Definition keeps_count {F} (entry:state 64 F) tab (p:prog 64):=
forall (s t:state 64 F),locals s=locals entry -> evaluate(p,s)=(None,t) ->
locals t=locals entry /\ gas_cell t tab 24=gas_cell s tab 24.
Lemma keep_seq {F} (entry:state 64 F) tab a b :
keeps_count entry tab a -> keeps_count entry tab b -> keeps_count entry tab (Seq a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(a,s)) as [[r|] u] eqn:R;[discriminate E|].
destruct (A _ _ L R) as [Lu Mu];destruct (B _ _ Lu E) as [Lt Mt];split;congruence.
Qed.
Lemma keep_if {F} (entry:state 64 F) tab g a b :
keeps_count entry tab a -> keeps_count entry tab b -> keeps_count entry tab (If g a b).
Proof.
intros A B s t L E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]|xs|nm xs]|];try discriminate E;destruct (negb _) in E;auto.
Qed.




Lemma keep_header {F} (entry:state 64 F) tab off src v :
(tab+n2w 24)%w<>(tab+off)%w -> has_word entry (strlit "t") tab -> has_word entry src v ->
keeps_count entry tab (panLang.Store (increment (strlit "t") off) (Var Local src)).
Proof.
intros D T V s t L E;split;[exact(eq_trans (proj1(store_keeps_bindings _ _ _ _ E)) L)|].
assert (Ts:has_word s (strlit "t") tab) by (unfold has_word;rewrite L;exact T).
assert (Vs:eval s (Var Local src)=Some(ValWord v)) by (cbn [eval];rewrite L;exact V).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Ts) Vs E) as (_ & _ & U);exact (U _ D).
Qed.
End QH4.

Module QuX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoD QaI Qhz.
Import QGD Qgu.
Import Qdw.
Import Qba.
Import QH4.
Import QDt QQ QcG QbB QaF QaO QfG.
Inductive truncate_reached {F} (start:state 64 F):state 64 F -> Prop :=
| truncate_first:truncate_reached start start
| truncate_next s u:truncate_reached start s -> enters_loop truncate_guard s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) -> truncate_reached start u.
Lemma truncate_guard_above {F} (s:state 64 F) tab saved current v :
has_word s (strlit "t") tab -> has_word s (strlit "n") saved ->
memaddrs s (tab+n2w 24)%w -> gas_cell s tab 24=panSem.Word current ->
eval s truncate_guard=Some(ValWord v) -> v<>n2w 0 -> w2n saved<w2n current.
Proof.
intros T N D M G NZ;unfold truncate_guard in G;cbn [eval] in G;rewrite N,(table_count_read _ _ _ T D M) in G.
cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;destruct (N.ltb_spec (w2n saved) (w2n current));[assumption|injection G as <-;contradiction].
Qed.
Lemma truncate_never_continues {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Continue,t).
Proof.
intro E;cbv beta iota zeta delta [truncate_body truncate_loop function_body guestFn_htab_truncate body] in E;do 2 (rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
destruct (eval _ _) in E;try discriminate E;destruct (bool_decide _) in E;try discriminate E;
lazymatch type of E with context [evaluate(?q,?st)]=>destruct (evaluate(q,st)) as [r ?] eqn:R in E end;
injection E as -> _;try clear E;rename R into E).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (extra.OPT_MMAP _ _) in E;try discriminate E;
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] in E;try discriminate E;destruct (_=?_) in E;try discriminate E;rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[r|] z0] in E;try discriminate E;destruct r;try discriminate E;destruct (negb _) in E;discriminate E.
Qed.
Definition truncate_cost excess:=7+(7+5268402250320)*excess.
Definition counted_header {F} (s:state 64 F) tab saved n:=
mapped s /\ has_word s (strlit "t") tab /\ has_word s (strlit "n") saved /\
memaddrs s (tab+n2w 24)%w /\ exists current,gas_cell s tab 24=panSem.Word current /\ n=w2n current-w2n saved.
End QuX.

Module QGW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoD QaI Qhz.
Import QGD Qgu.
Import Qdw.
Import Qba.
Import QH4.
Import QDt QQ QcG QbB QaF QaO QfG.
Import Qmy QgT QuX QtW Qf4 Qxp QIs.




Lemma truncate_entry_work {F} (s:state 64 F) loop_price :
(forall v,eval s (table_arg 8)=Some v ->
Qf4.work_at (set_var (strlit "stride") v s) truncate_loop loop_price) ->
Qf4.work_at s (function_body guestFn_htab_truncate) (5+(1+(loop_price+2))).
Proof.
intros Loop r t k E Good W.
eapply (fine_decl_at (strlit "stride") One (table_arg 8) (Seq truncate_loop (panLang.Return(panLang.Const(n2w 0)))) s t r k (1+(loop_price+2)));[|exact E|exact Good|exact W];intros v V u o h U ok H.
refine ((seq_after_work _ truncate_loop (panLang.Return(panLang.Const(n2w 0))) loop_price 2 (Loop v V) _) o u h U ok H).
intros mid _ res finish j _ _ Cost;rewrite source_work_unfold in Cost;injection Cost as <-;reflexivity.
Qed.
End QGW.

Module QHr.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU QT QN Qft QY QQ QaF QaO QtW Qf4 QfW Qkl Qa1o QbJz QDt QgF.
Open Scope N_scope.
Import QcgN.
Import QIs.
Definition truncate_index_exp:=match truncate_body with Dec _ _ e _=>e|_=>Const(n2w 0) end.
Definition truncate_leaf_exp:=match truncate_body with Dec _ _ _ (Dec _ _ e _)=>e|_=>Const(n2w 0) end.
Definition truncate_delete_call:=match truncate_body with Dec _ _ _ (Dec _ _ _ q)=>q|_=>panLang.Skip end.
Theorem ordered_deletion_pass {F} (s:state 64 F) tab size nodes root live tag price :
mapped s -> has_word s (strlit "t") tab -> size+32<dimword 64 ->
(forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w) ->
(root<>n2w 0 -> ordered_nodes s nodes (n2w size*n2w 8)%w live tag /\ live root) ->
deletion_key_price (lookup_table_price root (size*8)) size=Some price ->
Qf4.work_at s truncate_body (27+price).
Proof.
intros M T Fit H O Calc r t k E Good W.
replace (27+price) with
((1+operand_steps truncate_index_exp)+((1+operand_steps truncate_leaf_exp)+(statement_steps truncate_delete_call+price)))
by (change (7+(10+(10+price))=27+price);lia).
eapply (fine_decl_at (strlit "pos") One truncate_index_exp _ s t r k _);[|exact E|exact Good|exact W].
intros pos _ u o j U ok J;set (first:=set_var (strlit "pos") pos s) in *.
eapply (fine_decl_at (strlit "leaf") One truncate_leaf_exp _ first u o j _);[|exact U|exact ok|exact J].
intros leaf _ v res h V nt K;set (second:=set_var (strlit "leaf") leaf first) in *.
refine ((discard_call_work second (strlit "htab_del") _ price _) res v h V nt K).
intros vs pc ls sh Args Lookup.
assert (Ts:has_word second (strlit "t") tab) by (unfold second,first,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
cbn [extra.OPT_MMAP] in Args;change (eval second (Var Local(strlit "t"))=Some(ValWord tab)) in Ts.
rewrite Ts in Args;cbn [option.OPTION_BIND Basics.compose] in Args.
lazymatch type of Args with context [eval second ?e]=>destruct (eval second e) in Args end;[injection Args as <-|discriminate Args].
assert (Fn:FLOOKUP guest_table (strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;change (code second) with (code s) in Lookup;rewrite (proj1 M),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
intros rr fin total Run GoodRun Work;lazymatch type of Run with evaluate(_,?st)=_=>set (entry:=st) in * end;
eapply (ordered_deletion_price entry tab size nodes root live tag price rr fin total);[exact M|reflexivity|exact Fit|exact H|exact O|exact Calc|exact Run|exact GoodRun|exact Work].
Qed.
Definition ordered_access_table {F} (s:state 64 F) tab size := exists nodes root live tag,
(forall off w,(off,w)=(0,n2w size) \/ (off,w)=(40,nodes) \/ (off,w)=(56,root) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w) /\
(root<>n2w 0 -> ordered_nodes s nodes (n2w size*n2w 8)%w live tag /\ live root).
Corollary bounded_ordered_pass {F} (s:state 64 F) tab size price :
mapped s -> has_word s (strlit "t") tab -> size+32<dimword 64 -> ordered_access_table s tab size ->
deletion_key_price (lookup_table_price (n2w 1) (size*8)) size=Some price ->
Qf4.work_at s truncate_body (27+price).
Proof.
intros M T Fit (nodes & root & live & tag & Fields & Tree) Calc r t k E Good W.
unfold deletion_key_price in Calc;destruct (compare_and_repair_price size) as [c|] eqn:C;[|discriminate].
set (actual:=5+(5+(3+(lookup_table_price root (size*8)+(11+c))))).
assert (A:deletion_key_price (lookup_table_price root (size*8)) size=Some actual) by (unfold deletion_key_price;rewrite C;reflexivity).
pose proof (ordered_deletion_pass s tab size nodes root live tag actual M T Fit Fields Tree A r t k E Good W) as B.
change (Some(5+(5+(3+(lookup_table_price (n2w 1) (size*8)+(11+c)))))=Some price) in Calc;assert (Eq:5+(5+(3+(lookup_table_price (n2w 1) (size*8)+(11+c))))=price) by congruence;rewrite <-Eq;unfold actual in B;unfold lookup_table_price,lookup_loop_price in B|-*;
change (bool_decide((n2w 1:word 64)=n2w 0)) with false in *;destruct (bool_decide(root=n2w 0));unfold leaf_width_price in *;lia.
Qed.
Import QuX QGW.




Import Qmy Qxp.
End QHr.

Module QFh.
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
Import QT QU Qaj Qft Qdw Qba QfW Qkl QaC QaI QY.
Open Scope N_scope.
Import QfY Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Import Qp4 QgY QaT.
Theorem fresh_heap_table_constructor {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ fresh_heap_table t tab len (N.max 2 (w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_range _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & L & M & Cu & Hu & Room & Limit & Tail & End).
change (w2n tab+88<=w2n keys) in Room.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
destruct (op_returns_word _ _ _ _ V) as (stride & ->).
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") raw) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
change (w2n(n2w 2:word 64)) with 2 in Guard.
assert (Result:ret=ValWord tab /\ fresh_heap_table z tab len (N.max 2 (w2n raw))).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (init_fields_result _ _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (init_fields_result before _ tab keys len stride raw);try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
destruct Result as (R & nodes & order & Range & A & B & D & Fd & G).
split;[exact R|exists nodes,order;unfold key_array_fields,gas_cell in *;rewrite <-End;exact (conj Range (conj A (conj B (conj D (conj Fd G)))))].
Qed.
End QFh.

Module QJu.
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
Import QT QU Qaj Qft Qdw Qba QfW Qkl QaC QaI QY.
Open Scope N_scope.
Import QfY Qae Qat QaB QN Qa6 Qdt.
Local Opaque evaluate guest_table.
Import Qad.
Import Qp4 QgY QaT.
Import Parameters SourceSemantics.

Import QZ QQ QHr QFh.
Lemma heap_header_mapped tab :
sourceBase<=w2n tab -> w2n tab<=w2n heap_limit -> w2n tab mod 8=0 ->
forall i,i<88 -> i mod 8=0 -> ordinaryDomain (tab+n2w i)%w.
Proof.
intros Low Hi Al i Bound Ia;change (2701131776<=w2n tab) in Low;change (w2n tab<=2952790016) in Hi.
pose proof (frame_slot_offset tab i ltac:(change (dimword 64) with 18446744073709551616;lia)) as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists ((w2n tab+i-sourceBase)/8);split.
- change ((tab+n2w i)%w=(n2w sourceBase+n2w ((w2n tab+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n (tab+n2w i)%w) at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change ((w2n tab+i-2701131776)/8<3888119741);lia.
Qed.


Import Qji QaF QaO.


Import Qfi Qf4.
End QJu.

Module Qpz.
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
Import QT QU QaI QaT QN QbQ Qa8 QoD Qng QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC Qa8 QaF QaO QtQ Qf4 QIs Qkl Qft Qdt Qaj QY.
Import QgT QdG Qm5 QL6 QtW Qat Qji QQ Qfi QaB.
Import QqM Qcf Qag Qa6 Qba.




Lemma publish_price:normal_quote no_prices publish_leaf=Some 8.
Proof. reflexivity. Qed.


Lemma returned_decl_grade {F} key sh e q (s t:state 64 F) out k :
evaluate(Dec key sh e q,s)=(Some(panSem.Return out),t) -> source_work statement_steps (Dec key sh e q) s=Some k ->
exists v u j,eval s e=Some v /\ evaluate(q,set_var key v s)=(Some(panSem.Return out),u) /\
source_work statement_steps q (set_var key v s)=Some j /\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct (eval s e) as [v|];[|discriminate E];destruct (bool_decide _);[|discriminate E].
set (entry:=set_locals _ s) in *;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps q entry) as (j & J);rewrite J in W.
destruct (evaluate(q,entry)) as [r u] eqn:R;injection E as -> _;injection W as <-.
exists v,u,j;auto.
Qed.
Definition zero_leaf_guard:exp 64:=Cmp Equal (Var Local(strlit "leaf")) (Const(n2w 0)).
Lemma first_insert_exits {F} (s t:state 64 F):evaluate(first_insert_arm,s)<>(None,t).
Proof.
change (evaluate(DecCall (strlit "nl") One (strlit "htab_new_leaf") [Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")] publish_leaf,s)<>(None,t));rewrite evaluate_eqn;cbn [evaluate_body].
destruct (extra.OPT_MMAP _ _);[|discriminate];destruct (lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate].
destruct (clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct (evaluate(b,_)) as [[r|] z];[destruct r|];try discriminate;destruct (_ && _)%bool;[|discriminate].
unfold publish_leaf;rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |- context[evaluate(?p,?st)]=>destruct (evaluate(p,st)) as [[r|] u] end;[discriminate|].
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body eval];destruct (_<=?_);discriminate.
Qed.


Import QUK Qxp Qdj QfW.
Lemma empty_lookup_memory {F} (s t:state 64 F) tab out :
has_word s (strlit "t") tab -> root_known_empty s tab ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return out),t) -> memory t=memory s.
Proof.
intros T Root E;destruct (returned_decl _ _ _ _ _ _ _ E) as (bits & _u & _ & U & ->).
destruct (returned_decl _ _ _ _ _ _ _ U) as (nodes & _v & _ & V & ->).
set (pre:=set_var (strlit "nodes") nodes (set_var (strlit "keybits") bits s)) in *.
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|apply bind_other;[discriminate|exact T]]).
destruct (returned_decl _ _ _ _ _ _ _ V) as (root & z & Read & Body & ->).
pose proof (root_read_zero pre tab root Tp Root Read) as ->.
set (entry:=set_var (strlit "n") (ValWord(n2w 0)) pre) in *.
assert (N:has_word entry (strlit "n") (n2w 0)) by apply bind_same.
change (evaluate(Seq leaf_loop (panLang.Return (Var Local (strlit "n"))),entry)=(Some(panSem.Return out),z)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;assert (Off:evaluate(leaf_loop,entry)=(None,entry)) by exact(skipped_loop _ leaf_body entry (zero_cursor _ N));rewrite fix_clock_evaluate,Off,(evaluate_eqn (panLang.Return _)) in Body.
cbn [evaluate_body eval] in Body;rewrite N in Body;destruct (_<=?_) in Body;[injection Body as _ <-;reflexivity|discriminate Body].
Qed.


Import Qp4 QJu Qad Qae.
Import Parameters.
End Qpz.

Module Qgz.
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
Import QT QU QaI QaT QN QbQ Qa8 QoD Qng QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC Qa8 QaF QaO QtQ Qf4 QIs Qkl Qft Qdt Qaj QY.
Import QgT QdG Qm5 QL6 QtW Qat Qji QQ Qfi QaB.
Import Qcs Qpz QqM Qae QfY QgF Qhm Qba Qaq.
Definition grow_amount name width:exp 64:=Panop Mul [Op Add[Var Local name;Const(n2w 1)];width].
Definition grow_stage key off width tail:=DecCall key One (strlit "alloc") [grow_amount (strlit "ncap") width]
(Seq (copy_call (Var Local key) (table_arg off) (grow_amount (strlit "nodecap") width))
(Seq (write_field off (Var Local key)) tail)).
Definition grow_finish:=Seq (write_field 16 (Panop Mul[table_arg 16;Const(n2w 2)]))
(Seq(write_field 80 (Var Local(strlit "ncap")))(panLang.Return(Const(n2w 0)))).
Definition grow_arrays:=grow_stage (strlit "keys") 32 (Var Local(strlit "stride"))
(grow_stage (strlit "nodes") 40 (Const(n2w 32)) (grow_stage (strlit "order") 48 (Const(n2w 8)) grow_finish)).
Definition grow_double:exp 64:=Panop Mul[Var Local(strlit "nodecap");Const(n2w 2)].
Lemma grow_shape:function_body guestFn_htab_grow=Dec (strlit "nodecap") One (table_arg 80)
(Dec (strlit "ncap") One grow_double (Dec (strlit "stride") One (table_arg 8) grow_arrays)).
Proof. reflexivity. Qed.
Definition trap_price_env f:=if bool_decide(f=strlit "trap_with") then normal_quote no_prices (function_body guestFn_trap_with) else None.
Lemma trap_price_sound {F}:@normal_env F trap_price_env.
Proof.
intros f ps b sh n L Q;unfold trap_price_env in Q;destruct (bool_decide _) eqn:T;[apply bool_decide_spec in T;subst f|discriminate Q].
assert (Fn:FLOOKUP guest_table (strlit "trap_with")=Some([(strlit "code",One)],(function_body guestFn_trap_with,One))) by (vm_compute;reflexivity).
rewrite Fn in L;injection L as _ <- _;exact(normal_quote_sound no_prices empty_prices_sound _ _ Q).
Qed.
Lemma returned_seq_grade {F} p q (s t:state 64 F) ret k :
(forall (a b:state 64 F) v,evaluate(p,a)<>(Some(panSem.Return v),b)) ->
evaluate(Seq p q,s)=(Some(panSem.Return ret),t) -> source_work statement_steps (Seq p q) s=Some k ->
exists u j h,evaluate(p,s)=(None,u) /\ source_work statement_steps p s=Some j /\
evaluate(q,u)=(Some(panSem.Return ret),t) /\ source_work statement_steps q u=Some h /\ k=1+(j+h).
Proof.
intros N E W;destruct (seq_return_after _ _ _ _ _ N E) as (u & A & B).
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite A,<-!source_work_unfold in W.
destruct (source_work_total statement_steps p s) as (j & J);destruct (source_work_total statement_steps q u) as (h & H).
rewrite J,H in W;injection W as <-;exists u,j,h;auto.
Qed.
Definition growth_locals {F} (s:state 64 F) cap stride:=
has_word s (strlit "nodecap") (n2w cap) /\ has_word s (strlit "stride") (n2w stride).
Definition returning_growth_budget {F} cap stride p n:=forall (s t:state 64 F) ret k,
mapped s -> growth_locals s cap stride -> evaluate(p,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps p s=Some k -> k<=n.
Lemma grow_amount_eval {F} (s:state 64 F) width cap step:
has_word s (strlit "nodecap") (n2w cap) -> eval s width=Some(ValWord(n2w step)) ->
eval s (grow_amount (strlit "nodecap") width)=Some(ValWord(n2w((cap+1)*step))).
Proof.
intros C X;unfold grow_amount;cbn [eval extra.OPT_MMAP];rewrite C,X.
change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w step)%w)=Some(ValWord(n2w((cap+1)*step)))).
rewrite (proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Lemma grow_stage_work {F} key off width tail cap stride step budget:
key<>strlit "nodecap" -> key<>strlit "stride" -> operand_steps width=1 ->
(forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w step))) ->
(cap+1)*step+32<dimword 64 -> @returning_growth_budget F cap stride tail budget ->
@returning_growth_budget F cap stride (grow_stage key off width tail) (146+96*copy_units((cap+1)*step)+budget).
Proof.
intros K1 K2 Price Width Small Tail s t ret k M Loc E W.
destruct (returned_bind_grade _ _ _ _ _ _ _ _ _ E W) as (vs & b & ls & rt & val & z & u & j & h & _ & L & Call & J & Run & H & ->).
unfold lookup_code in L;rewrite (proj1 M),alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in * end.
pose proof(normal_quote_sound _ trap_price_sound _ 84 (eq_refl:normal_quote trap_price_env (function_body guestFn_alloc)=Some 84) entry _ _ _ M Call ltac:(discriminate) J) as Alloc.
lazymatch type of Run with evaluate(_,?st)=_=>set (copy_st:=st) in * end.
assert (Cpy:growth_locals copy_st cap stride).
{ destruct Loc as [C S];split;unfold copy_st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence. }
pose proof (mapped_preserved _ _ _ _ Call (M:mapped entry)) as Mz.
destruct (returned_seq_grade _ _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run H) as (v & a & d & Copy & A & Store & D & ->).
pose proof (copy_call_fine copy_st (Var Local key) (table_arg off) (grow_amount (strlit "nodecap") width) ((cap+1)*step)
(proj1 Mz) (grow_amount_eval _ _ _ _ (proj1 Cpy) (Width _ Cpy)) Small _ _ _ Copy ltac:(discriminate) A) as Cost.
destruct (returned_seq_grade _ _ _ _ _ _ (fun st en rv Q=>falls_through_sound (write_field off (Var Local key)) eq_refl st en _ Q) Store D) as (w & c & f & Put & C & End & B & ->).
pose proof (proj1(discard_done _ _ _ _ Copy)) as VL;pose proof (proj1(store_keeps_bindings _ _ _ _ Put)) as WL.
assert (Fin:growth_locals w cap stride) by (unfold growth_locals,has_word in *;rewrite WL,VL;exact Cpy).
pose proof (mapped_preserved _ _ _ _ Copy (Mz:mapped copy_st)) as Mv.
pose proof (Tail _ _ _ _ (mapped_preserved _ _ _ _ Put Mv) Fin End B) as Last.
rewrite source_work_unfold in C;injection C as <-.
change ((1+(1+(3+(operand_steps width+0))+0))+(j+(1+(a+(1+(5+f)))))<=146+96*copy_units((cap+1)*step)+budget).
change (a<=(1+(1+(4+((1+(3+(operand_steps width+0)))+0))))+(38+96*copy_units((cap+1)*step))) in Cost;rewrite Price in *;lia.
Qed.
Definition growth_price cap stride:=471+96*(copy_units((cap+1)*stride)+copy_units((cap+1)*32)+copy_units((cap+1)*8)).
Definition growth_fits cap stride:=forall w,w=stride \/ w=32 \/ w=8 -> (cap+1)*w+32<dimword 64.
Lemma grow_arrays_work {F} cap stride: growth_fits cap stride ->
@returning_growth_budget F cap stride grow_arrays
(146+96*copy_units((cap+1)*stride)+(146+96*copy_units((cap+1)*32)+(146+96*copy_units((cap+1)*8)+19))).
Proof.
intro Fit;unfold grow_arrays.
repeat (apply grow_stage_work;[discriminate|discriminate|reflexivity|intros st C;first [exact(proj2 C)|reflexivity]|apply Fit;auto|]).
intros s t r k M _ E W;exact(normal_quote_sound _ empty_prices_sound _ _ (eq_refl:normal_quote no_prices grow_finish=Some 19) s _ _ _ M E ltac:(discriminate) W).
Qed.
Theorem heap_table_growth_work {F} (s t:state 64 F) tab cap stride ret k :
mapped s -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) -> growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (function_body guestFn_htab_grow) s=Some k -> k<=growth_price cap stride.
Proof.
intros M T Dc Cap Ds Str Fit E W;rewrite grow_shape in E,W.
destruct (returned_decl_grade _ _ _ _ _ _ _ _ E W) as (v & u & a & V & U & A & ->).
rewrite (header_read_at _ _ _ _ T Dc Cap) in V;injection V as <-.
destruct (returned_decl_grade _ _ _ _ _ _ _ _ U A) as (n & z & b & _ & Z & B & ->).
lazymatch type of Z with evaluate(_,?st)=_=>set (st1:=st) in * end.
assert (T1:has_word st1 (strlit "t") tab) by (unfold st1,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl_grade _ _ _ _ _ _ _ _ Z B) as (v & last & c & V & End & C & ->).
rewrite (header_read_at st1 tab 8 _ T1 Ds Str) in V;injection V as <-.
lazymatch type of End with evaluate(_,?st)=_=>set (st2:=st) in * end.
assert (Loc:growth_locals st2 cap stride) by (unfold growth_locals,st2,st1,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
pose proof (grow_arrays_work cap stride Fit st2 last ret c M Loc End C).
change (5+(4+(5+c))<=growth_price cap stride);unfold growth_price;lia.
Qed.
Lemma growth_price_words cap words:growth_price cap (8*words)=471+96*((cap+1)*(words+5)).
Proof.
unfold growth_price,copy_units.
replace ((cap+1)*(8*words)) with (((cap+1)*words)*8) by ring.
replace ((cap+1)*32) with (((cap+1)*4)*8) by ring.
rewrite !N.div_mul,!N.mod_mul by discriminate;lia || nia.
Qed.
End Qgz.

Module QbOj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import Qa1 QU QT Qabm QdG Qgz Qxp Qf4 QaF QQ QN Qhm.
Open Scope N_scope.
Lemma oversized_guard_runs_trap {F} (s:state 64 F) w:
has_word s (strlit "len") w -> 1073741808<w2n w ->
evaluate(length_guard,s)=evaluate(discard "trap_with" [panLang.Const(n2w 8)],s).
Proof.
intros L Big. change length_guard with (If (Cmp Lower (panLang.Const (n2w 1073741808)) (Var Local (strlit "len"))) (discard "trap_with" [panLang.Const (n2w 8)]) panLang.Skip).
rewrite (evaluate_eqn (If _ _ _));cbn [evaluate_body eval];rewrite L;cbn [ValWord word_cmp].
rewrite word_lo_w2n. change (w2n(n2w 1073741808:word 64)) with 1073741808.
apply N.ltb_lt in Big;rewrite Big;reflexivity.
Qed.
Definition oversized_guard_price:=match normal_quote trap_price_env length_guard with Some n=>n|None=>0 end.
Example oversized_guard_checked:normal_quote trap_price_env length_guard=Some oversized_guard_price.
Proof. vm_compute;reflexivity. Qed.
Theorem oversized_suffix_work {F} (s:state 64 F) w:
mapped s -> has_word s (strlit "len") w -> 1073741808<w2n w ->
work_at s (Seq length_guard blob_alloc) (1+(oversized_guard_price+0)).
Proof.
intros M L Big. apply seq_after_work.
- intros r t k;exact(normal_quote_sound _ trap_price_sound _ _ oversized_guard_checked s r t k M).
- intros u E;rewrite(oversized_guard_runs_trap s w L Big) in E.
exact(False_rect _ (trap_stops s u _ (proj1 M) E)).
Qed.
Import list.
Import ffi.
Import GasLimit HostMemory.
Import Parameters SourceSemantics.
Import QlN QbJx QtW QgF Qm5.
Definition blob_length_read:=ShMemLoad OpW Local (strlit "len") (panLang.Const(n2w(inputStart+8))):prog 64.
Definition oversized_blob_price:=2+(1+(statement_steps blob_length_read+(1+oversized_guard_price))).
Theorem oversized_input_blob_work input (s:state 64 HostMemory):
mapped s -> ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input -> sh_memaddrs s=sharedDomain ->
1073741808<guest_input_length input -> work_at s blob oversized_blob_price.
Proof.
intros M Oracle Host Domain Big r t k Run Good Work.
change blob with (Dec (strlit "len") One (panLang.Const(n2w 0))
(Seq blob_length_read (Seq length_guard blob_alloc))) in Run,Work.
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ Run Good Work).
intros v [= <-] u o h E Nt W.
lazymatch type of E with evaluate(_,?st)=_=>set(start:=st) in * end.
refine(seq_after_work start blob_length_read _ (statement_steps blob_length_read) (1+oversized_guard_price) _ _ o u h E Nt W).
- intros res last j;apply(normal_quote_sound no_prices empty_prices_sound);[reflexivity|exact M].
- intros mid R.
assert(D:sh_memaddrs start(n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
unfold blob_length_read in R;rewrite evaluate_eqn in R;cbn [evaluate_body eval lookup_kvar] in R.
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in R;change(sh_mem_load Local (strlit "len") (n2w(inputStart+8)) 0 start=(None,mid)) in R;rewrite Read in R;injection R as <-.
rewrite <- (N.add_0_r oversized_guard_price);eapply oversized_suffix_work;[exact M| |exact Big].
unfold has_word;cbn [set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbOj.

Module QBC.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition first_difference_price size:=option_map (fun price=>11+(4+price)*size) (from_ticks diff_body 8).
Lemma diff_steps_length {F} (s t:state 64 F) size r k:
mapped s -> has_word s (strlit "key_len") (n2w size) -> size<dimword 64 ->
evaluate(function_body guestFn_htab_first_diff,s)=(r,t) -> r<>Some TimeOut ->
source_work statement_steps (function_body guestFn_htab_first_diff) s=Some k -> k<=11+229*size.
Proof.
intros M Len Fit E Ok Work.
replace (11+229*size) with (2+(9+229*size)) by lia.
eapply (fine_decl_at (strlit "i") One (Const(n2w 0)) _ s t r k (9+229*size));[|exact E|exact Ok|exact Work].
intros z Read u o h Run Good H;injection Read as <-.
set (st:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
replace (9+229*size) with (1+((4+229*size)+4)) by lia.
refine ((seq_after_work st (While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])) (4+229*size) 4 _ _) o u h Run Good H).
- intros res fin total Loop Nt W.
set (inv:=fun (p:state 64 F) rem=>mapped p /\ exists i,i<=size /\ rem=size-i /\ cursor p (strlit "i") (strlit "key_len") i size).
eapply (ranked_fine_work statement_steps diff_guard diff_body inv 225);[| |exact Loop|exact Nt|exact W].
+ intros p n v out mid (Map & i & Bound & -> & Cur) Guard Nz Cl Body GoodBody.
assert (Go:i<size).
{ destruct Cur as (I & L);cbn [diff_guard local_arg eval] in Guard;rewrite I,L in Guard;cbn [ValWord word_cmp] in Guard.
rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in Guard by lia;destruct (N.ltb_spec i size);[assumption|injection Guard as <-;contradiction]. }
split.
* intros j J;exact (from_ticks_sound _ 8 _ (eq_refl:from_ticks diff_body 8=Some 225) (terminating_of_mapped _ _ diff_byte_budget) (dec_clock p) _ _ _ Map Body GoodBody J).
* destruct Cur as (I & L).
pose proof (diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) (dec_clock p) _ I) as Inc.
pose proof (diff_effect (F:=F) (strlit "key_len") (fun w=>w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_keep (strlit "key_len") advance_byte eq_refl) (dec_clock p) _ L) as Stable.
rewrite Body in Inc,Stable;destruct out as [out|];[destruct out|];try lia;try contradiction.
exists (size-(i+1));split;[lia|split;[exact(mapped_preserved _ _ _ _ Body Map)|exists (i+1);split;[lia|split;[reflexivity|split;[rewrite <-word_add_n2w;exact Inc|exact Stable]]]]].
+ split;[exact M|exists 0;split;[lia|split;[lia|unfold cursor,st,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto]]].
- intros mid _ res fin val _ _ Ret;rewrite QgT.source_work_unfold in Ret;now injection Ret as <-.
Qed.
Import QqM QanL.
Definition existing_key_address:exp 64:=Op Add[Var Local(strlit "keys");Panop Mul[Var Local(strlit "leaf");Var Local(strlit "stride")]].
Definition first_difference_call tail:=DecCall (strlit "d") One (strlit "htab_first_diff")
[Var Local(strlit "key");existing_key_address;Var Local(strlit "klen")] tail.
End QBC.

Module QaA2.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QfW Qkl QMF Qdw Qba QUK QDt QbB Qm5 QdG Qjt.
Definition before_diff_test:exp 64:=Cmp NotLower (Var Local(strlit "b")) (Var Local(strlit "d")).
Lemma before_diff_eval {F} (s:state 64 F) b d:
has_word s (strlit "b") b -> has_word s (strlit "d") d ->
eval s before_diff_test=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1)).
Proof.
intros B D;cbn [before_diff_test eval];rewrite B,D;cbn [ValWord word_cmp].
change (Some(ValWord(if negb(word_lo b d) then (n2w 1:word 64) else n2w 0))=Some(ValWord(if w2n b<?w2n d then n2w 0 else n2w 1))).
rewrite word_lo_w2n;destruct (w2n b<?w2n d);reflexivity.
Qed.
Lemma insertion_child_step {F} (s t:state 64 F) nodes i d b l h r :
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "d") d ->
valid_field s nodes i 24 b -> (w2n b<w2n d -> valid_field s nodes i 8 l /\ valid_field s nodes i 16 h) ->
evaluate(insert_body,s)=(r,t) -> repeats_loop r=true ->
w2n b<w2n d /\
(t=set_var (strlit "n") (ValWord l) (set_var (strlit "p") (ValWord i) s) \/
t=set_var (strlit "n") (ValWord h) (set_var (strlit "p") (ValWord i) s)).
Proof.
intros B I D (V & Dom) Links E Repeats.
pose proof(node_read s nodes i 24 _ b B I V Dom) as Read.
let literal:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Read;rewrite Read in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set (inner:=st) in *;destruct (evaluate(Seq p q,inner)) as [out z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Bi:has_word inner (strlit "b") b) by apply bind_same.
assert (Di:has_word inner (strlit "d") d) by (apply bind_other;[discriminate|exact D]).
fold before_diff_test in Body;rewrite (before_diff_eval _ _ _ Bi Di) in Body.
destruct (N.ltb_spec (w2n b) (w2n d)) as [Lower|Stop].
all:cbn [ValWord] in Body.
2:{ change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;injection Body as <- <-;discriminate Repeats. }
split;[exact Lower|];destruct (Links Lower) as [(Vl & Dl)(Vh & Dh)].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite ?fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Ii:has_word inner (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
rewrite Ii in Body;destruct (is_valid_value _ _ _ _) in Body;[|injection Body as <- <-;discriminate Repeats].
set (child:=set_var (strlit "p") (ValWord i) inner).
change (set_kvar Local (strlit "p") (ValWord i) inner) with child in Body.
assert (N:has_word child (strlit "nodes") nodes) by (apply bind_other;[discriminate|apply bind_other;[discriminate|exact B]]).
assert (J:has_word child (strlit "n") i) by (apply bind_other;[discriminate|exact Ii]).
rewrite (evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
lazymatch type of Body with context[eval ?st ?g]=>destruct (eval st g) as [[[v]| | ]|] in Body end;try (injection Body as <- <-;discriminate Repeats).
destruct (negb _) in Body.
- left;pose proof(take_child _ _ child z _ r (node_read child nodes i 8 _ l N J Vl Dl) Body Repeats) as ->;apply restore_after_two;discriminate.
- right;pose proof(take_child _ _ child z _ r (node_read child nodes i 16 _ h N J Vh Dh) Body Repeats) as ->;apply restore_after_two;discriminate.
Qed.
Definition insert_width_price width:=4+46*(1+width).
Lemma insertion_body_quote:normal_quote no_prices insert_body=Some 42.
Proof. vm_compute;reflexivity. Qed.
Theorem ordered_insertion_price {F} (s t:state 64 F) nodes bits live tag i d r k :
mapped s -> ordered_nodes s nodes bits live tag -> live i ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "d") d -> has_word s (strlit "n") i ->
w2n d<=w2n bits -> evaluate(insert_loop,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps insert_loop s=Some k ->
k<=4+46*bit_rank d (tag i).
Proof.
intros M Order Live B D I Cut E Good Work.
set (inv:=fun (st:state 64 F) j=>mapped st /\ ordered_nodes st nodes bits live tag /\
has_word st (strlit "nodes") nodes /\ has_word st (strlit "d") d /\
exists x,live x /\ has_word st (strlit "n") x /\ j=bit_rank d (tag x)).
eapply (ranked_fine_work statement_steps (cursor_guard (strlit "n")) insert_body inv 42);
[|unfold inv;split;[exact M|split;[exact Order|split;[exact B|split;[exact D|exists i;auto]]]]|exact E|exact Good|exact Work].
intros st j v res u (Map & O & Nodes & Diff & x & Valid & X & ->) _ _ _ Body Nt;split.
- intros h H;exact(normal_quote_sound _ empty_prices_sound _ _ insertion_body_quote (dec_clock st) res u h Map Body Nt H).
- assert (Next:repeats_loop res=true -> exists m,m<bit_rank d (tag x) /\ inv u m).
{ intro Rep;destruct (O _ Valid) as (Tag & Width & Edges).
destruct (decide(tag x=bits)) as [Eq|Ne].
- exfalso;destruct (insertion_child_step (dec_clock st) u nodes x d (tag x) x x res Nodes X Diff Tag ltac:(rewrite Eq;lia) Body Rep) as (Lt & _);rewrite Eq in Lt;lia.
- destruct (Edges Ne) as (l & h & L & H & VL & VH & LtL & LtH).
destruct (insertion_child_step (dec_clock st) u nodes x d (tag x) l h res Nodes X Diff Tag ltac:(auto) Body Rep) as (Lt & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) (set_var _ _ _)]=>exists (bit_rank d (tag child));split;
[unfold bit_rank;lia|unfold inv;split;[exact Map|split;[exact O|split;
[apply bind_other;[discriminate|apply bind_other;[discriminate|exact Nodes]]|split;
[apply bind_other;[discriminate|apply bind_other;[discriminate|exact Diff]]|exists child;split;[assumption|split;[apply bind_same|reflexivity]]]]]]] end. }
destruct res as [res|];[destruct res|];try (apply Next;reflexivity);unfold bit_rank;lia.
Qed.
Corollary insertion_width_bound {F} (s t:state 64 F) nodes bits live tag i d width r k:
mapped s -> ordered_nodes s nodes bits live tag -> live i -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "d") d -> has_word s (strlit "n") i -> w2n d<=w2n bits -> w2n d<=width ->
evaluate(insert_loop,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps insert_loop s=Some k -> k<=insert_width_price width.
Proof.
intros M O V B D I Cut Size E Nt W;pose proof(ordered_insertion_price _ _ _ _ _ _ _ _ _ _ M O V B D I Cut E Nt W);unfold insert_width_price,bit_rank in *;lia.
Qed.
End QaA2.

Module Qas8.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBC Qyi QbB QaT QdQ.
Definition bit_position:exp 64:=Op Add [Panop Mul [Var Local(strlit "i");Const(n2w 8)];Var Local(strlit "j")].
Lemma bit_position_value {F} (s:state 64 F) i j :
has_word s (strlit "i") (n2w i) -> has_word s (strlit "j") (n2w j) ->
eval s bit_position=Some(ValWord(n2w(i*8+j))).
Proof.
intros I J;cbn [bit_position eval extra.OPT_MMAP];rewrite I,J.
change (Some(ValWord(((n2w i:word 64)*n2w 8)+(n2w j+n2w 0))%w)=Some(ValWord(n2w(i*8+j)))).
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma bit_body_return {F} (s t:state 64 F) i j v:
has_word s (strlit "i") (n2w i) -> has_word s (strlit "j") (n2w j) ->
evaluate(bit_body,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w(i*8+j)).
Proof.
intros I J E;let term:=eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with term in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>destruct (eval s g) as [[[w]| | ]|] in E end;try discriminate E;destruct (negb _) in E.
- rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body] in E;fold bit_position in E;rewrite (bit_position_value _ _ _ I J) in E;destruct (_<=?_) in E;try discriminate E;congruence.
- rewrite (evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct (eval _ _) in E;try discriminate E;destruct (is_valid_value _ _ _ _) in E;discriminate E.
Qed.
Lemma bit_loop_result {F} (s t:state 64 F) i j v:
j<=8 -> has_word s (strlit "i") (n2w i) -> has_word s (strlit "j") (n2w j) ->
evaluate(While bit_guard bit_body,s)=(Some(panSem.Return v),t) -> exists b,b<8 /\ v=ValWord(n2w(i*8+b)).
Proof.
remember (clock s) as fuel;revert s Heqfuel j;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> j Bound I J E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (G:eval s bit_guard=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn [bit_guard local_arg eval];rewrite J;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by (change (dimword 64) with 18446744073709551616;lia).
change (INT_MIN 64) with 9223372036854775808;destruct (N.leb_spec 9223372036854775808 j);[lia|].
change (9223372036854775808<=?8) with false.
destruct (N.ltb_spec j 8), (Z.ltb_spec (Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct (N.ltb_spec j 8) as [Go|];[|discriminate E].
cbn [ValWord] in E;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof (counter_effect_sound (strlit "i") bit_body 0 eq_refl (dec_clock s) _ I) as Keep.
pose proof (counter_effect_sound (strlit "j") bit_body 1 eq_refl (dec_clock s) _ J) as Step.
destruct (evaluate(bit_body,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E;cbn [effect_post] in Keep,Step;try contradiction.
- assert (v0=v) by congruence;subst v0;exists j;split;[exact Go|exact(bit_body_return (dec_clock s) u i j v I J B)].
- pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite (proj1 WORD_ADD_0) in Keep;rewrite word_add_n2w in Step;
exact(IH (clock u) ltac:(lia) u eq_refl (j+1) ltac:(lia) Keep Step E).
Qed.
Lemma diff_body_result {F} (s t:state 64 F) i v :
has_word s (strlit "i") (n2w i) -> evaluate(diff_body,s)=(Some(panSem.Return v),t) ->
exists b,b<8 /\ v=ValWord(n2w(i*8+b)).
Proof.
intros I E;rewrite diff_structure in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (x & final & _ & Run & _).
set (pre:=set_var (strlit "x") x s) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(If branch_guard bit_search panLang.Skip,pre)) as [[r|] u] eqn:B;
[injection Run as -> _|unfold advance_byte in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _) in Run;try discriminate Run;destruct (is_valid_value _ _ _ _) in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;destruct (eval pre branch_guard) as [[[w]| | ]|] in B;try discriminate B.
destruct (negb _) in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct (returned_decl _ _ _ _ _ _ _ B) as (zero & z & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>apply (bit_loop_result st z i 0 v);[lia| | |exact Loop] end;
unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
Lemma no_loop_break {F} g p (s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember (clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|] in E;try discriminate E;destruct (negb _) in E;[|discriminate E].
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct (evaluate(p,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E;
pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl;exact(IH (clock u) ltac:(lia) u eq_refl E).
Qed.
Lemma diff_body_no_break {F} (s t:state 64 F):evaluate(diff_body,s)<>(Some panSem.Break,t).
Proof.
intro E;rewrite diff_structure,evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval _ _) in E;try discriminate E;destruct (bool_decide _) in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [out u] eqn:R in E end.
injection E as -> _;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in R;cbn [evaluate_body] in R.
destruct (eval _ _) as [[[w]| | ]|] in R;try discriminate R;destruct (negb _) in R.
- unfold bit_search in R;rewrite (evaluate_eqn (Dec _ _ _ _)) in R;cbn [evaluate_body eval] in R;destruct (bool_decide _) in R;try discriminate R.
lazymatch type of R with context[evaluate(While ?g ?p,?st)]=>destruct (evaluate(While g p,st)) as [[o|] z] eqn:Loop in R end.
+ injection R as -> _;exact(no_loop_break _ _ _ _ Loop).
+ unfold advance_byte in R;rewrite (evaluate_eqn (Assign _ _ _)) in R;cbn [evaluate_body] in R;destruct (eval _ _) in R;try discriminate R;destruct (is_valid_value _ _ _ _) in R;discriminate R.
- rewrite (evaluate_eqn panLang.Skip) in R;cbn [evaluate_body] in R;unfold advance_byte in R;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct (eval _ _) in R;try discriminate R;destruct (is_valid_value _ _ _ _) in R;discriminate R.
Qed.
Definition diff_scan_result {F} (t:state 64 F) size (r:option(panSem.result 64)):=match r with
| None=>has_word t (strlit "key_len") (n2w size)
| Some(panSem.Return v)=>exists i,i<size*8 /\ v=ValWord(n2w i)
| _=>True end.
Lemma diff_loop_range {F} (s t:state 64 F) size i r :
i<=size -> size<dimword 64 -> cursor s (strlit "i") (strlit "key_len") i size ->
evaluate(While diff_guard diff_body,s)=(r,t) -> diff_scan_result t size r.
Proof.
remember (clock s) as fuel;revert s Heqfuel i;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> i Bound Fit [I L] E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (G:eval s diff_guard=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn [diff_guard local_arg eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite G in E;destruct (N.ltb_spec i size) as [Go|Done].
2:{ injection E as <- <-;exact L. }
cbn [ValWord] in E;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact Logic.I|apply N.eqb_neq in Z].
pose proof (diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) (dec_clock s) _ I) as Inc.
pose proof (diff_effect (F:=F) (strlit "key_len") (fun w=>w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_keep (strlit "key_len") advance_byte eq_refl) (dec_clock s) _ L) as Stable.
destruct (evaluate(diff_body,dec_clock s)) as [[o|] u] eqn:B;[destruct o|];try contradiction;
try solve [injection E as <- <-;exact Logic.I].
- exact(False_ind _ (diff_body_no_break _ _ B)).
- injection E as <- <-;destruct (diff_body_result (dec_clock s) u i _ I B) as (b & Low & V);exists (i*8+b);split;[lia|exact V].
- rewrite word_add_n2w in Inc;pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl.
exact(IH (clock u) ltac:(lia) u eq_refl (i+1) ltac:(lia) Fit (conj Inc Stable) E).
Qed.
Theorem first_difference_result {F} (s t:state 64 F) size ret:
has_word s (strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\ w2n d<=size*8.
Proof.
intros L Fit E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & Body & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (Cur:cursor entry (strlit "i") (strlit "key_len") 0 size) by
(unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (evaluate(Seq(While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct (evaluate(While diff_guard diff_body,entry)) as [[o|] v] eqn:Loop.
- injection Body as -> _;destruct (diff_loop_range entry v size 0 _ ltac:(lia) ltac:(lia) Cur Loop) as (index & Small & ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- pose proof (diff_loop_range entry v size 0 _ ltac:(lia) ltac:(lia) Cur Loop) as Len;change (has_word v (strlit "key_len") (n2w size)) in Len.
rewrite evaluate_eqn in Body;cbn [evaluate_body eval extra.OPT_MMAP] in Body;rewrite Len in Body;change ((Some(panSem.Return (ValWord((n2w size:word 64)*n2w 8)%w)),empty_locals v)=(Some(panSem.Return ret),u)) in Body.
injection Body as <- _;eexists;split;[reflexivity|change (w2n((n2w size:word 64)*n2w 8)%w<=size*8);rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Fit;lia].
Qed.

Import QqM QanL Qba.
Import QkD Qac.
End Qas8.

Module QrC.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBC Qyi QbB QaT QdQ.
Import QaA2 QMF QfW Qba.
Definition table_slot (offset:N):exp 64:=panLang.Load One (Op Add [Var Local(strlit "t");Const(n2w offset)]).
Definition insertion_setup tail:=Dec (strlit "nodes") One (table_slot 40)
(Dec (strlit "p") One (Const(n2w 0)) (Dec (strlit "n") One (table_slot 56) (Seq insert_loop tail))).


Definition walk_entry {F} (s:state 64 F) nodes root:=set_var (strlit "n") (ValWord root)
(set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)).



Import Qas8.
Definition insertion_search_price size:=option_map (fun search=>
8+search+((1+operand_steps (table_slot 40))+(2+((1+operand_steps (table_slot 56))+
(1+insert_width_price (8*size)))))) (first_difference_price size).
End QrC.

Module QcsB.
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
Import QT QU QaI QaT QN QbQ Qa8 QoD Qng QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC Qa8 QaF QaO QtQ Qf4 QIs Qkl Qft Qdt Qaj QY.
Import QgT QdG Qm5 QL6 QtW Qat Qji QQ Qfi QaB.
Import Qcs Qpz QqM Qae QfY QgF Qhm Qba Qaq.
Import Qgz QaC.
Definition publishes_capacity {F} (p:prog 64):=forall (s t:state 64 F) tab next ret,
has_word s (strlit "t") tab -> has_word s (strlit "ncap") next ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> gas_cell t tab 80=panSem.Word next.
Lemma grow_finish_capacity {F}:@publishes_capacity F grow_finish.
Proof.
intros s t tab next ret T N E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Put & Tail).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite L;exact T).
assert (Nu:has_word u (strlit "ncap") next) by (unfold has_word;rewrite L;exact N).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Wrote & Ret).
destruct (stored_word _ _ _ (Var Local(strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Wrote) as (_ & Cell & _).
rewrite (return_zero_state _ _ _ Ret);exact Cell.
Qed.
Lemma grow_stage_capacity {F} key off width q:key<>strlit "t" -> key<>strlit "ncap" ->
@publishes_capacity F q -> @publishes_capacity F (grow_stage key off width q).
Proof.
intros K1 K2 Next s t tab cap ret T N E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & b & ls & rt & val & z & u & _ & _ & _ & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set (st0:=st) in * end.
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Stores).
destruct (discard_done _ _ _ _ Copy) as (Lv & _).
destruct (return_after_store _ _ _ _ _ _ Stores) as (w & Put & Tail).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & _).
apply (Next w u tab cap ret);[| |exact Tail];unfold has_word;rewrite Lw,Lv;unfold st0;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct (decide _);congruence.
Qed.
Lemma array_growth_capacity {F}:@publishes_capacity F grow_arrays.
Proof. unfold grow_arrays;repeat (apply grow_stage_capacity;[discriminate|discriminate|]);apply grow_finish_capacity. Qed.
Theorem doubled_capacity {F} (s t:state 64 F) tab cap ret:
has_word s (strlit "t") tab -> memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros T D C E;rewrite grow_shape in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in Read;injection Read as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & Double & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in Double;rewrite FLOOKUP_UPDATE in Double.
change (Some (ValWord ((n2w cap:word 64)*n2w 2)%w)=Some v) in Double;rewrite word_mul_n2w,N.mul_comm in Double;injection Double as <-.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (stride & last & _ & End & ->).
lazymatch type of End with evaluate(_,?st)=_=>apply (array_growth_capacity st last tab (n2w(2*cap)) ret);[| |exact End] end;
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
End QcsB.

Module Qj2.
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
Import QT QU QaI QaT QN QbQ Qa8 QoD Qng QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC Qa8 QaF QaO QtQ Qf4 QIs Qkl Qft Qdt Qaj QY.
Import QgT QdG Qm5 QL6 QtW Qat Qji QQ Qfi QaB.
Import Qcs Qpz QqM Qae QfY QgF Qhm Qba Qaq.
Import Qgz QaC.
Import QcsB.
Definition free_arm:=match function_body guestFn_htab_new_node with Dec _ _ _ (Seq (If _ a _) _)=>a|_=>panLang.Skip end.
Definition node_finish:=match function_body guestFn_htab_new_node with Dec _ _ _ (Seq _ (Dec _ _ _ (Seq _ q)))=>q|_=>panLang.Skip end.
Definition grow_call:prog 64:=Call (Some(None,None)) (strlit "htab_grow") [Var Local(strlit "t")].
Definition after_free:=Dec (strlit "next") One (table_arg 64) (Seq (If grow_node_test grow_call panLang.Skip) node_finish).
Lemma new_node_shape:function_body guestFn_htab_new_node=Dec (strlit "f") One (table_arg 72) (Seq (If free_node_test free_arm panLang.Skip) after_free).
Proof. reflexivity. Qed.


Lemma skip_first_guard {F} (s t:state 64 F) g a q ret k:
eval s g=Some(ValWord(n2w 0)) -> evaluate(Seq(If g a panLang.Skip) q,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (Seq(If g a panLang.Skip) q) s=Some k ->
exists h,evaluate(q,s)=(Some(panSem.Return ret),t) /\ source_work statement_steps q s=Some h /\ k=3+operand_steps g+h.
Proof.
intros G E W;pose proof (skipped_guard _ _ _ _ _ _ G E) as R.
rewrite source_work_unfold in W;cbn [work_layer] in W;rewrite (evaluate_eqn (If _ _ _)) in W;cbn [evaluate_body] in W;rewrite G in W.
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in W;rewrite (evaluate_eqn panLang.Skip) in W.
cbn [evaluate_body ValWord] in W.
assert (Zero:bool_decide((n2w 0:word 64)=n2w 0)=true) by (apply bool_decide_spec;reflexivity).
rewrite Zero in W;cbn [negb] in W;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps q s) as (h & H);rewrite H in W;injection W as <-.
exists h;split;[exact R|split;[exact H|change (1+((1+operand_steps g+1)+h)=3+operand_steps g+h);lia]].
Qed.
Lemma free_arm_exits {F} (s t:state 64 F):evaluate(free_arm,s)<>(None,t).
Proof.
unfold free_arm;cbn [function_body guestFn_htab_new_node body];do 2 (rewrite (evaluate_eqn (Dec _ _ _ _));cbn [evaluate_body];
destruct (eval _ _);[destruct (bool_decide _)|];try discriminate).
rewrite (evaluate_eqn (Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(?p,?st)]=>destruct (evaluate(p,st)) as [[r|] u] end;[discriminate|].
rewrite (evaluate_eqn (panLang.Return _));cbn [evaluate_body];destruct (eval _ _);try discriminate;destruct (_<=?_);discriminate.
Qed.
End Qj2.

Module QcS.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz QQ QdG Qm5 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition node_header {F} (s:state 64 F) tab free next cap stride:=
forall off w,(off,w)=(72,free) \/ (off,w)=(64,next) \/ (off,w)=(80,n2w cap) \/ (off,w)=(8,n2w stride) ->
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word w.
Definition internal_writes:=match function_body guestFn_htab_new_internal with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma internal_write_price:normal_quote no_prices internal_writes=Some 43.
Proof. reflexivity. Qed.
End QcS.

Module Qpu.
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
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtW Qxp QaB QN QTr QaI Qf4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QgB QBC Qyi QbB QaT QdQ.
Import QaA2 QMF QfW Qba.
Import QrC QcS Qj2 QqM Qm5 QdG Qjt Qgz.
Definition insertion_allocations:=site [nested;nested;nested;nested;right_seq;nested;right_seq;nested;nested;nested;nested;right_seq] (function_body guestFn_htab_set).
Definition insertion_internal:=match insertion_allocations with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition insertion_relink:=match insertion_internal with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition insertion_relink_price:=normal_quote no_prices insertion_relink.
Lemma insertion_relink_checked:insertion_relink_price=Some 93.
Proof. vm_compute;reflexivity. Qed.
End Qpu.

Module QcP.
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
Import QT QU QaI QaT QN QbQ Qa8 QoD Qng QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QlC Qa8 QaF QaO QtQ Qf4 QIs Qkl Qft Qdt Qaj QY.
Import QgT QdG Qm5 QL6 QtW Qat Qji QQ Qfi QaB.
Import Qpz QqM Qcf QJu Qp4.
Import Parameters.








Definition storage_key_copy1:=copy_call (Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)).
Definition storage_key_copy2:=copy_call (Op Add[Var Global(strlit "sk_buf");Const(n2w 20)]) (Var Local(strlit "key")) (Const(n2w 32)).
Definition storage_key_return:prog 64:=panLang.Return(Var Global(strlit "sk_buf")).


Import Qha Qac Qaq.
Lemma global_frame_seq {F} a b: @global_frame F a -> @global_frame F b -> @global_frame F (Seq a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(a,s)) as [[o|] u] eqn:R;[injection E as <- <-;exact(A _ _ _ C R)|].
exact(eq_trans (B _ _ _ (eq_trans (evaluate_code_invariant _ _ _ _ R) C) E) (A _ _ _ C R)).
Qed.
Lemma global_frame_if {F} g a b:@global_frame F a -> @global_frame F b -> @global_frame F (If g a b).
Proof.
intros A B s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;reflexivity];destruct (negb _);[exact(A _ _ _ C E)|exact(B _ _ _ C E)].
Qed.
Lemma global_frame_decl {F} k sh e p: @global_frame F p -> @global_frame F (Dec k sh e p).
Proof.
intros P s t r C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e);[destruct (bool_decide _)|];try solve [injection E as <- <-;reflexivity].
destruct (evaluate(p,_)) as [o u] eqn:R;injection E as <- <-;lazymatch type of R with evaluate(_,?st)=_=>exact(P st u _ C R) end.
Qed.
Lemma memcpy_globals {F}:@global_frame F (function_body guestFn_memcpy).
Proof.
apply global_frame_decl;repeat first [apply global_frame_seq|apply global_frame_if|
apply (@while_preserves_observation F _ globals)|apply elementary_globals;reflexivity].
Qed.
Lemma copy_globals_env {F}:@global_env F (fun f=>bool_decide(f=strlit "memcpy")).
Proof.
intros f Is;apply bool_decide_spec in Is;subst f;intros vs p ls sh L.
unfold lookup_code in L;rewrite (proj2 scan_code_lookup) in L;destruct (_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact memcpy_globals.
Qed.
Lemma storage_key_range {F} (s t:state 64 F) buf ret :
code s=guest_table -> FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) -> w2n buf+52<=dimword 64 ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ unchanged_around_bytes s t (w2n buf) 52.
Proof.
intros C Buf Fit E.
pose proof (globals_check_sound _ copy_globals_env (function_body guestFn_sk_make) eq_refl s t _ C E) as G.
change (evaluate(Seq storage_key_copy1 (Seq storage_key_copy2 storage_key_return),s)=(Some(panSem.Return ret),t)) in E.
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy1 eq_refl) E) as (u & One & Tail).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy2 eq_refl) Tail) as (v & Two & End).
assert (Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ One) C).
assert (Gu:globals u=globals s) by exact (globals_check_sound _ copy_globals_env storage_key_copy1 eq_refl _ _ _ C One).
assert (D:eval u (Op Add[Var Global(strlit "sk_buf");Const(n2w 20)])=Some(ValWord(buf+n2w 20)%w)).
{ apply gas_address_eval;rewrite Gu;exact Buf. }
pose proof (frame_slot_offset buf 20 ltac:(lia)) as Sum.
destruct (copy_call_range s u (Var Global(strlit "sk_buf")) (Var Local(strlit "addr")) (Const(n2w 20)) buf 20 C Buf eq_refl eq_refl ltac:(lia) One) as (_ & M1).
destruct (copy_call_range u v _ _ (Const(n2w 32)) _ 32 Cu D eq_refl eq_refl ltac:(rewrite Sum;lia) Two) as (_ & M2).
unfold storage_key_return in End;rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct (eval _ _) in End;try discriminate End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
split;[exact G|intros a R;change (memory v a=memory s a);rewrite M2 by (rewrite Sum;lia);apply M1;lia].
Qed.
Import Qc0.
End QcP.

Module Qi1.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz QQ QdG Qm5 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq QcP Qha Qa8.
Definition growth_header_post {F} (s t:state 64 F) tab cap field :=
gas_cell t tab field = if field=?80 then panSem.Word(n2w(2*cap)) else gas_cell s tab field.
Definition growth_header_spec {F} field cap stride (q:prog 64):=
forall (s t:state 64 F) tab heap ret,code s=guest_table -> has_word s (strlit "t") tab ->
growth_locals s cap stride -> has_word s (strlit "ncap") (n2w(2*cap)) ->
heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
evaluate(q,s)=(Some(panSem.Return ret),t) -> growth_header_post s t tab cap field.
Lemma growth_amount_named {F} (s:state 64 F) name width n d :
has_word s name (n2w n) -> eval s width=Some(ValWord(n2w d)) ->
eval s (grow_amount name width)=Some(ValWord(n2w((n+1)*d))).
Proof.
intros N D;unfold grow_amount;cbn [eval extra.OPT_MMAP];rewrite N,D.
change (Some(ValWord(((n2w n:word 64)+(n2w 1+n2w 0))*n2w d)%w)=Some(ValWord(n2w((n+1)*d)))).
rewrite (proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.
Definition growth_stage_entry {F} (s:state 64 F) tab heap cap stride:=
code s=guest_table /\ has_word s (strlit "t") tab /\ growth_locals s cap stride /\
has_word s (strlit "ncap") (n2w(2*cap)) /\ heap_ptr_at s heap /\
w2n tab+88<=w2n heap /\ w2n heap<=w2n heap_limit.
Lemma relocation_stage {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ (forall field,field+8<=88 -> field<>off -> gas_cell w tab field=gas_cell s tab field) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small (Code & T & Loc & N & Hp & Below & Limit) E.
destruct (heap_bind_range key _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (Width _ Loc)) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert (U:has_word u (strlit "t") tab /\ growth_locals u cap stride /\ has_word u (strlit "ncap") (n2w(2*cap)) /\ has_word u key heap).
{ destruct Loc as (Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct (decide P) end;congruence. }
destruct U as (Tu & Locu & Nu & Dest).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert (Room:w2n heap+(cap+1)*d<=dimword 64) by (pose proof(w2n_lt next);nia).
destruct (copy_call_range u v (Var Local key) (table_arg off) _ heap ((cap+1)*d) Cu Dest (grow_amount_eval _ _ _ _ (proj1 Locu) (Width _ Locu)) Small Room Copy) as (Lv & Outside).
assert (Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tu).
assert (Dv:has_word v key heap) by (unfold has_word;rewrite Lv;exact Dest).
destruct (return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct (stored_word _ _ _ (Var Local key) _ _ (increment_eval v _ _ (n2w off) Tv) Dv Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert (Tw:has_word w (strlit "t") tab) by (unfold has_word;rewrite Lw;exact Tv).
assert (Locw:growth_locals w cap stride) by (unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert (Nw:has_word w (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lw,Lv;exact Nu).
assert (Hw:heap_ptr_at w next) by (unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert (Cw:code w=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold growth_stage_entry;repeat first [assumption|solve [lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold gas_cell;rewrite Other,Outside,Mu;[reflexivity|left;rewrite frame_slot_offset by (pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply offset_equal in Eq;[lia|change (field<18446744073709551616);lia|change (off<18446744073709551616);lia].
Qed.
Lemma growth_stage_header {F} key off width q cap stride d field :
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> field<>off -> field+8<=88 ->
(forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
@growth_header_spec F field cap stride q -> @growth_header_spec F field cap stride (grow_stage key off width q).
Proof.
intros Kt Ks Kn Kc Off Different Range Width Large Small Rest s t tab heap ret Code T Loc N Hp Below Limit E.
destruct (relocation_stage key off width q cap stride d s t tab heap ret Kt Ks Kn Kc Off Width Large Small
(conj Code (conj T (conj Loc (conj N (conj Hp (conj Below Limit)))))) E)
as (next & w & fin & (Cw & Tw & Locw & Nw & Hw & Low & Lim) & Space & Slot & Keep & End & Result).
pose proof (Rest w fin tab next ret Cw Tw Locw Nw Hw Low Lim End) as Last.
unfold growth_header_post in *;unfold gas_cell in *;rewrite <-Result.
rewrite Last;destruct (field=?80);[reflexivity|apply Keep;assumption].
Qed.
Lemma growth_finish_header {F} cap stride field:field<>16 -> field<88 -> @growth_header_spec F field cap stride grow_finish.
Proof.
intros Diff Range s t tab heap ret _ T _ N _ _ _ E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & First & Tail).
destruct (stored_value _ _ _ _ First) as (v & V).
assert (Word:exists w,v=ValWord w).
{ cbn [eval extra.OPT_MMAP] in V;destruct (eval s (table_arg 16)) as [[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as (w & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) T) V First) as (_ & _ & Other1).
destruct (store_keeps_bindings _ _ _ _ First) as (Lu & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Nu:has_word u (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lu;exact N).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & Put & Ret).
destruct (stored_word _ _ _ (Var Local (strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Put) as (_ & Stored & Other2).
unfold growth_header_post,gas_cell;rewrite (return_zero_state _ _ _ Ret);cbn [memory empty_locals set_locals].
destruct (N.eqb_spec field 80) as [->|D];[exact Stored|rewrite Other2,Other1;[reflexivity| |];intro Eq;apply offset_equal in Eq;try reflexivity;try (change (field<18446744073709551616);lia);lia].
Qed.
Definition allocated_growth_fits cap stride:=forall d,d=stride \/ d=32 \/ d=8 -> (2*cap+1)*d<dimword 64.
Theorem grow_header_result {F} (s t:state 64 F) tab heap cap stride field ret:
(field=0 \/ field=8 \/ field=64 \/ field=72 \/ field=80) ->
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> growth_header_post s t tab cap field.
Proof.
intros Field Code T Hp Low Lim D C Ds S Fits Large E.
assert (Post:@growth_header_spec F field cap stride grow_arrays).
{ unfold grow_arrays;apply (growth_stage_header _ _ _ _ _ _ stride);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros st H;exact(proj2 H)|apply Large;auto|apply Fits;auto|].
apply (growth_stage_header _ _ _ _ _ _ 32);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply (growth_stage_header _ _ _ _ _ _ 8);[discriminate|discriminate|discriminate|discriminate|lia|lia|lia|intros;reflexivity|apply Large;auto|apply Fits;auto|].
apply growth_finish_header;lia. }
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (Post st last tab heap ret);try exact Code;try exact Hp;try assumption end;
unfold growth_locals,has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qi1.

Module Qhf.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz QQ QdG Qm5 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq QcP Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Lemma read_one_scalar {F} (s:state 64 F) a v:eval s (panLang.Load One a)=Some v -> exists x,v=Val x.
Proof.
cbn [eval];destruct (eval s a) as [[[p]| | ]|];try discriminate;cbn [ValWord mem_load mem_load_f];destruct (classical_dec _);destruct (is_wf_shape _ _);intro E;try discriminate E;injection E as <-;eauto.
Qed.
Lemma store_scalar_other {F} (s t:state 64 F) a e addr x:
eval s a=Some(ValWord addr) -> eval s e=Some(Val x) -> evaluate(Store a e,s)=(None,t) ->
forall p,p<>addr -> memory t p=memory s p.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,V in E;cbn [ValWord flatten mem_stores] in E.
unfold mem_store in E;destruct (classical_dec _);[injection E as <-|discriminate E].
intros p Diff;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct (decide _);congruence.
Qed.
Lemma node_finish_keeps {F} (s t:state 64 F) tab ret field :
field<64 ->
has_word s (strlit "t") tab -> evaluate(node_finish,s)=(Some(panSem.Return ret),t) -> gas_cell t tab field=gas_cell s tab field.
Proof.
intros Below T E;destruct (returned_decl _ _ _ _ _ _ _ E) as (n & u & Read & Run & ->).
destruct (read_one_scalar _ _ _ Read) as (x & ->).
set (st:=set_var (strlit "n") (Val x) s) in *.
assert (T1:has_word st (strlit "t") tab) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Put & End).
destruct (stored_value _ _ _ _ Put) as (value & V).
destruct (QgY.op_returns_word _ _ _ _ V) as (w & ->).
pose proof (store_scalar_other _ _ _ _ _ _ (increment_eval _ _ _ (n2w 64) T1) V Put) as O.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct (eval _ _) in End;try discriminate End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
apply (O (tab+n2w field)%w);intro Eq;apply offset_equal in Eq;[lia|change (field<18446744073709551616);lia|reflexivity].
Qed.
Lemma node_finish_length {F} (s t:state 64 F) tab ret :
has_word s (strlit "t") tab -> evaluate(node_finish,s)=(Some(panSem.Return ret),t) -> gas_cell t tab 0=gas_cell s tab 0.
Proof. apply (node_finish_keeps s t tab ret 0);reflexivity. Qed.
Lemma free_arm_length {F} (s t:state 64 F) tab ret :
has_word s (strlit "t") tab -> evaluate(free_arm,s)=(Some(panSem.Return ret),t) -> gas_cell t tab 0=gas_cell s tab 0.
Proof.
intros T E;destruct (returned_decl _ _ _ _ _ _ _ E) as (nodes & u & _ & Run & ->).
destruct (returned_decl _ _ _ _ _ _ _ Run) as (nf & v & Read & Writes & ->).
destruct (read_one_scalar _ _ _ Read) as (x & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set (start:=st) in * end.
assert (T0:has_word start (strlit "t") tab) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert (N:eval start (Var Local(strlit "nf"))=Some(Val x)) by (unfold start;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
pose proof (store_scalar_other _ _ _ _ _ _ (increment_eval _ _ _ (n2w 72) T0) N Put) as O.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct (eval _ _) in End;try discriminate End;destruct (_<=?_) in End;[injection End as _ <-|discriminate End].
apply (O (tab+n2w 0)%w);intro Eq;apply offset_equal in Eq;try reflexivity;discriminate.
Qed.
Definition growth_header {F} (s:state 64 F) tab heap cap stride:=
heap_ptr_at s heap /\ memaddrs s (tab+n2w 80)%w /\ gas_cell s tab 80=panSem.Word(n2w cap) /\
memaddrs s (tab+n2w 8)%w /\ gas_cell s tab 8=panSem.Word(n2w stride).
Lemma grow_call_header {F} (s t:state 64 F) tab heap cap stride field:
(field=0 \/ field=8 \/ field=64 \/ field=72 \/ field=80) ->
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> growth_header_post s t tab cap field.
Proof.
intros Field C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_header_result entry u tab heap cap stride field _ Field C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma grow_call_length {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> gas_cell t tab 0=gas_cell s tab 0.
Proof. apply (grow_call_header s t tab heap cap stride 0);auto. Qed.
Theorem allocated_node_length {F} (s t:state 64 F) tab heap cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) -> gas_cell t tab 0=gas_cell s tab 0.
Proof.
intros C T Head Low Lim Fit Large E;rewrite new_node_shape in E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (f & u & _ & Run & ->).
set (st:=set_var (strlit "f") f s) in *.
assert (Ts:has_word st (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Run.
cbn [evaluate_body] in Run;destruct (eval st free_node_test) as [[[w]| | ]|] in Run;try discriminate Run.
destruct (negb _) in Run.
- destruct (evaluate(free_arm,st)) as [[r|] v] eqn:FRun;[injection Run as -> ->;exact(free_arm_length _ _ _ _ Ts FRun)|exact(False_ind _ (free_arm_exits _ _ FRun))].
- rewrite (evaluate_eqn panLang.Skip) in Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (next & v & _ & Tail & ->).
set (pre:=set_var (strlit "next") next st) in *.
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact Ts]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qcs.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (z & Guard & End).
assert (Post:gas_cell z tab 0=gas_cell pre tab 0 /\ has_word z (strlit "t") tab).
{ rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard.
destruct (eval pre grow_node_test) as [[[test]| | ]|] in Guard;try discriminate Guard;destruct (negb _) in Guard.
- split;[exact(grow_call_length pre z tab heap cap stride C Tp Head Low Lim Fit Large Guard)|].
unfold has_word;rewrite (proj1(discard_done _ _ _ _ Guard));exact Tp.
- rewrite evaluate_eqn in Guard;injection Guard as <-;auto. }
destruct Post as (Eq & Tz);exact (eq_trans (node_finish_length _ _ _ _ Tz End) Eq).
Qed.
End Qhf.

Module QjP.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz QQ QdG Qm5 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq QcP Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Lemma finish_unused_header {F} (s t:state 64 F) tab next cap stride ret :
has_word s (strlit "t") tab -> node_header s tab (n2w 0) next cap stride ->
evaluate(node_finish,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ node_header t tab (n2w 0) (next+n2w 1)%w cap stride.
Proof.
intros T Head Run;pose proof (proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct (Head 64 next (or_intror(or_introl eq_refl))) as (Dn & N).
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Writes & ->).
change (eval s (table_arg 64)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn N) in Read;injection Read as <-.
set (pre:=set_var (strlit "n") (ValWord next) s) in *.
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Np:has_word pre (strlit "n") next) by apply bind_same.
destruct (return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 64) Tp) (increment_eval _ _ _ (n2w 1) Np) Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (L & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L,Np in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|intros off w Case];change (memaddrs z (tab+n2w off)%w /\ memory z (tab+n2w off)%w=panSem.Word w).
change (memaddrs z=memaddrs s) in Dom;rewrite Dom.
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:try (split;[exact Dn|exact Slot]).
all:rewrite Other by (intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);apply Head;auto.
Qed.
Definition next_capacity (next:word 64) cap:=if cap<?w2n next then 2*cap else cap.

Lemma prepare_unused_header {F} (s t:state 64 F) tab heap next cap stride :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "next") next ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(If grow_node_test grow_call panLang.Skip,s)=(None,t) ->
has_word t (strlit "t") tab /\ node_header t tab (n2w 0) next (next_capacity next cap) stride.
Proof.
intros Code T N Head Hp Low Lim Small Fit Large Run.
destruct (Head _ _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head _ _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (Test:eval s grow_node_test=Some(ValWord(if cap<?w2n next then n2w 1 else n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at s tab 80 _ T Dc C),N;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,(N.mod_small _ _ Small);reflexivity. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite Test in Run.
unfold next_capacity;destruct (cap<?w2n next).
2:{ change (evaluate(panLang.Skip,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;injection Run as <-;auto. }
change (evaluate(grow_call,s)=(None,t)) in Run.
assert (G:growth_header s tab heap cap stride) by (unfold growth_header;auto).
pose proof (fun field Which=>grow_call_header s t tab heap cap stride field Which Code T G Low Lim Fit Large Run) as Post.
split;[unfold has_word;rewrite (proj1(discard_done _ _ _ _ Run));exact T|].
intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
all:split;[rewrite (proj1(evaluate_invariants _ _ _ _ Run));first [exact Dc|exact Ds|exact (proj1 (Head 72 _ (or_introl eq_refl)))|exact (proj1 (Head 64 _ (or_intror(or_introl eq_refl))))]|].
all:unfold growth_header_post in Post;rewrite Post by auto;try reflexivity;first [exact S|exact (proj2 (Head 72 _ (or_introl eq_refl)))|exact (proj2 (Head 64 _ (or_intror(or_introl eq_refl))))].
Qed.
Theorem unused_allocation_header {F} (s t:state 64 F) tab heap next cap stride ret :
code s=guest_table -> has_word s (strlit "t") tab ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ node_header t tab (n2w 0) (next+n2w 1)%w (next_capacity next cap) stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Run.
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
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qcs.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).
destruct (prepare_unused_header two u tab heap next cap stride Code T2 (bind_same _ _ _) Head Hp Low Lim Small Fit Large Guard) as (Tu & Hu).
exact (finish_unused_header u finish tab next (next_capacity next cap) stride ret Tu Hu End).
Qed.
End QjP.

Module QqK.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz QQ QdG Qm5 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq QcP Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Definition allocation_field f:=f=8 \/ f=64 \/ f=72 \/ f=80.
Definition leaf_header_separation {F} (s:state 64 F) tab idx :=
forall (entry z pre fin:state 64 F) ret,
evaluate(function_body guestFn_htab_new_node,entry)=(Some(panSem.Return (ValWord idx)),z) ->
code entry=code s -> has_word entry (strlit "t") tab -> memaddrs entry=memaddrs s ->
memory entry=memory s -> globals entry=globals s -> pre=set_var (strlit "n") (ValWord idx) (set_locals(locals s) z) ->
evaluate(leaf_after_node,pre)=(Some(panSem.Return ret),fin) ->
forall field,allocation_field field -> gas_cell fin tab field=gas_cell pre tab field.
Lemma allocated_leaf_header {F} (s t:state 64 F) tab heap next cap stride ret :
code s=guest_table -> has_word s (strlit "t") tab ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride -> leaf_header_separation s tab next ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
node_header t tab (n2w 0) (next+n2w 1)%w (next_capacity next cap) stride.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Frame Run.
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & idx & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
destruct (unused_allocation_header entry z tab heap next cap stride idx Code eq_refl Head Hp Low Lim Small Fit Large Node) as (-> & After).
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
intros off val Case;destruct (After off val Case) as (D & V);split.
- change (memaddrs fin (tab+n2w off)%w);rewrite (proj1(evaluate_invariants _ _ _ _ Tail));exact D.
- change (gas_cell fin tab off=panSem.Word val);rewrite (Frame entry z pre fin ret Node eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Tail);[exact V|].
unfold allocation_field;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];auto.
Qed.
End QqK.

Module QaD.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz QQ QdG Qm5 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq QcP Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Definition header_frame {F} (s t:state 64 F) tab :=
locals t=locals s /\ memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Lemma header_frame_store {F} (s t:state 64 F) tab a e addr value :
eval s a=Some(ValWord addr) -> eval s e=Some(Val value) ->
w2n tab+88<=w2n addr ->
evaluate(Store a e,s)=(None,t) -> header_frame s t tab.
Proof.
intros A V Below Run;split;[exact(proj1(store_keeps_bindings _ _ _ _ Run))|split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|]].
intros off Low;unfold gas_cell;apply (store_scalar_other _ _ _ _ _ _ A V Run);intro Eq.
apply (f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by (pose proof(w2n_lt addr);lia);lia.
Qed.
Lemma leaf_node_header_store {F} (s t:state 64 F) tab nodes order idx cap off e value:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n off<32 ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
eval s e=Some(Val value) ->
evaluate(Store (node_field_address (strlit "n") off) e,s)=(None,t) -> header_frame s t tab.
Proof.
intros (Low & Nodes & End) I O B Id V Run.
apply (header_frame_store _ _ _ _ _ _ _ (node_field_eval _ _ _ _ off B Id) V);[|exact Run].
rewrite (bounded_node_field _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact I|exact O].
Qed.
Lemma leaf_order_header_store {F} (s t:state 64 F) tab nodes order idx pos cap:
array_ranges tab nodes order cap -> w2n pos<=cap ->
eval s (table_arg 48)=Some(ValWord order) -> has_word s (strlit "pos") pos ->
has_word s (strlit "n") idx -> evaluate(Store order_address (Var Local(strlit "n")),s)=(None,t) ->
header_frame s t tab.
Proof.
intros (Low & Nodes & End) P O Pos I Run.
apply (header_frame_store _ _ _ _ _ _ _ (order_address_eval _ _ _ O Pos) (I:eval s (Var Local(strlit "n"))=Some(ValWord idx)));[|exact Run].
unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change (w2n(n2w 8:word 64)) with 8.
change (dimword 64) with 18446744073709551616;change (w2n heap_limit) with 2952790016 in End;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma leaf_mark_frame {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
forall off,off<88 -> off<>24 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros Layout Ix Bound T B I K P Dom Old Run off Low Diff;rewrite leaf_mark_shape in Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Mark & Tail).
assert (Bits:eval s key_bit_count=Some(ValWord(bytes*n2w 8)%w)) by (cbn [key_bit_count eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct (leaf_node_header_store s u tab nodes order idx cap (n2w 24) _ _ Layout Ix ltac:(reflexivity) B I Bits Mark) as (L1 & D1 & H1).
assert (Ord:eval u (table_arg 48)=Some(ValWord order)).
{ apply (header_read_at u tab);[unfold has_word;rewrite L1;exact T|rewrite D1;exact Dom|rewrite H1 by reflexivity;exact Old]. }
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Index & Tail2).
destruct (leaf_order_header_store u v tab nodes order idx pos cap Layout Bound Ord
ltac:(unfold has_word;rewrite L1;exact P) ltac:(unfold has_word;rewrite L1;exact I) Index) as (L2 & D2 & H2).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite L2,L1;exact T).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite L2,L1;exact P).
destruct (stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct (eval _ _) in End;try discriminate End;destruct (_<=?_) in End;try discriminate End;injection End as _ <-.
change (memory z (tab+n2w off)%w=gas_cell s tab off);rewrite Other;[change (gas_cell v tab off=gas_cell s tab off);rewrite H2,H1 by exact Low;reflexivity|].
intro Eq;apply offset_equal in Eq;[lia|change (off<18446744073709551616);lia|reflexivity].
Qed.

Definition leaf_table_slot {F} (s:state 64 F) tab off value:=
memaddrs s (tab+n2w off)%w /\ gas_cell s tab off=panSem.Word value.
Lemma leaf_mark_writes_length {F} (s t:state 64 F) tab pos ret :
has_word s (strlit "t") tab -> has_word s (strlit "pos") pos ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) -> leaf_table_slot t tab 24 (pos+n2w 1)%w.
Proof.
intros T P Run;rewrite leaf_mark_shape in Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & First & Tail).
destruct(return_after_store _ _ _ _ _ _ Tail) as (v & Next & Tail2).
destruct(return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
destruct(store_keeps_bindings _ _ _ _ First) as [Lu _];destruct(store_keeps_bindings _ _ _ _ Next) as [Lv _].
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv,Lu;exact T).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite Lv,Lu;exact P).
destruct(stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (Dom & New & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Count)) as Dz.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval _ _) in End;try discriminate End;destruct(_<=?_) in End;try discriminate End;injection End as _ <-.
split;[change (memaddrs z (tab+n2w 24)%w);rewrite Dz;exact Dom|exact New].
Qed.

Theorem leaf_after_copy_result {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (pos+n2w 1)%w /\ forall off,off<88 -> off<>24 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (leaf_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ More) as (v & fin & Read & Writes & ->).
change (eval z (table_arg 24)=Some v) in Read.
assert (CountZ:leaf_table_slot z tab 24 pos).
{ destruct Count as (D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite (header_read_at _ _ _ _ Tz (proj1 CountZ) (proj2 CountZ)) in Read;injection Read as <-.
set (pre:=set_var (strlit "pos") (ValWord pos) z) in *.
assert (P:has_word pre (strlit "pos") pos) by apply bind_same.
assert (Bp:has_word pre (strlit "nodes") nodes) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Bu]).
assert (Ip:has_word pre (strlit "n") idx) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Iu]).
destruct (return_after_store _ _ _ _ _ _ Writes) as (endst & S16 & Mark).
destruct (leaf_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
split.
{ change (leaf_table_slot fin tab 24 (pos+n2w 1)%w).
eapply (leaf_mark_writes_length endst fin tab pos ret);[unfold has_word;rewrite Le;apply bind_other;[discriminate|exact Tz]|unfold has_word;rewrite Le;exact P|exact Mark]. }
intros off Low Diff.
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert (Keep:forall f,f<88 -> f<>24 -> gas_cell fin tab f=gas_cell endst tab f).
{ eapply (leaf_mark_frame endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;
try exact(proj1 OrdE);try exact(proj2 OrdE);unfold has_word;rewrite Le;
first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
change (gas_cell fin tab off=gas_cell s tab off);rewrite Keep,He by assumption;change (gas_cell z tab off=gas_cell s tab off);rewrite Hz,Hu by assumption;reflexivity.
Qed.
End QaD.

Module QlB.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz QQ QdG Qm5 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq QcP Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Definition leaf_array_layout {F} (s:state 64 F) tab (idx:word 64) size stride keys nodes order pos cap:=
array_ranges tab nodes order cap /\ w2n idx<=cap /\ w2n pos<=cap /\
w2n tab+88<=w2n keys /\ w2n keys+w2n idx*stride+size<=w2n nodes /\
size+32<dimword 64 /\
leaf_table_slot s tab 0 (n2w size) /\ leaf_table_slot s tab 8 (n2w stride) /\
leaf_table_slot s tab 32 keys /\ leaf_table_slot s tab 40 nodes /\
leaf_table_slot s tab 24 pos /\ leaf_table_slot s tab 48 order.
Theorem leaf_construction_header_result {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (pos+n2w 1)%w /\ forall off,off+8<=88 -> off<>24 -> gas_cell t tab off=gas_cell s tab off.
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
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct (leaf_after_copy_result u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores) as (New & Frame).
split;[exact New|intros off Fit Diff;pose proof (Frame off ltac:(lia) Diff) as End].
change (gas_cell fin tab off=gas_cell s tab off);rewrite End,Hu by exact Fit;reflexivity.
Qed.
Theorem leaf_construction_header_frame {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall off,off+8<=88 -> off<>24 -> gas_cell t tab off=gas_cell s tab off.
Proof. intros C T I V L E;exact (proj2 (leaf_construction_header_result _ _ _ _ _ _ _ _ _ _ _ _ _ C T I V L E)). Qed.


Lemma leaf_layout_transfer {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap:
memaddrs t=memaddrs s -> (forall off,off<64 -> gas_cell t tab off=gas_cell s tab off) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
leaf_array_layout t tab idx size stride keys nodes order pos cap.
Proof.
intros Dom Keep (Layout & Ix & P & Low & Room & Small & A & B & C & D & E & G).
assert (S:forall off w,off<64 -> leaf_table_slot s tab off w -> leaf_table_slot t tab off w).
{ intros f w Fit [Valid Value];split;[rewrite Dom|rewrite Keep by exact Fit];assumption. }
unfold leaf_array_layout;repeat first [assumption|solve [eapply S;[reflexivity|assumption]]|split].
Qed.
Theorem in_capacity_leaf_separated {F} (s:state 64 F) tab idx size stride keys nodes order pos cap value:
code s=guest_table -> has_word s (strlit "t") tab -> FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
cap<dimword 64 -> node_header s tab (n2w 0) idx cap stride ->
leaf_array_layout s tab idx size stride keys nodes order pos cap -> leaf_header_separation s tab idx.
Proof.
intros Code T V Fit Head Layout entry z pre fin ret Node C Te Dom Mem Gl -> Tail field Field.
assert (H:unused_node_header entry tab idx (n2w cap)).
{ intros off w Case;destruct (Head off w ltac:(destruct Case as [A|[A|A]];auto)) as (D & W).
split;[rewrite Dom|unfold gas_cell in *;rewrite Mem];assumption. }
assert (Ix:w2n idx<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by exact Fit;exact(proj1(proj2 Layout))).
destruct (allocate_unused_node entry z tab idx (n2w cap) _ Te H Ix Node) as (_ & _ & Outside).
set (pre:=set_var (strlit "n") (ValWord idx) (set_locals(locals s) z)) in *.
assert (Post:leaf_array_layout pre tab idx size stride keys nodes order pos cap).
{ apply (leaf_layout_transfer s pre);[change (memaddrs z=memaddrs s);rewrite (proj1(evaluate_invariants _ _ _ _ Node));exact Dom| |exact Layout].
intros off B;change (memory z (tab+n2w off)%w=memory s (tab+n2w off)%w);rewrite Outside,Mem;[reflexivity|].
intro Eq;apply offset_equal in Eq;[lia|change (off<18446744073709551616);lia|reflexivity]. }
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node),C;exact Code).
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
eapply (leaf_construction_header_frame pre fin tab idx size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Post Tail);unfold allocation_field in Field;lia.
Qed.
End QlB.

Module Qsy.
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
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz QQ QdG Qm5 Qft QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq QcP Qha Qa8.
Import Qi1.
Definition relocated_arrays {F} (s:state 64 F) tab keys cap stride:=
exists nodes order,array_ranges tab nodes order (2*cap) /\
w2n tab+88<=w2n keys /\ w2n keys+(2*cap+1)*stride<=w2n nodes /\
gas_cell s tab 32=panSem.Word keys /\ gas_cell s tab 40=panSem.Word nodes /\
gas_cell s tab 48=panSem.Word order.
Lemma relocated_array_stages {F} (s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros Entry Fit Large E;unfold grow_arrays in E.
pose proof Entry as (_ & _ & _ & _ & _ & Low & _).
destruct (relocation_stage (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry E)
as (nodes & w & fin & Ew & KeyRoom & Key & KeepK & Run & Result).
destruct (relocation_stage (strlit "nodes") 40 (Const(n2w 32)) _ cap stride 32 w fin tab nodes ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew Run)
as (order & x & z & Ex & NodeRoom & Node & KeepN & Run2 & Result2).
destruct (relocation_stage (strlit "order") 48 (Const(n2w 8)) _ cap stride 8 x z tab order ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex Run2)
as (stop & y & last & (Cy & Ty & Loy & Ny & Hp & Ly & Limit) & OrderRoom & Ord & KeepO & Run3 & Result3).
assert (Last:forall f,f=24 \/ f=32 \/ f=40 \/ f=48 -> gas_cell t tab f=gas_cell y tab f).
{ intros f Cases;pose proof(growth_finish_header cap stride f ltac:(lia) ltac:(lia) y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3) as H.
unfold growth_header_post,gas_cell in *;rewrite <-Result,<-Result2,<-Result3,H;destruct (N.eqb_spec f 80);[lia|reflexivity]. }
split;[exists nodes,order;split;[unfold array_ranges;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite (Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite (Last 40 ltac:(auto)),KeepO by lia;rewrite (Last 48 ltac:(auto));auto.
- rewrite (Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem grow_relocated_arrays {F} (s t:state 64 F) tab heap cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24.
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
lazymatch type of End with evaluate(_,?st)=_=>apply (relocated_array_stages st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qsy.
