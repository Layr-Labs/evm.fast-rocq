From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0046 ProofBatch0043 ProofBatch0037 ProofBatch0013 ProofBatch0004 ProofBatch0005 ProofBatch0009 ProofBatch0042 ProofBatch0038 ProofBatch0012 ProofBatch0022 ProofBatch0030 ProofBatch0018 ProofBatch0026 ProofBatch0044 ProofBatch0015 ProofBatch0053 ProofBatch0049 ProofBatch0023 ProofBatch0047 ProofBatch0006 ProofBatch0056 ProofBatch0055 ProofBatch0054 ProofBatch0058 ProofBatch0028 ProofBatch0057 ProofBatch0061 ProofBatch0003 ProofBatch0007 ProofBatch0011 ProofBatch0001 ProofBatch0051 ProofBatch0024 ProofBatch0036 ProofBatch0027 ProofBatch0045 ProofBatch0033 ProofBatch0019 ProofBatch0020 ProofBatch0016 ProofBatch0041 ProofBatch0035 ProofBatch0039 ProofBatch0060 ProofBatch0052 ProofBatch0034 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.

Module QawF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg QIE Qb0 Qaw.
Import Qd1 QQB QWN.
Import Qsf.
Theorem linked_code_mark_preserves {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->linked_code_cache s tx buf ->mapped s ->has_word s(strlit "k")buf ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
R t /\linked_code_cache t tx buf.
Proof.
intros R Tables (hp & item & Ptr & Slot & Row & Size & Older) M Key Run.
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(linked_transaction_read_mark s t bs pl rows n bo arr tx log builder msg fence first code_row "k" buf item hp Tables Member Slot Ptr Row
ltac:(left;left;rewrite Size;lia) M Key Run)as(Rt & (stop & target & Hp & Span & Addr & Sz & Done) & Keep).
split;[exact Rt|exists stop,target].
pose proof Tables as(h & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
split;[exact Hp|split;[|rewrite Addr,Sz;exact(conj Done(conj Size Older))]].
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
Qed.
End QawF.

Module QO6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qbi QWN Qg6 Q47 QaH.
Import Qsf QawF.
Lemma runtime_tables_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->memory_globals t=memory_globals s ->
memaddrs t=memaddrs s ->be t=be s ->runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Data Dom Byte;pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & Rest).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(runtime_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al (conj (N.le_refl _) Lim) _ _ Dom Byte _).
- unfold heap_ptr_at;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;exact(f_equal(fun pair=>fst pair a)Data).
Qed.
Theorem runtime_get_code_tables {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->linked_code_cache s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
R t /\linked_code_cache t tx buf.
Proof.
intros buf R Tables Cache Lo Floor M Buf Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Bound:w2n buf+64<=w2n heap_limit)by lia.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[eapply runtime_tables_data;eassumption|exact(linked_cache_frame s t _ _ Cache (f_equal snd Data) D B (f_equal fst Data))].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(runtime_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al (conj (N.le_refl _) Lim) _ _ _ _ _).
- unfold heap_ptr_at;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as(Gz & Around);
assert(Rentry:R entry)by(eapply (runtime_msg_state_frame en entry);[reflexivity|exact Re]);
pose proof(runtime_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Rz;
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl));
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia) Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Cz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply (runtime_msg_state_frame z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct(linked_code_mark_preserves u mid bs pl rows n bo arr tx log builder msg fence first buf Ru Cu Mu Key Write)as(Rmid & Cmid).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split;[exact(runtime_tables_data mid t _ _ _ _ _ _ _ _ _ _ _ _ Rmid All D B)|exact(linked_cache_frame mid t _ _ Cmid Gl D B Mem)].
Qed.
End QO6.

Module Qajz.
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
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCd Qpz QcP Qcf QkD Qac.
Import QJo QIM QJu Qp4 QJA Qtl QFh.
Import Parameters.
Import Qfp Qeb QoY QHr.
Import QfW QJk Qra.
Import Qef QJG QnZ QJw QaX.
Import alignment.
Import Qar QKb QaH QiX Qef QB2 QJ4 QgW Qaw Qa2.
Import QHu QBo QCy QiT QKB QKg QJ5 QnZ QJN Qsk QuZ Qh4 QAA Qh7.
Import QMG QMH Qvj QKS.
Import QMY Qcf Qeb.
Import QNb QM2 Qb0 Qlw.
Import QOq QaSB Qa8a Qa92 QjQ Qjq.
Import QlK.
Definition linked_fresh_frontier {F}(s:state 64 F)r:=
exists pos frontier live tag root,0<w2n pos /\linked_row_at s r pos frontier live tag [] root.
Theorem growing_set_preserves_frontier {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let cap:=array_capacity a in let size:=table_bytes r in
reusable_instance_ready s hp r ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier=cap ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)key size ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(truncate_row t hp r /\linked_fresh_frontier t r) \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order) /\linked_fresh_frontier t(relocated_row r hp nodes order).
Proof.
intros a tab cap size (Base & Width & Wide & Min & Ak & An & Ao & End & Rep) Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(linked_ready_from_row s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold pool_balance in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,array_capacity,a;lia).
destruct(resident_linked_set s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)(table_lanes r)cap frontier value key ret Ready (proj1 Nx) AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)
as[Same|(ns & ord & New & ks' & ns' & ord' & stop & KCell & NCell & OCell & Aks & Ans & Aord & Hp & Stop & Top)].
- left;destruct(linked_ready_to_row t r pos frontier Same Bal Nx)as(l & g & rt & Link).
split.
+ split;[exact(conj Base(conj Width(conj Wide(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
+ exists pos,frontier,l,g,rt;exact(conj Pos Link).
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n heap_limit)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite frame_slot_offset by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !frame_slot_offset by(rewrite ?frame_slot_offset by lia;lia);lia).
assert(Bal':pool_balance cnt next [])by(unfold pool_balance;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=array_capacity(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(linked_ready_to_row t q cnt next New Bal' Nx')as(l & g & rt & Link).
pose proof Link as(Lt & _);destruct Lt as(_ & _ & _ & _ & _ & _ & _ & (_ & Ks) & (_ & Ns) & _ & (_ & Os)).
change(gas_cell t tab 32=Word hp)in Ks;change(gas_cell t tab 40=Word ns)in Ns;change(gas_cell t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as <-;rewrite Ns in NCell;injection NCell as <-;rewrite Os in OCell;injection OCell as <-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split;[split|exists cnt,next,l,g,rt;split;[lia|exact Link]]]].
+ split;[exact Base|split;[exact Width|split;[exact Wide|apply(linked_contents t q stop cnt next l g [] rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+ right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.

Theorem growing_set_frontier {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let cap:=array_capacity a in let size:=table_bytes r in
reusable_instance_ready s hp r ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier=cap ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)key size ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order) /\linked_fresh_frontier t(relocated_row r hp nodes order).
Proof.
intros a tab cap size Ready Pos Row Full Heap Align Limit Region Map T V K Run.
destruct(growing_set_preserves_frontier s t hp r pos frontier live tag root key value ret
Ready Pos Row Full Heap Align Limit Region Map T V K Run)as[(Same & _)|Grown].
- left;exact Same.
- right;exact Grown.
Qed.
End Qajz.

Module Qaih.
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
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCd Qpz QcP Qcf QkD Qac.
Import QJo QIM QJu Qp4 QJA Qtl QFh.
Import Parameters.
Import Qfp Qeb QoY QHr.
Import QfW QJk Qra.
Import Qef QJG QnZ QJw QaX.
Import alignment.
Import Qar QKb QaH QiX Qef QB2 QJ4 QgW Qaw Qa2.
Import QHu QBo QCy QiT QKB QKg QJ5 QnZ QJN Qsk QuZ Qh4 QAA Qh7.
Import QMG QMH Qvj QKS.
Import QMY Qcf Qeb.
Import QNb QM2 Qb0 Qlw.
Import Qwo QeN.
Import QlK QNV QMZ QNN Qey Qjq Qbi.
Import Qof.
Import Qajz QbH.
Definition repeat_read_key {F}(s:state 64 F)(hp:word 64)r key:=
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
relative_table_key tab(array_order a)(array_capacity a)key hp size \/
(linked_fresh_frontier s r /\resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key size).

Lemma relocated_read_key {F}(t:state 64 F)stop r keys nodes order key:
let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in
resident_table_query(table_address r)keys(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r) ->
w2n keys<=w2n stop ->truncate_row t stop q ->linked_fresh_frontier t q ->repeat_read_key t stop q key.
Proof.
intros a q (Foot & End & _) Grow ((Base & Width & Str & Min & Ak & An & Ao & Roof & pos & next & live & slots & Lay & Rest) & Shape) Fresh.
right;split;[exact Fresh|];split.
- intros addr Word;destruct(Foot addr Word)as(B & H);split;[lia|exact H].
- split;[change(w2n key+table_bytes r<=w2n stop);lia|].
exact(query_before_arrays t (table_address q) keys nodes order pos (table_bytes q)(table_stride q)(array_capacity(table_arrays_at q))key Lay Foot End).
Qed.
End Qaih.

Module Qak7.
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
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCd Qpz QcP Qcf QkD Qac.
Import QJo QIM QJu Qp4 QJA Qtl QFh.
Import Parameters.
Import Qfp Qeb QoY QHr.
Import QfW QJk Qra.
Import Qef QJG QnZ QJw QaX.
Import alignment.
Import Qar QKb QaH QiX Qef QB2 QJ4 QgW Qaw Qa2.
Import QHu QBo QCy QiT QKB QKg QJ5 QnZ QJN Qsk QuZ Qh4 QAA Qh7.
Import QMG QMH Qvj QKS.
Import QMY Qcf Qeb.
Import QNb QM2 Qb0 Qlw.
Import Qwo QeN.
Import QlK QNV QMZ QNN Qey QbH Qjq Qbi.
Import Qof.
Import Qajz Qaih Qj3.
Theorem relative_set_first_read {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
relative_table_key tab(array_order a)(array_capacity a)key hp size ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order) /\repeat_read_key t stop(relocated_row r hp nodes order)key.
Proof.
intros a tab size (Ready & Shape) Heap Al Lim Relative M T K V Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
destruct(relative_key_query s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(array_capacity a)key size(Qar.table_stride r)Lay0 End0 Al Relative)as(Sep & Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_ & Bound & _);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ left;exact(proj2(empty_linked_set s t hp r value ret Ready Empty M T V Run)). }
set(cap:=array_capacity a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- destruct(growing_set_frontier s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run)as[Same|(ns & ord & stop & Ptr & Align & Grown & Fresh)].
+ left;exact Same.
+ destruct(setter_layout_globals s t hp ret M Heap Al Lim Run)as(_ & h & H & _ & Span).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
right;exists ns,ord,stop;split;[exact Ptr|split;[exact Align|split;[exact Grown|]]].
exact(relocated_read_key t stop r hp ns ord key Q (proj1 Span) Grown Fresh).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(public_nongrowing_set s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p & d & New)].
+ split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n heap_limit)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite frame_slot_offset;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qak7.

Module QdbW.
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
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCd Qpz QcP Qcf QkD Qac.
Import QJo QIM QJu Qp4 QJA Qtl QFh.
Import Parameters.
Import Qfp Qeb QoY QHr.
Import QfW QJk Qra.
Import Qef QJG QnZ QJw QaX.
Import alignment.
Import Qar QKb QaH QiX Qef QJ4 QgW Qaw Qa2 Qcf.
Import QHu QBo QCy QiT QKB QKg QJ5 QnZ QJN Qsk QuZ Qh4 QAA Qh7.
Import QRB QRs QD6 QTK Qpu Qabs QB2 QOC.
Import Q38 Q5L QafQ Qagy Qagz QeN QabQ Qju Qjj Q1P.
Import Qacm Qahx QOq.
Import QcKd Qey.
Theorem region_fresh_split_linked {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qjj.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
disjoint_table_query tab (array_keys a) ns ord cap (table_stride r) key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w((ni+n2w 1)%w)(inserted_live live ni frontier)(inserted_tag tag ni frontier d bits)[](splice_root p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos (Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix) Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_ & NR & OR) & _);change(w2n heap_limit)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite frame_slot_offset by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite frame_slot_offset by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold pool_balance in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> & _)|(J & _)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(fresh_pair_layout s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret (conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt & Ht).
pose proof(linked_pair_insert s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(region_pair_routed_spare s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & Pt & St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite frame_slot_offset by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(fresh_empty_pool t tab ns (ni+n2w 1)%w cap (table_stride r) _ Ht)|split]]].
- unfold pool_balance;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End QdbW.

Module QcMy.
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
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCd Qpz QcP Qcf QkD Qac.
Import QJo QIM QJu Qp4 QJA Qtl QFh.
Import Parameters.
Import Qfp Qeb QoY QHr.
Import QfW QJk Qra.
Import Qef QJG QnZ QJw QaX.
Import alignment.
Import Qar QKb QaH QiX Qef QJ4 QgW Qaw Qa2 Qcf.
Import QHu QBo QCy QiT QKB QKg QJ5 QnZ QJN Qsk QuZ Qh4 QAA Qh7.
Import QRB QRs QD6 QTK Qpu Qabs QB2 QOC.
Import Q38 Q5L QafQ Qagy Qagz QeN QabQ Qju Qjj Q1P.
Import Qahy QafR.
Import QdbW Qey QMZ.
Definition split_query_by_pool (r:table_instance)(slots:list(word 64))(key:word 64):=
let a:=table_arrays_at r in match slots with
| []=>disjoint_table_query(table_address r)(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r)
| _::_=>separated_query(table_address r)(array_order a)(array_capacity a)key(table_bytes r)
end.
Theorem region_nongrowing_split_linked {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qjj.slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
live n ->insertion_parent live tag(recorded_edge s ns)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s ns bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
split_query_by_pool r slots key ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
linked_row_at t r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl(tl slots))(splice_root p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(region_fresh_split_linked s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row (Room eq_refl) Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(recycled_split_linked s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End QcMy.

Module QdbX.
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
Import Parameters.
Import QT QU QN Qat QaF QaO QqM Qj2 Qgz.
Import QQ QdG Qm5 Qft QY Qaj QeN Qad QfY.
Import QZ Qae QaC QaI QaT Qau QaB Qfi Qkl.
Import Qa6 Qba QaZ Qaq QcP Qha Qa8 Qji QgY.
Import QcS Qi1 Qhf QjP Qpu QqK Qdw Qdt QaD.
Import QlB Qsy QgB QR0 Qra Qh7 QT0 QBo QTJ.
Import QfW QhM QVc QCy QUW QW5 Qsk.
Import QW6 QZk QUu QZQ QsL QoY QcE Q2F.
Import QYH QD6 QTK QjW QRB QRs.
Import QXO Q46 QWw Qju Q0t.
Import QrC Qac QMF QGj QRA QUK QabQ Q38 QB2.
Import Q1P Qjj QTs QMZ QAA QafR Q5L Qvj Qar.
Import QaX Q77 QBC QEW Q7N Q52.
Import QIi QkD Qpz QUC QNN QcO QcMy.
Import QNV QHu Qagd.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem region_searched_nongrowing_split {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let ord:=array_order a in
let cap:=array_capacity a in let i:=allocated_leaf frontier slots in let ni:=allocated_branch frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
split_query_by_pool r slots key ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists p,linked_row_at t r(pos+n2w 1)%w(allocated_frontier frontier slots)(inserted_live live ni i)(inserted_tag tag ni i d bits)(tl(tl slots))(splice_root p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(partitioned_keys s ns live tag stored(n2w(size*8)))in Parts;change(shared_key_prefix s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0) by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 ns T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:linked_row_at u r pos frontier live tag slots root).
{ apply(linked_row_memory_frame s u);[exact(f_equal (@memory 64 F)Fr)|exact(f_equal (@memaddrs 64 F)Fr)|exact(f_equal (@be 64 F)Fr)|exact Row]. }
assert(Fu:split_key_facts u ns bits live tag stored n leaf d side)by(change(split_key_facts(state_frame u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(recorded_edge u ns)root d p n)by(change(insertion_parent live tag(recorded_edge(state_frame u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:key_bit u key d=Some side)by(change(key_bit(state_frame u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->key_bit u key q=key_bit u(stored leaf)q)by(change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
pose proof(region_nongrowing_split_linked u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(linked_row_memory_frame fin t);[exact(eq_sym(f_equal (@memory 64 F)Final))|exact(eq_sym(f_equal (@memaddrs 64 F)Final))|exact(eq_sym(f_equal (@be 64 F)Final))|exact Post].
Qed.

Theorem region_nongrowing_comparison {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r) in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
split_query_by_pool r slots key ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->nongrowing_set_result t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
assert(Ru:linked_row_at pre r pos frontier live tag slots root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:has_word pre(strlit "leaf")leaf)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(overwrite_linked_row pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag) Tu Iu Vu Up))as Post.
apply(linked_row_memory_frame fin t);[exact(f_equal (@memory 64 F)Frame)|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
assert(Ru:linked_row_at pre r pos frontier live tag slots root)by(exact(linked_row_memory_frame s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as [[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(region_searched_nongrowing_split pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p & Post).
exists p,d;apply(linked_row_memory_frame fin t);[exact(f_equal (@memory 64 F)Frame)|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|exact Post].
Qed.

Theorem region_public_nongrowing_set {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=table_address r in let size:=table_bytes r in let order:=array_order a in
let cap:=array_capacity a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->linked_row_at s r pos frontier live tag slots root ->allocation_room frontier slots cap ->
split_query_by_pool r slots key ->w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
nongrowing_set_result t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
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
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n frontier) in B;lia).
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
apply(nongrowing_result_frame last);[reflexivity|].
apply(region_nongrowing_comparison st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(linked_row_memory_frame s st0);[exact(f_equal (@memory 64 F)F0)|exact(f_equal (@memaddrs 64 F)F0)|exact(f_equal (@be 64 F)F0)|exact Row].
- exact Room.
- exact Above.
- exact SR.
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
End QdbX.

Module QakH.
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
Import Qad QfY QZ Qae QaC QaI QaT Qau Qaj QaB QN QT Qfi Qkl Qa6 Qba QaZ Qaq Qha Qa8.
Import Qji QgY Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdw Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE.
Import QGo.
Import QCd Qpz QcP Qcf QkD Qac.
Import QJo QIM QJu Qp4 QJA Qtl QFh.
Import Parameters.
Import Qfp Qeb QoY QHr.
Import QfW QJk Qra.
Import Qef QJG QnZ QJw QaX.
Import alignment.
Import Qar QKb QaH QiX Qef QB2 QJ4 QgW Qaw Qa2.
Import QHu QBo QCy QiT QKB QKg QJ5 QnZ QJN Qsk QuZ Qh4 QAA Qh7.
Import QMG QMH Qvj QKS.
Import QMY Qcf Qeb.
Import QNb QM2 Qb0 Qlw.
Import Qwo QeN.
Import QlK QNV QMZ QNN Qey QbH Qjq Qbi.
Import Qof.
Import Qajz QdbX QcMy.
Theorem public_set_preserves_resident_frontier {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
reusable_instance_ready s hp r ->linked_fresh_frontier s r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key size ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(truncate_row t hp r /\linked_fresh_frontier t r) \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\
truncate_row t stop(relocated_row r hp nodes order) /\linked_fresh_frontier t(relocated_row r hp nodes order).
Proof.
intros a tab size Ready (pos & frontier & live & tag & root & Pos & Row) Heap Al Lim Q M T K V Run.
set(cap:=array_capacity a).
destruct(classical_dec(w2n frontier=cap))as[Full|Spare].
- exact(growing_set_preserves_frontier s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier [] cap).
{ intros _;unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct Q as(_ & KeyBound & SeparatedRanges).
destruct(region_public_nongrowing_set s t r pos frontier live tag [] root value key ret Base An Pos Row Room SeparatedRanges ltac:(pose proof(w2n_lt hp);lia) M T V K Width Run)as[Old|(p & d & New)].
+ split.
* split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
* do 5 eexists;exact(conj Pos Old).
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n heap_limit)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite frame_slot_offset;[lia|change(dimword 64)with 18446744073709551616;lia]).
split.
* split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
* do 5 eexists;exact(conj P New).
Qed.

Theorem public_set_resident_frontier {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
reusable_instance_ready s hp r ->linked_fresh_frontier s r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key size ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab size Ready Fresh Ptr Align Limit Region Map T K V Run.
destruct(public_set_preserves_resident_frontier s t hp r key value ret
Ready Fresh Ptr Align Limit Region Map T K V Run)as[(Same & _)|(nodes & order & stop & Next & Aligned & Grown & _)].
- left;exact Same.
- right;exists nodes,order,stop;exact(conj Next(conj Aligned Grown)).
Qed.
End QakH.

Module QaoC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qae Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qa3 Qb8 Qbe QaH QakG QbK QLB Qef QaR Qa2 QaX.
Import QlK Qak5.
Import Qh3 QzD Qs3 Qah2 Qof QacO Qj3 QeN Qey.
Import Qpg.
Import Qkq Qak7 QakH Qaih.
Theorem runtime_read_set_result_with_post {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret (post:word 64->table_instance->Prop):
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
( (truncate_row t hp r /\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
post stop target /\table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(reusable_set_segment s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same & SamePost)|(ns & ord & stop2 & Hp2 & _ & Grown & Post)].
- pose proof(widen_truncate_row t hp stop r (proj1 Span) Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop (proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(runtime_member_after_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready (proj1 New) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a (proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(runtime_relocated_member_after_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready (proj1 Grown) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a (proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.

Theorem runtime_read_set_result {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret (post:word 64->table_instance->Prop):
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
(forall stop,w2n hp<=w2n stop ->post stop r) ->
(truncate_row t hp r \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
post stop target /\table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(runtime_read_set_result_with_post s t bs pl rows n bo arr tx log builder msg fence first
o row r hp key value ret post Tables Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.
End QaoC.

Module Q8c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qae Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qa3 Qb8 Qbe QaH QakG QbK QLB Qef QaR Qa2 QaX.
Import QlK Qak5.
Import Qh3 QzD Qs3 Qah2 Qof QacO Qj3 QeN Qey.
Import Qpg.
Import Qajz Qak7 Qaih QakH QaoC Qb0.
Definition first_read_key hp r key:=let a:=table_arrays_at r in relative_table_key(table_address r)(array_order a)(array_capacity a)key hp(table_bytes r).
Definition heap_read_key {F}(first:bool)(s:state 64 F)hp r key:=
if first then first_read_key hp r key else repeat_read_key s hp r key.
Definition after_read_key {F}(first:bool)(t:state 64 F)stop target key:=
if first then repeat_read_key t stop target key else True.
Theorem runtime_heap_read_set {F}(first:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence firstmsg in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence firstmsg ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
heap_read_key first s hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
after_read_key first t stop target key /\table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence firstmsg /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
apply(runtime_read_set_result s t bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret (fun stop target=>after_read_key first t stop target key) Tables Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After & Align & Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+ exact(relative_set_first_read s t hp r key (Word value) ret R H Al Limit Rel M T K V Run).
+ assert(Cases:truncate_row t hp r \/exists ns ord stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh & Q)].
- exact(public_set_relative_key s t hp r key (Word value)ret R H Al Limit Pos M T K V Run).
- exact(public_set_resident_frontier s t hp r key (Word value)ret (proj1 R) Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns & ord & stop & Hp & Ast & Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.
End Q8c.

Module QciI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdq Qaw Qa3 QY QT QU QZ QaD QQ Qat Qg6 Qac QaH QN Qam Qar QaJ Qad Qbe QaR Qb0 Qae.

Open Scope N_scope.

Import Qh3 QbK Qkq Q8c Qbi Qj3 Qd1.

Import Qgo.

Lemma set_keeps_block_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_block_index s bs ->
heap_ptr_at s hp ->reusable_instance_ready s hp r ->
apart_from owns r ->(forall q,truncate_row s hp q ->leaf_table_slot s bs 72(table_address q) ->apart_from(instance_segments q)r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->linked_block_index t bs.
Proof.
intros owns (h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
(h0 & q & P0 & Slot & Row & Size) Ptr Ready Outside Peers M T K V Run.
unfold heap_ptr_at in H,P0;rewrite Ptr in H,P0;injection H as <-;injection P0 as <-.
pose proof(reusable_set_segment s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(setter_layout_globals s t hp ret M Ptr Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L & N & End).
rewrite(W bs 80 _ L N End (proj1(apart_as_segments _ _)Outside bs 80 O));[exact Cell|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(widen_truncate_row t hp stop q (proj1 Span)).
apply(truncate_row_segments s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base & WidthQ & Stride & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(Peers q Row Slot)b len Seg) C).
Qed.
Theorem transaction_set_keeps_block_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_block_index s bs ->
List.In row tx_rows ->gas_cell s tx(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->linked_block_index t bs.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & r & post & Ef & ((_ & Cell) & _));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
apply(set_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address(old++pre))(map table_address(post++warm))(table_address r) ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End QciI.

Module QMK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdq Qaw Qa3 QY QT QU QZ QaD QQ Qat Qg6 Qac QaH QN Qam Qar QaJ Qad Qbe QaR Qb0 Qae.

Open Scope N_scope.

Import Qgo QciI.

Theorem transaction_read_keeps_block_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_block_index s bs ->
List.In row tx_rows ->mapped s ->has_word s(strlit name)key ->
evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->linked_block_index t bs.
Proof.
intros G C Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(block_index_frame fin t _ Exit).
exact(transaction_set_keeps_block_index en fin bs pl rows n bo arr tx log builder msg fence first row _ key(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(block_index_frame s en _ Entry C) Member SlotE Me T K V Body).
Qed.
End QMK.

Module QLD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdq Qaw Qa3 QY QT QU QZ QaD QQ Qat Qg6 Qac QaH QN Qam Qar QaJ Qad Qbe QaR Qb0 Qae.

Open Scope N_scope.

Import Qh3 QbK Qkq Q8c Qbi Qj3 Qd1.

Definition heap_block_read {F}(s:state 64 F)bs addr:=
exists hp item,heap_ptr_at s hp /\leaf_table_slot s bs 72(table_address item) /\truncate_row s hp item /\table_bytes item=20 /\first_read_key hp item addr.
Lemma heap_block_read_frame {F}(s t:state 64 F)bs addr:state_frame t=state_frame s ->heap_block_read s bs addr ->heap_block_read t bs addr.
Proof.
intros E(hp & item & H & S & Row & Size & Key);exists hp,item;split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|].
split;[change(leaf_table_slot(state_frame t)bs 72(table_address item));now rewrite E|exact(conj(truncate_row_frame s t _ _ E Row)(conj Size Key))].
Qed.
Lemma first_read_widen hp stop r key:w2n hp<=w2n stop ->first_read_key hp r key ->first_read_key stop r key.
Proof. intros G[Below|(Above & A & End)];[now left|right;repeat split;try assumption;lia]. Qed.
Lemma set_keeps_heap_block_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_block_read s bs addr ->
heap_ptr_at s hp ->reusable_instance_ready s hp r ->
apart_from owns r ->(forall q,truncate_row s hp q ->leaf_table_slot s bs 72(table_address q) ->apart_from(instance_segments q)r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->heap_block_read t bs addr.
Proof.
intros owns (h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
(h0 & q & P0 & Slot & Row & Size & Pos) Ptr Ready Outside Peers M T K V Run.
unfold heap_ptr_at in H,P0;rewrite Ptr in H,P0;injection H as <-;injection P0 as <-.
pose proof(reusable_set_segment s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(setter_layout_globals s t hp ret M Ptr Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L & N & End).
rewrite(W bs 80 _ L N End (proj1(apart_as_segments _ _)Outside bs 80 O));[exact Cell|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size(first_read_widen hp stop q addr (proj1 Span)Pos))];apply(widen_truncate_row t hp stop q (proj1 Span)).
apply(truncate_row_segments s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base & WidthQ & Stride & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(Peers q Row Slot)b len Seg) C).
Qed.
Theorem transaction_set_keeps_heap_block_read {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_block_read s bs addr ->
List.In row tx_rows ->gas_cell s tx(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->heap_block_read t bs addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & r & post & Ef & ((_ & Cell) & _));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
apply(set_keeps_heap_block_read s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(gas_cell s bs 72=Word(table_address actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address(old++pre))(map table_address(post++warm))(table_address r) ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End QLD.

Module QKZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdq Qaw Qa3 QY QT QU QZ QaD QQ Qat Qg6 Qac QaH QN Qam Qar QaJ Qad Qbe QaR Qb0 Qae.

Open Scope N_scope.

Import QjZ QLD QgW Q8c QIE.

Theorem heap_block_read_mark {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->heap_block_read s bs key ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t.
Proof.
intros R Tables(hp & item & Ptr & Slot & Row & Size & Pos) M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(runtime_relative_set en fin bs pl rows n bo arr tx log builder msg fence first block_fields account_index_table item hp key (n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables) Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
eapply runtime_msg_state_frame;[exact Exit|exact Rt].
Qed.
Theorem transaction_read_keeps_heap_block {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_block_read s bs key ->
List.In row tx_rows ->mapped s ->has_word s(strlit name)key ->
evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->heap_block_read t bs key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(heap_block_read_frame fin t _ _ Exit).
exact(transaction_set_keeps_heap_block_read en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(heap_block_read_frame s en _ _ Entry C) Member SlotE Me T K V Body).
Qed.
End QKZ.

Module Qake.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg QIE Qb0 Qaw.
Import Q8c Qaih Qajz Qvj.
Lemma repeat_read_frame {F}(s t:state 64 F)hp r key:state_frame t=state_frame s ->repeat_read_key s hp r key ->repeat_read_key t hp r key.
Proof.
intros E[Rel|((pos & frontier & live & tag & root & Pos & Row) & Q)];[now left|right;split;[|exact Q]].
exists pos,frontier,live,tag,root;split;[exact Pos|exact(linked_row_memory_frame s t _ _ _ _ _ _ _ (f_equal (@memory 64 F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)Row)].
Qed.
Theorem heap_transaction_read_mark {F}(initial:bool)(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first row name key item hp:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
R s ->List.In row tx_rows ->leaf_table_slot s tx(record_offset row)(table_address item) ->
heap_ptr_at s hp ->truncate_row s hp item ->
heap_read_key initial s hp item key ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
R t /\ (exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\after_read_key initial t stop target key /\table_address target=table_address item /\table_bytes target=table_bytes item /\truncate_row t stop target) /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:heap_read_key initial en hp item key)by(destruct initial;[exact Rel|exact(repeat_read_frame s en _ _ _ Entry Rel)]).
destruct(runtime_heap_read_set initial en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key (n2w 1)ret
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables) Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Post & Addr & Size & Done & Tables' & Keep).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(repeat_read_frame fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(truncate_row_frame fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(state_frame t)addr=memory(state_frame s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End Qake.

Module QLt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg QIE Qb0 Qaw.
Import Qd1 QQB QWN.
Import Qsf.
Import Qy9.
Import QDC Qake Q8c.
Definition heap_account_read {F}(first:bool)(s:state 64 F)tx key:=
exists hp item,heap_ptr_at s hp /\leaf_table_slot s tx 8(table_address item) /\truncate_row s hp item /\table_bytes item=20 /\heap_read_key first s hp item key.
Lemma heap_account_read_frame {F}first(s t:state 64 F)tx key:state_frame t=state_frame s ->heap_account_read first s tx key ->heap_account_read first t tx key.
Proof.
intros E(hp & item & H & S & R & Size & Pos);exists hp,item;split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|].
split;[change(leaf_table_slot(state_frame t)tx 8(table_address item));now rewrite E|].
split;[exact(truncate_row_frame s t _ _ E R)|split;[exact Size|destruct first;[exact Pos|exact(repeat_read_frame s t _ _ _ E Pos)]]].
Qed.
Theorem heap_account_read_mark {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->heap_account_read initial s tx key ->
mapped s ->has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(if initial then heap_account_read false t tx key else linked_account_reads t tx).
Proof.
intros R Tables(hp & item & H & Slot & Row & Width & Pos) M Key Run.
destruct(heap_transaction_read_mark initial s t bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" key item hp Tables (or_introl eq_refl) Slot H Row
Pos M Key Run)as(Rt & (stop & target & Hp & Span & Post & Addr & Sz & Done) & Keep).
split;[exact Rt|].
assert(SlotT:leaf_table_slot t tx 8(table_address target)).
{
pose proof Tables as(h & old & fresh & warm & P & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.
End QLt.

Module QFD.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qaw Qa3 Qb8 Qbd Qbi QaH Qam Qar QaJ Qad Qbe QaR Qae.

Open Scope N_scope.

Lemma runtime_block_heap_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg [Low End].
destruct(proj1 Gr r I)as((Base & Width & Wide & Rep) & Sep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB & Size & Limit).
assert(P:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
specialize(Sep _ _ b len P Seg);unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.
End QFD.

Module QML.
Import Base.
Import words.
Import panSem.
Import Qaw QY Qa2 QaH QaJ Qar Qad Qbe QaR Qae.

Open Scope N_scope.

Theorem runtime_transaction_field_row {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
exists hp row,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\table_address row=tab /\
represents_block_row s tx spec row /\reusable_instance_ready s hp row /\
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)row.
Proof.
intros Layout Member Field.
pose proof Layout as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
destruct(row_binding_member s tx tx_rows fresh spec Tx Member)
as(pre & row & post & Rows & Binding).
pose proof Binding as((_ & Actual) & _ & _).
rewrite Field in Actual;injection Actual as Address.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
exists hp,row;split;[exact Ptr|split;[exact Hi|split;[now symmetry|]]].
exact(conj Binding(proj1 Group row Found)).
Qed.
End QML.

Module QyN.
Import Base.
Import panSem.
Import QY Qag Qar QaJ Qb0 Qad.

Definition linked_transaction_field {F}(s:state 64 F) tx spec :=
exists hp row,heap_ptr_at s hp /\
gas_cell s tx(record_offset spec)=Word(table_address row) /\truncate_row s hp row.

Lemma linked_transaction_field_data {F}(s t:state 64 F)tx spec:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
linked_transaction_field s tx spec ->linked_transaction_field t tx spec.
Proof.
intros Data Domain Endian (hp & row & Hp & Field & Linked).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Glob.
exists hp,row;split;[unfold heap_ptr_at;now rewrite Glob|].
split;[unfold gas_cell in *;now rewrite Mem|exact(truncate_row_data s t hp row Mem Domain Endian Linked)].
Qed.
End QyN.

Module QRU.
Import Base.
Import words.
Import panSem.
Import Qaw QY Qh3 QZ QaD QbK Qbi QaH QML Qam Qar QaJ Qad QyN QaR Qd1 Qb0.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem old_owned_region_keeps_transaction_fields {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp stop base bytes:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
message_table_regions bs pl rows n bo arr tx log builder fence first base bytes ->
w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->
memory t a=memory s a) ->
(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off) /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
Proof.
intros Tables Ptr Stop Span Owned Before Domain Byte Keep.
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & _ & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(RecordCell:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply Keep;[|right];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact RecordCell|].
intros spec Member (cap & row & H & Slot & Linked).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec (table_address row)Tables Member Slot)as(h & actual & Hp & _ & Address & _ & Actual & Apart).
assert(Eq:actual=row)by(exact(reusable_address_unique s h hp actual row Actual (proj1 Linked) Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(widen_truncate_row t hp stop row Span).
apply(truncate_row_segments s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Low Wide b len Seg)as(_ & _ & Top).
specialize(Apart base bytes b len Owned Seg).
unfold segment_apart in Apart;unfold contained_word in Cell;apply Keep;lia.
Qed.
End QRU.

Module Qgy.
Import Base.
Import words.
Import panSem.
Import QY Qar Qaz QaJ QaR.

Open Scope N_scope.

Definition transaction_fields_after_record {F}(s:state 64 F)tx:Prop:=
forall spec tab,List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
w2n tx+72<=w2n tab.

Lemma transaction_field_floor_frame {F}(s t:state 64 F)tx:
transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
transaction_fields_after_record t tx.
Proof.
intros Ordered Frame spec tab Member Field.
apply(Ordered spec tab Member);now rewrite <-(Frame spec Member).
Qed.

Lemma installed_storage_key_below_transaction_field {F}(s:state 64 F)bs tx spec selected:
transaction_fields_after_record s tx ->List.In spec tx_rows ->w2n(block_key_address bs)+64<=w2n tx ->
gas_cell s tx(record_offset spec)=Word(table_address selected) ->table_bytes selected<=52 ->
w2n(block_key_address bs)+table_bytes selected+7<=w2n(table_address selected).
Proof.
intros Floor Member Before Field Width.
pose proof(Floor spec _ Member Field);lia.
Qed.
End Qgy.

Module QIl.
Import Base.
Import words.
Import panSem.
Import Qaw QY QZ QaD QRU QhW Qbi QaH Qam Qar QaJ Qad Qbk Qgy QyN QaR Qb0.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem indexed_table_heap_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
table_heap_frame s t hp stop ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec).
Proof.
intros R Layout Indexes Floor Links Frame.
split;[exact(runtime_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Frame)|].
destruct Frame as[Ptr Next Align Span Block Tx Domain Byte Keep].
pose proof Layout as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
split.
- refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Indexes
Ptr Next (proj1 Span)Domain Byte _ _ _).
+ unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros base off q _ _ Q _ b len a Seg [Lo End].
destruct(proj1 Q)as(Min & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Min Wide b len Seg)as(_ & _ & Top).
apply Keep;lia.
- assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s t bs pl rows n bo arr tx log builder msg fence first
hp stop bs 80 Layout Ptr Next (proj1 Span)Own BsTx Domain Byte(fun a Lo _=>Keep a Lo))as(Cells & Rows).
split.
+ apply(transaction_field_floor_frame s t tx Floor);intros spec Member;exact(Cells _ (transaction_field_fits spec Member)).
+ intros spec Member;exact(Rows spec Member(Links spec Member)).
Qed.
End QIl.

Module QWa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbp QT QU Qay QcM Qev Qag Qaf Qan QasV QJ Qbt QN Qao.

Local Definition move_site (p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.

Local Definition prologue_callees:=
Eval vm_compute in call_closure 5000 [](QcM.callees prologue).
Local Definition prologue_callee f:=existsb(fun k=>bool_decide(f=k))prologue_callees.

Local Example prologue_before_move_checked:
forallb(excluded_entry move_site prologue_callee)(functions guestAst)=true /\
reached_prefix_check move_site prologue_callee
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem prologue_move_memory {F}(en caller:state 64 F)site args:
code en=guest_table ->reached prologue en site caller ->
calls_here site(strlit "move_ether")args ->memory_globals caller=memory_globals en.
Proof.
intros Code Visit Called.
assert(Mark:move_site site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
destruct prologue_before_move_checked as(Closed & Prefix).
refine(reached_prefix_sound move_site prologue_callee
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue en
(fun s=>memory_globals s=memory_globals en)
(fun s t Same Prior=>eq_trans Same Prior) _ _ Closed prologue Prefix
en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 3) p Pure u t outcome
(path_code _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior (vs & Args & Lookup & Tick) Run Flow.
pose proof(path_code _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(memory_globals t=memory_globals en).
rewrite(arithmetic_reader_sound 3 f Pure vs body ls rt Lookup (set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.

Definition transfer_arguments:list(exp 64):=
[panLang.Load One (increment(strlit "msg")(n2w 16));
panLang.Load One (increment(strlit "msg")(n2w 32));
Var Local(strlit "v")].

Local Definition move_operands(xs:list(exp 64)):bool:=
match xs with
| [panLang.Load One(Op asm.Add[Var Local s;Const so]);
panLang.Load One(Op asm.Add[Var Local t;Const to]);Var Local v] =>
bool_decide(s=strlit "msg")&&bool_decide(so=n2w 16)&&
bool_decide(t=strlit "msg")&&bool_decide(to=n2w 32)&&bool_decide(v=strlit "v")
| _=>false end.

Local Definition bad_move_operands(p:prog 64):bool:=
match p with Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "move_ether")&&negb(move_operands xs)
|_=>false end.

Local Example move_operands_checked:
forallb(excluded_entry bad_move_operands prologue_callee)(functions guestAst)=true /\
excludes_site bad_move_operands prologue_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem prologue_move_operands {F}(en s:state 64 F)site args:
code en=guest_table ->reached prologue en site s ->calls_here site(strlit "move_ether")args ->
args=transfer_arguments.
Proof.
intros Code Visit Called.
pose proof(excluded_reach _ _ (proj1 move_operands_checked) _ _ _ _ Code
(proj2 move_operands_checked)Visit)as Valid.
assert(Operands:move_operands args=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->];
cbn[bad_move_operands]in Valid;
rewrite(proj2(bool_decide_spec(strlit "move_ether"=strlit "move_ether"))eq_refl)in Valid;
now apply Bool.negb_false_iff in Valid. }
unfold move_operands in Operands.
repeat match type of Operands with
| context[match ?x with _=>_ end] =>
first[is_var x;destruct x;try discriminate Operands|fail 1]
end;try discriminate Operands.
cbn[move_operands]in Operands;repeat rewrite Bool.andb_true_iff in Operands.
destruct Operands as((((A & B)& C)& D)& E).
apply bool_decide_spec in A,B,C,D,E;subst;reflexivity.
Qed.

Import Qaj Qbc QbX QbN Q2b.

Local Definition prologue_after_msg:=
match prologue with Seq _ (Dec _ _ _ p)=>p|_=>panLang.Skip end.

Local Example prologue_message_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(gas_load(strlit "ev")112)prologue_after_msg).
Proof. reflexivity. Qed.

Local Definition exact_move_site(p:prog 64):bool:=
match p with Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "move_ether")&&move_operands xs
|_=>false end.

Local Definition move_parent(p:prog 64):bool:=
match p with Seq a b=>exact_move_site a&&negb(exact_move_site b)|_=>false end.

Local Example prologue_move_parent_checked:
forallb(declaration_origin exact_move_site(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent exact_move_site move_parent)(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent exact_move_site move_parent)(fun _=>true)prologue_after_msg=true /\
exact_move_site prologue_after_msg=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example prologue_move_msg_checked:
forallb(excluded_entry move_parent prologue_callee)(functions guestAst)=true /\
scoped_slot(strlit "msg")move_parent prologue_callee prologue_after_msg=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma reached_move_parent {F}(en s:state 64 F)site:
code en=guest_table ->reached prologue_after_msg en site s ->exact_move_site site=true ->
exists p,reached prologue_after_msg en p s /\move_parent p=true.
Proof.
intros Code Visit Mark.
destruct prologue_move_parent_checked as(Decl & Parents & Root & Off).
destruct(reached_incoming exact_move_site move_parent (fun _=>false) Decl Parents
prologue_after_msg en s site Code Root Off Visit Mark)
as(p & u & Path & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[move_parent]in Good;apply andb_true_iff in Good as(Left & Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold move_parent;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Theorem prologue_move_message {F}(en caller:state 64 F)site args msg:
code en=guest_table ->reached prologue en site caller ->
calls_here site(strlit "move_ether")args ->
eval en(gas_load(strlit "ev")112)=Some(ValWord msg) ->
has_word caller(strlit "msg")msg.
Proof.
intros Code Visit Called Value.
pose proof(prologue_move_operands en caller site args Code Visit Called)as ->.
assert(Mark:move_site site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];reflexivity. }
assert(Exact:exact_move_site site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
destruct prologue_before_move_checked as(Closed & _).
rewrite prologue_message_shape in Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & _)|(q & middle & Edge & Within)];[discriminate Mark|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & First)].
{ pose proof(excluded_reach move_site prologue_callee Closed panLang.Skip en site caller Code eq_refl Within)as NotMove.
congruence. }
rewrite evaluate_eqn in First;injection First as <-.
destruct(reach_first _ _ _ _ Within)as[(<- & _)|(p & entry & Bind & After)];[discriminate Mark|].
inversion Bind;subst.
match goal with Eq:eval en(gas_load _ _)=Some _ |- _=>rewrite Value in Eq;injection Eq as <- end.
assert(Entry:code(set_var(strlit "msg")(ValWord msg)en)=guest_table)by exact Code.
destruct(reached_move_parent _ caller site Entry After Exact)as(p0 & AtParent & Parent).
unfold has_word.
rewrite(scoped_slot_sound (strlit "msg")move_parent prologue_callee
(proj1 prologue_move_msg_checked)prologue_after_msg(proj2 prologue_move_msg_checked)
_ caller p0 Entry AtParent Parent).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QWa.

Module QdbY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qac QJ Qaa QN.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Abbreviation get_body := (function_body guestFn_get_account).
Local Abbreviation optional_body := (function_body guestFn_get_account_optional).

Local Example read_declarations:
FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(get_body,One)) /\
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;split;reflexivity. Qed.









Local Opaque guest_table.
End QdbY.

Module QOF.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QT QU Qbg QQ Qab Qev QWa Qg6 Qag Qan QJ Qbi QaH QN Qad QdbY Qae.

Open Scope N_scope.

Theorem runtime_message_tables_same_data {F}(en enter:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
memory_globals enter=memory_globals en ->memaddrs enter=memaddrs en ->be enter=be en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables enter bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte Tables.
assert(G:globals enter=globals en)by exact(f_equal snd Data).
assert(Mem:memory enter=memory en)by exact(f_equal fst Data).
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Hi & _).
refine(runtime_message_frame en enter bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Ptr _ Al (conj(N.le_refl _)Hi) _ _ Domain Byte _).
- unfold heap_ptr_at;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;now rewrite Mem.
Qed.
End QOF.

Module QbbN.
Import Base.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qay Qbg QQ Qab Qag Qaf Qan QasV QJ Qbt Qaa QN.

Section FramedPrefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).

Hypothesis transfer:
forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis mapped_start:mapped start.

Theorem framed_reached_prefix mark allow leaf callee p s target t:
(forall q,leaf q=true ->preserves_phrase root start P q) ->
(forall q f args,callee f=true ->calls_here q f args ->preserves_invocation root start P q f args) ->
forallb(excluded_entry mark allow)(functions guestAst)=true ->
reached_prefix_check mark allow leaf callee p=true ->
reached root start p s ->P s ->reached p s target t ->mark target=true ->P t.
Proof.
intros Leaves Calls Closed Prefix Path Before Within Mark.
set(Lift:=fun y:state 64 F=>exists x,P x /\memaddrs x=memaddrs start /\
be x=be start /\memory_globals y=memory_globals x).
assert(Same:forall u v,memory_globals v=memory_globals u ->Lift u ->Lift v).
{ intros u v Data (x & Px & Mem & Byte & Eq);exists x;exact(conj Px(conj Mem(conj Byte(eq_trans Data Eq)))). }
assert(AtMapped:forall q u,reached root start q u ->memaddrs u=memaddrs start).
{ intros q u At;rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity. }
assert(Supply:forall q u,reached root start q u ->Lift u ->P u).
{ intros q u At (x & Px & Mem & Byte & Data).
exact(transfer x u Data (eq_trans(AtMapped q u At)(eq_sym Mem))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Px). }
assert(Ready:forall q u,reached root start q u ->P u ->Lift u).
{ intros q u At Pu;exists u.
exact(conj Pu(conj(AtMapped q u At)(conj(reached_byte_order _ _ _ _ At)eq_refl))). }
assert(Returned:forall q (entry v:state 64 F) r,mapped entry ->be entry=be start ->
P v ->evaluate(q,entry)=(r,v) ->Lift v).
{ intros q entry v r Me B Pv Run.
pose proof(mapped_preserved _ _ _ _ Run Me)as Mv.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
exists v;split;[exact Pv|split;[rewrite(proj2 Mv),(proj2 mapped_start);reflexivity|]].
exact(conj(eq_trans Byte B)eq_refl). }
apply(Supply target t (reached_trans _ _ _ _ _ _ Path Within)).
refine(reached_prefix_sound mark allow leaf callee root start Lift Same _ _ Closed p Prefix
s target t (path_code _ _ (proj1 mapped_start) _ _ Path) Path (Ready p s Path Before) Within Mark).
- intros q Ok u r v At Earlier Run End.
assert(Pv:P v)by exact(Leaves q Ok u r v At(Supply q u At Earlier)Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned q u v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
- intros q f args Ok Here u body ls rt r v At Earlier Entry Run End.
assert(Pv:P v)by exact(Calls q f args Ok Here u body ls rt r v At(Supply q u At Earlier)Entry Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned body (set_locals ls(dec_clock u)) v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
Qed.
End FramedPrefix.
End QbbN.

Module Q0j.
Import Base Classical.
Import words.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qbp QT Qay QbbN QQ QcM QOF Qag Qaf Qan QasV QJ Qbt QaH QN.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).

Definition recipient_account_site(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] _=>
bool_decide(k=strlit "r")&&bool_decide(f=strlit "get_account")&&bool_decide(addr=strlit "recipient")
|_=>false end.

Definition sender_commit_site(p:prog 64):bool:=
match p with Call(Some(None,None))f [Var Local addr;Var Local account]=>
bool_decide(f=strlit "modify_state_commit")&&bool_decide(addr=strlit "sender")&&bool_decide(account=strlit "s")
|_=>false end.

Definition transfer_prefix_site(p:prog 64):bool:=sender_commit_site p||recipient_account_site p.

Definition sender_balance_store(p:prog 64):bool:=
match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>
bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb")
|_=>false end.

Definition transfer_writer f:=
bool_decide(f=strlit "get_account")||bool_decide(f=strlit "acct_copy")||
bool_decide(f=strlit "modify_state_commit").

Local Definition move_callees:=
Eval vm_compute in call_closure 5000 [](QcM.callees move_body).
Local Definition move_callee f:=existsb(fun k=>bool_decide(k=f))move_callees.
Local Definition move_reader:=arithmetic_reader 10.
Local Definition move_leaf p:=arithmetic_read_only move_reader p||sender_balance_store p.
Local Definition move_summary f:=move_reader f||transfer_writer f.

Local Example recipient_prefix_checked:
forallb(excluded_entry transfer_prefix_site move_callee)(functions guestAst)=true /\
reached_prefix_check transfer_prefix_site move_callee move_leaf move_summary move_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque arithmetic_reader arithmetic_read_only guest_table evaluate.

Theorem returning_transfer_prefix {F}(en caller:state 64 F)site(R:state 64 F->Prop):
mapped en ->R en ->
(forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) ->
(forall p,sender_balance_store p=true ->preserves_phrase move_body en R p) ->
(forall p f args,transfer_writer f=true ->calls_here p f args ->preserves_invocation move_body en R p f args) ->
reached move_body en site caller ->transfer_prefix_site site=true ->R caller.
Proof.
intros Map Init Same Store Call Visit Mark.
destruct recipient_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix move_body en R Same Map transfer_prefix_site move_callee
move_leaf move_summary move_body en site caller _ _ Closed Prefix (reached_root _ _)Init Visit Mark).
- intros p Checked;unfold move_leaf in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Store p Write)].
intros s r t At Prior Run Flow.
pose proof(path_code _ _ (proj1 Map) _ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t
(arithmetic_read_only_sound move_reader (@arithmetic_reader_sound F 10) p Read s t r Code Run)
Domain Byte Prior).
- intros p f args Checked Here;unfold move_summary in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Call p f args Write Here)].
intros s body ls rt r t At Prior (vs & Args & Lookup & Tick) Run Flow.
pose proof(path_code _ _ (proj1 Map) _ _ At)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
change(arithmetic_reader 10 f=true)in Read.
pose proof(@arithmetic_reader_sound F 10 f Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)as Data.
change(memory_globals t=memory_globals s)in Data.
change(memaddrs t=memaddrs s)in Domain;change(be t=be s)in Byte.
exact(Same s t Data Domain Byte Prior).
Qed.
End Q0j.

Module QFL.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG Qe8 QGp QhL QaP QbR QcB QcX Qax QgZ Qay Qaa QJ Qaf Qan QcH Qbc Qiu Qav Qak QN.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma source_heap_region {F}(s t:state 64 F)observe p:
mapped s ->base_addr s=n2w sourceBase ->
forallb(excluded_entry observe QhL.writer_family)(functions guestAst)=true ->
forallb(excluded_entry observe init_only)(functions guestAst)=true ->
observe QG.entry_call=false ->observe(Seq first_initializer after_mem_init)=false ->
excludes_site observe init_only first_initializer=true ->
observe p=true ->reached QG.entry_call s p t ->heap_in_range t.
Proof.
intros Map Base Writers Init Entry Main FirstInit Check At.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & en & First & Tail)];[congruence|].
inversion First;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
destruct E as(vs & Args & Lookup & _);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p t)in Tail end.
destruct(reach_first _ _ _ _ Tail)as[(<- & <-)|(body & en & Edge & Within)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach observe init_only Init first_initializer (set_locals ls(dec_clock s))
p t (proj1 Map) FirstInit Within)as No.
congruence.
- lazymatch goal with Boot:evaluate(first_initializer,?st)=(None,?ready)|-_=>
pose proof(first_initializer_arenas st ready Map Base Boot)
as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Boot)as(_ & _ & _ & _ & BaseReady & _);
assert(H:heap_in_range ready)by exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align))));
assert(Code:code ready=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Boot)(proj1 Map));
assert(B:base_addr ready=n2w sourceBase)by exact(eq_trans BaseReady Base);
assert(Rel:releases_in_range_from after_mem_init ready 0)by
(apply(all_release_values_valid after_mem_init ready Code post_init_marks);
intros lower Sites k sh tail u Visit Low;
exact(reached_heap_observer after_mem_init ready lower Code B Sites H
post_init_heap_frame _ u Visit eq_refl Low));
exact(generic_heap_observer after_mem_init ready 0 Code B Rel observe Writers H
post_init_heap_frame p t Within Check(N.le_0_l _)) end.
Qed.

Local Definition allocation_mark(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.

Local Example allocation_writers_closed:
forallb(excluded_entry allocation_mark QhL.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example allocation_init_closed:
forallb(excluded_entry allocation_mark init_only)(functions guestAst)=true /\
excludes_site allocation_mark init_only first_initializer=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Transparent guest_table.
Theorem initialized_allocation_room input ctxt initial k key sh args tail s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)(DecCall key sh(strlit "alloc")args tail)s ->
heap_in_range s.
Proof.
intros Decls Visit.
set(start:=set_clock k initial)in *.
assert(Map:mapped start).
{ split.
- change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(declaration_domain guestAst _ initial Decls). }
exact(source_heap_region start s allocation_mark (DecCall key sh(strlit "alloc")args tail) Map
(Qav.declaration_base _ _ _ Decls)allocation_writers_closed
(proj1 allocation_init_closed)eq_refl eq_refl(proj2 allocation_init_closed)eq_refl Visit).
Qed.
End QFL.

Module QaPE.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi QaA QbP Qad QFL QcB Qae QcX QU QT QN QJ Qan Qaf Q3a QaT QaB QaI QG Qat.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition account_copy:=function_body guestFn_acct_copy.
Local Definition fresh_account_fields:=Seq
(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56)))
(panLang.Return(Var Local(strlit "b"))).
Local Example account_copy_alloc:
account_copy=DecCall(strlit "b")One(strlit "alloc")[Const(n2w 56)]fresh_account_fields.
Proof. reflexivity. Qed.

Local Example account_copy_decl:
FLOOKUP guest_table(strlit "acct_copy")=
Some([(strlit "a",One)],(account_copy,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Theorem returning_account_copy_upper_frame {F}(s t:state 64 F)ret a:
code s=guest_table ->heap_in_range s ->scratchStart<=w2n a ->
evaluate(account_copy,s)=(Some(panSem.Return ret),t) ->
exists base,ret=ValWord base /\w2n base+56<=scratchStart /\memory t a=memory s a.
Proof.
intros Code(hp & Ptr & _ & Upper & _)Above Run.
rewrite account_copy_alloc in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & body & ls & rt & value & z & finish & Args & Lookup & Alloc & Tail & ->).
injection Args as <-.
rewrite Code in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)as(n & Eq & Narg & ->).
injection Eq as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s))z(n2w 56)value Code Narg Alloc)
as(base & Base & Room & Fit & -> & Same & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as <-.
specialize(Room Upper).
change(w2n hp+56<=w2n(heap_next hp(n2w 56)))in Room.
change(w2n(heap_next hp(n2w 56))<=scratchStart)in Fit.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(returning_sequence (copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))) (panLang.Return(Var Local(strlit "b"))) en finish ret eq_refl Tail)as(u & Write & Return).
assert(Ce:code en=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Code).
assert(Destination:has_word en(strlit "b")hp)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Qfi.copy_call_range en u (Var Local(strlit "b"))(Var Local(strlit "a"))
(Const(n2w 56))hp 56 Ce Destination eq_refl ltac:(vm_compute;reflexivity)
ltac:(unfold scratchStart in Fit;change(dimword 64)with 18446744073709551616;lia)Write)
as(Lu & Keep).
assert(Returned:has_word u(strlit "b")hp)by(unfold has_word;rewrite Lu;exact Destination).
rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return;rewrite Returned in Return.
destruct(_<=?_)in Return;[injection Return as <- <-|discriminate Return].
exists hp;split;[reflexivity|split;[lia|]].
change(memory u a=memory s a);rewrite Keep by(right;lia).
change(memory z a=memory s a);rewrite Same;reflexivity.
Qed.

Theorem initialized_account_copy_upper_frame input ctxt initial k site s args body ls rt ret t a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)site s ->
calls_here site(strlit "acct_copy")args ->code s=guest_table ->
QJ.entry_call s(strlit "acct_copy")args body ls rt ->
scratchStart<=w2n a ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists base,ret=ValWord base /\w2n base+56<=scratchStart /\memory t a=memory s a.
Proof.
intros Decls Visit Called Code Entry Above Run.
pose proof Entry as(vs & Values & Lookup & Tick).
unfold lookup_code in Lookup;rewrite Code,account_copy_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(CallEdge:child_run site s account_copy(set_locals ls(dec_clock s))).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit CallEdge)as Actual.
rewrite account_copy_alloc in Actual.
pose proof(initialized_allocation_room input ctxt initial k (strlit "b")One[Const(n2w 56)]
fresh_account_fields (set_locals ls(dec_clock s))Decls Actual)as Heap.
exact(returning_account_copy_upper_frame (set_locals ls(dec_clock s))t ret a Code Heap Above Run).
Qed.

Import lemmas.
Import list.

Import Qbx Qau Qei Q3a QZ Qff Qac.

Definition copied_balance_store_at key:prog 64:=
Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")).

Theorem upper_frame_of_copied_balance {F}(s t:state 64 F)key hp v a:
has_word s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->
shape_of v=Comb[One;One;One;One] ->
w2n hp+56<=scratchStart ->scratchStart<=w2n a ->
evaluate(copied_balance_store_at key,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Above Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(increment_eval s key hp(n2w 8)Ptr). }
assert(Narrow:w2n hp+56<dimword 64).
{ unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Offset:w2n dst=w2n hp+8)by(apply frame_slot_offset;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->
8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(bounded_store_effect _ (Var Local(strlit "nb")) s t None dst 32
Address ltac:(lia)Width Run)as(_ & Keep).
apply Keep;right;lia.
Qed.

Definition copy_local_account key:prog 64:=
panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key].

Theorem initialized_copy_local_account input ctxt initial k key s t a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)(copy_local_account key)s ->
code s=guest_table ->scratchStart<=w2n a ->
evaluate(copy_local_account key,s)=(None,t) ->
exists base,has_word t key base /\w2n base+56<=scratchStart /\memory t a=memory s a.
Proof.
intros Decls Visit Code Above Run.
destruct(returning_local_call s t (Some key)(strlit "acct_copy")[Var Local key]Run)
as(body & ls & rt & value & out & Entry & Body & Frame & Bind).
destruct(initialized_account_copy_upper_frame input ctxt initial k (copy_local_account key)s
[Var Local key]body ls rt value out a Decls Visit (conj eq_refl eq_refl) Code Entry Above Body)
as(base & -> & Fit & Keep).
exists base;split.
- unfold has_word;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|change(memory(state_frame t)a=memory s a);rewrite Frame;exact Keep].
Qed.
End QaPE.

Module QasW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbbM.
Import QJ0 QasH QaA QT QU QZ QQ Qei Qab Qac QJ Qbx Qbi QaH QN Qad Qbk Qao Qae.

Open Scope N_scope.

Local Example copy_decl:
FLOOKUP guest_table(strlit "acct_copy")=
Some([(strlit "a",One)],(function_body guestFn_acct_copy,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Theorem local_account_copy_globals {F}(s t:state 64 F) key hp:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->
let next:=heap_next hp(n2w 56)in
has_word t key hp /\w2n hp+56<=w2n next /\globals t=globals s |+(strlit "heap_ptr",ValWord next) /\table_heap_frame s t hp next /\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Ptr Align Limit Run next.
destruct(returning_local_call s t (Some key)(strlit "acct_copy")[Var Local key]Run)
as(body & ls & rt & value & out & (vs & Args & Lookup & Tick) & Body & Frame & Bind).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map)copy_decl Lookup)as ->.
destruct(acct_copy_range (set_locals ls(dec_clock s))out hp value Map Ptr Limit Body)
as(-> & Span & G & Keep).
change(w2n hp+56<=w2n next<=w2n heap_limit)in Span.
assert(NextAlign:aligned 3 next).
{ apply aligned_iff in Align;apply aligned_iff.
change(w2n hp mod 8=0)in Align.
unfold next;change 56 with(8*7);rewrite aligned_heap_next_words by
(try exact Align;change(w2n heap_limit)with 2952790016 in Limit;
change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Gout:globals t=globals s |+(strlit "heap_ptr",ValWord next)).
{ change(globals(state_frame t)=globals s |+(strlit "heap_ptr",ValWord next));rewrite Frame;exact G. }
split.
- unfold has_word;rewrite Bind;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact(proj1 Span)|split;[exact Gout|]].
split;[|intros a High;change(memory(state_frame t)a=memory s a);rewrite Frame;apply Keep;right;change(w2n heap_limit<=w2n a)in High;lia].
constructor.
+ exact Ptr.
+ unfold heap_ptr_at;rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+ exact NextAlign.
+ lia.
+ rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+ exact Domain.
+ exact Byte.
+ intros a End;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Keep a(or_introl End)).
Qed.

Theorem local_account_copy_frame {F}(s t:state 64 F) key hp:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->
let next:=heap_next hp(n2w 56)in
has_word t key hp /\w2n hp+56<=w2n next /\table_heap_frame s t hp next.
Proof.
intros Map Ptr Al Hi Run;destruct(local_account_copy_globals s t key hp Map Ptr Al Hi Run)as(A & B & _ & Fr & _);auto.
Qed.

Theorem copied_balance_store_keeps_older_words {F}(s t:state 64 F) key hp v:
has_word s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->
shape_of v=Comb[One;One;One;One] ->w2n hp+56<dimword 64 ->
evaluate(Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(increment_eval s key hp(n2w 8)Ptr). }
assert(Offset:w2n dst=w2n hp+8)by(apply frame_slot_offset;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->
8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as <-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(bounded_store_effect _ (Var Local(strlit "nb")) s t None dst 32
Address ltac:(lia) Width Run)as(G & Keep).
split;[exact G|intros a End;apply Keep;left;lia].
Qed.
End QasW.

Module QbFZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qay Qbc Qbq QcM Qaf QJ QN.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).

Definition transfer_balance_store:prog 64:=
Store(Op asm.Add[Var Local(strlit "s");Const(n2w 8)])(Var Local(strlit "nb")).
Definition transfer_sender_copy:prog 64:=
panLang.Call(Some(Some(Local,strlit "s"),None))(strlit "acct_copy")[Var Local(strlit "s")].
Local Definition quad:=Comb[One;One;One;One].
Local Definition sender_balance_args:list(exp 64):=
[panLang.Load quad(Op asm.Add[Var Local(strlit "s");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition sender_check:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0)))
(Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition after_transfer_store:=
match move_body with DecCall _ _ _ _ (DecCall _ _ _ _
(Seq _ (Seq _ (DecCall _ _ _ _ (Seq _ tail)))))=>tail|_=>panLang.Skip end.
Local Definition store_tail:=Seq transfer_balance_store after_transfer_store.
Local Definition sub_balance:=DecCall(strlit "nb")quad(strlit "u256_sub")sender_balance_args store_tail.
Definition transfer_copy_suffix:=Seq transfer_sender_copy sub_balance.
Local Definition check_balance:=Seq sender_check transfer_copy_suffix.
Local Definition less_balance:=DecCall(strlit "lt")One(strlit "u256_lt")sender_balance_args check_balance.

Local Example transfer_store_shape:
move_body=DecCall(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]less_balance.
Proof. reflexivity. Qed.

Definition transfer_balance_site(p:prog 64):bool:=
match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>
bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb")
|_=>false end.

Local Definition prefix_functions:=Eval vm_compute in
call_closure 5000 [](map strlit ["get_account";"u256_lt";"acct_copy";"u256_sub";"modify_state_commit";
"u256_add"]).
Local Definition prefix_call f:=existsb(fun k=>bool_decide(k=f))prefix_functions.
Local Example store_exclusion:
forallb(excluded_entry transfer_balance_site prefix_call)(functions guestAst)=true /\
excludes_site transfer_balance_site prefix_call after_transfer_store=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma through_transfer_binding {F} key sh f args tail (en st:state 64 F)p:
code en=guest_table ->prefix_call f=true ->
transfer_balance_site(DecCall key sh f args tail)=false ->
reached(DecCall key sh f args tail)en p st ->transfer_balance_site p=true ->
exists body ls rt v mid,
QJ.entry_call en f args body ls rt /\
evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return v),mid) /\shape_of v=sh /\
child_run(DecCall key sh f args tail)en tail(set_var key v(set_locals(locals en)mid)) /\
reached tail(set_var key v(set_locals(locals en)mid))p st.
Proof.
intros Code Allowed Off Visit Mark.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(excluded_body _ _ (proj1 store_exclusion) _ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(excluded_reach _ _ (proj1 store_exclusion) body (set_locals ls(dec_clock en)) _ _ Code Safe Rest)as No.
congruence.
- do 5 eexists;repeat first[eassumption|reflexivity|split].
Qed.

Local Lemma through_transfer_sequence {F} first tail(en st:state 64 F)p:
code en=guest_table ->transfer_balance_site(Seq first tail)=false ->
excludes_site transfer_balance_site prefix_call first=true ->
reached(Seq first tail)en p st ->transfer_balance_site p=true ->
exists u,evaluate(first,en)=(None,u) /\reached tail u p st.
Proof.
intros Code Off Before Visit Mark.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)];[congruence|].
inversion Step;subst.
- pose proof(excluded_reach _ _ (proj1 store_exclusion) _ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.

Local Lemma reached_balance_store_once {F}(en st:state 64 F)p:
code en=guest_table ->reached store_tail en p st ->transfer_balance_site p=true ->p=transfer_balance_store /\st=en.
Proof.
intros Code Visit Mark.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(body & entered & Step & Rest)].
- assert(Off:transfer_balance_site store_tail=false)by reflexivity;congruence.
- inversion Step;subst.
+ destruct(reach_first _ _ _ _ Rest)as[(<- & <-)|(? & ? & Edge & _)];[auto|inversion Edge].
+ pose proof(excluded_reach _ _ (proj1 store_exclusion) after_transfer_store entered _ _
(child_code _ _ _ _ Code Step)(proj2 store_exclusion) Rest)as No.
exfalso;congruence.
Qed.

Theorem transfer_balance_store_from_copy {F}(en st:state 64 F)p:
code en=guest_table ->reached move_body en p st ->transfer_balance_site p=true ->
exists pre copied body ls rt value fin,
reached move_body en transfer_copy_suffix pre /\
evaluate(transfer_sender_copy,pre)=(None,copied) /\
QJ.entry_call copied(strlit "u256_sub")sender_balance_args body ls rt /\
evaluate(body,set_locals ls(dec_clock copied))=(Some(panSem.Return value),fin) /\
shape_of value=quad /\p=transfer_balance_store /\
st=set_var(strlit "nb")value(set_locals(locals copied)fin).
Proof.
intros Code Visit Mark;rewrite transfer_store_shape in Visit.
destruct(through_transfer_binding (strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]
less_balance en st p Code eq_refl eq_refl Visit Mark)
as(g & gl & gt & account & r1 & A1 & Get & _ & S1 & V1).
lazymatch type of V1 with reached _ ?s _ _=>set(b1:=s)in * end.
assert(C1:code b1=guest_table)by exact(child_code _ _ _ _ Code S1).
destruct(through_transfer_binding (strlit "lt")One(strlit "u256_lt")sender_balance_args
check_balance b1 st p C1 eq_refl eq_refl V1 Mark)
as(ltb & ltl & ltt & flag & r2 & A2 & Less & _ & S2 & V2).
lazymatch type of V2 with reached _ ?s _ _=>set(b2:=s)in * end.
assert(C2:code b2=guest_table)by exact(child_code _ _ _ _ C1 S2).
destruct(through_transfer_sequence sender_check transfer_copy_suffix b2 st p C2 eq_refl eq_refl V2 Mark)
as(pre & Check & Tail).
assert(Cpre:code pre=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C2).
destruct(through_transfer_sequence transfer_sender_copy sub_balance pre st p Cpre eq_refl eq_refl Tail Mark)
as(copied & Copy & Sub).
assert(Ccopied:code copied=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cpre).
destruct(through_transfer_binding (strlit "nb")quad(strlit "u256_sub")sender_balance_args store_tail
copied st p Ccopied eq_refl eq_refl Sub Mark)
as(body & ls & rt & value & fin & Entry & Run & Shape & S3 & V3).
lazymatch type of V3 with reached _ ?s _ _=>set(b3:=s)in * end.
assert(C3:code b3=guest_table)by exact(child_code _ _ _ _ Ccopied S3).
destruct(reached_balance_store_once b3 st p C3 V3 Mark)as(Place & State).
exists pre,copied,body,ls,rt,value,fin;split.
- rewrite transfer_store_shape.
exact(reached_child _ _ _ _ _ _
(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) S1) S2)
(seq_right_run _ _ _ _ Check)).
- repeat first[assumption|split].
Qed.
End QbFZ.

Module QbF0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaPE.
Import Qbp QT QU Qay QbbN Qa4 QbC QQ QcM Qab QOF Qag Qaf Qan QasV QJ Qbt Q0j Qbi QaH QN Qad Qbk QasW QbFZ Qae.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).
Local Definition before_copy(p:prog 64):=
match p with Seq (panLang.Call _ f _) (DecCall _ _ g _ _)=>
bool_decide(f=strlit "acct_copy")&&bool_decide(g=strlit "u256_sub")
|_=>false end.
Local Definition callees:=Eval vm_compute in call_closure 5000 [](QcM.callees move_body).
Local Definition called f:=existsb(fun k=>bool_decide(k=f))callees.
Local Definition is_get f:=bool_decide(f=strlit "get_account").
Local Definition early_callee f:=arithmetic_reader 10 f||is_get f.
Local Definition early_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example before_copy_checked:
forallb(excluded_entry before_copy called)(functions guestAst)=true /\
reached_prefix_check before_copy called early_leaf early_callee move_body=true /\
before_copy transfer_copy_suffix=true /\arithmetic_reader 10(strlit "u256_sub")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Theorem transfer_copy_entry_frame {F}(en pre:state 64 F)(R:state 64 F->Prop):
mapped en ->R en ->
(forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) ->
(forall p args,calls_here p(strlit "get_account")args ->
preserves_invocation move_body en R p(strlit "get_account")args) ->
reached move_body en transfer_copy_suffix pre ->R pre.
Proof.
intros Map Ready Same Read At.
destruct before_copy_checked as(Closed & Check & Mark & _).
refine(framed_reached_prefix move_body en R Same Map before_copy called early_leaf early_callee
move_body en transfer_copy_suffix pre _ _ Closed Check (reached_root _ _)Ready At Mark).
- intros p Good s r t Visit Tables Run _.
change(arithmetic_read_only(arithmetic_reader 10)p=true)in Good.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t
(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r Code Run)
Domain Byte Tables).
- intros p f args Good Here;apply orb_true_iff in Good as[Pure|Get].
+ intros s body ls rt r t Visit Tables (vs & Args & Lookup & Tick)Run _.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Same s t
(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup (set_locals ls(dec_clock s))t r Code Run)
Domain Byte Tables).
+ unfold is_get in Get;apply bool_decide_spec in Get;subst f;exact(Read p args Here).
Qed.




Theorem returning_sender_store_globals {F}(en s t:state 64 F)p outcome:
mapped en ->
(forall pre,reached move_body en transfer_copy_suffix pre ->
exists hp,heap_ptr_at pre hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
sender_balance_store p=true ->reached move_body en p s ->
evaluate(p,s)=(outcome,t) ->launch_flow outcome ->
exists pre hp,reached move_body en transfer_copy_suffix pre /\
globals t=globals pre |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))) /\(forall a,scratchStart<=w2n a ->memory t a=memory pre a) /\table_heap_frame pre t hp (heap_next hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow.
change(transfer_balance_site p=true)in Mark.
destruct(transfer_balance_store_from_copy en s p (proj1 Map) Site Mark)
as(pre & copied & body & ls & rt & value & finish & Entry & Copy & Arg & Sub & Shape & -> & Eq).
destruct(Heap pre Entry)as(hp & Ptr & Align & Hi).
pose proof(path_mapped _ _ _ _ Map Entry)as Mp.
destruct(local_account_copy_globals pre copied (strlit "s")hp Mp Ptr Align Hi Copy)
as(Bound & Fit & Gcopy & Frame & CopyHigh).
destruct Frame as[_ Next Al Span Block Tx Dom Byte Older].
destruct Arg as(vs & Expr & Lookup & Tick).
pose proof(evaluate_code_invariant _ _ _ _ Copy)as Code;rewrite(proj1 Mp)in Code;rewrite Code in Lookup.
pose proof(@arithmetic_reader_sound F 10(strlit "u256_sub")(proj2(proj2(proj2 before_copy_checked)))
vs body ls rt Lookup (set_locals ls(dec_clock copied))finish _ Code Sub)as Pure.
assert(Ps:has_word s(strlit "s")hp).
{ unfold has_word in *;rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Vs:FLOOKUP(locals s)(strlit "nb")=Some value).
{ rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Normal:outcome=None).
{ unfold transfer_balance_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[addr]| |]|]in Run;try solve[injection Run as <- _;contradiction].
destruct(eval s _)as[v|]in Run;[|injection Run as <- _;contradiction].
destruct(mem_stores addr(flatten v)(memaddrs s)(memory s))in Run;
injection Run as <- _;[reflexivity|contradiction]. }
subst outcome.
destruct(copied_balance_store_keeps_older_words s t (strlit "s")hp value Ps Vs Shape
ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia)Run)as(Names & Stable).
assert(G:globals t=globals copied).
{ rewrite Names,Eq;exact(f_equal snd Pure). }
destruct(evaluate_invariants _ _ _ _ Sub)as(Dsub & _ & Bsub & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dput & _ & Bput & _).
exists pre,hp;split;[exact Entry|split;[exact(eq_trans G Gcopy)|split;[|constructor]]].
- intros a High;rewrite(upper_frame_of_copied_balance s t (strlit "s")hp value a Ps Vs Shape ltac:(change(w2n hp+56<=w2n heap_limit);lia) High Run),Eq.
change(memory finish a=memory pre a);rewrite(f_equal fst Pure:memory finish=memory copied);exact(CopyHigh a High).
- exact Ptr.
- unfold heap_ptr_at in *;now rewrite G.
- exact Al.
- exact Span.
- now rewrite G.
- now rewrite G.
- rewrite Dput,Eq;change(memaddrs finish=memaddrs pre);rewrite Dsub;exact Dom.
- rewrite Bput,Eq;change(be finish=be pre);rewrite Bsub;exact Byte.
- intros a End;rewrite Stable by exact End.
rewrite Eq;change(memory finish a=memory pre a).
rewrite(f_equal fst Pure:memory finish=memory copied);exact(Older a End).
Qed.

Theorem returning_sender_store_heap_frame {F}(en s t:state 64 F)p outcome:
mapped en ->
(forall pre,reached move_body en transfer_copy_suffix pre ->
exists hp,heap_ptr_at pre hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit) ->
sender_balance_store p=true ->reached move_body en p s ->
evaluate(p,s)=(outcome,t) ->launch_flow outcome ->
exists pre hp,reached move_body en transfer_copy_suffix pre /\
table_heap_frame pre t hp (heap_next hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow;destruct(returning_sender_store_globals en s t p outcome Map Heap Mark Site Run Flow)as(pre & hp & Entry & _ & _ & Frame).
exists pre,hp;auto.
Qed.
End QbF0.

Module Qhr.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QY QT QIl QQ QOF QhW Qag Qan QJ Qbt Q0j QaH QN QbF0 QaJ Qad Qgy QyN QaR QbFZ Qae.

Open Scope N_scope.

Local Abbreviation move_body := (function_body guestFn_move_ether).

Definition indexed_transfer_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first :=
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
read_indexes s bs tx /\transaction_fields_after_record s tx /\
forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec.

Lemma indexed_transfer_tables_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte (Tables & Reads & Floor & Links).
split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Domain Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Reads(f_equal snd Data)Domain Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame s t tx Floor);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Domain Byte(Links spec Member)).
Qed.

Theorem returning_sender_store_keeps_indexes {F}(en:state 64 F)p bs pl rows n bo arr tx log builder msg fence first:
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->
(forall q args,calls_here q(strlit "get_account")args ->
preserves_invocation move_body en R q(strlit "get_account")args) ->
sender_balance_store p=true ->preserves_phrase move_body en R p.
Proof.
intros R Map Ready Read Mark s outcome t Site _ Run Flow.
pose proof(fun pre At=>transfer_copy_entry_frame en pre R Map Ready
(fun s t=>indexed_transfer_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first)Read At)as Before.
assert(Heap:forall pre,reached move_body en transfer_copy_suffix pre ->
exists hp,heap_ptr_at pre hp /\aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros pre At;destruct(proj1(Before pre At))as(hp & old & fresh & warm & Ptr & Align & Bound & _).
exists hp;auto. }
destruct(returning_sender_store_heap_frame en s t p outcome Map Heap Mark Site Run Flow)as(pre & hp & Entry & Frame).
destruct(Before pre Entry)as(Tables & Indexes & Floor & Links).
exact(indexed_table_heap_frame pre t bs pl rows n bo arr tx log builder msg fence first hp _
Tables Indexes Floor Links Frame).
Qed.
End Qhr.

Module Qaqe.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaw QY Qh3 QZ QaD Qbd QhW QbK QFD Qbi QaH QML Qam Qhr Qar QaJ Qad Qgy QyN QaR Qd1 Qb0 Qae.

Open Scope N_scope.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem indexed_block_heap_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(Tables & Indexes & Floor & Links)Ptr Stop Align Span BG TG Domain Byte Keep.
split;[exact(runtime_block_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Align Span BG TG Domain Byte Keep)|].
pose proof Tables as(cap & old & fresh & warm & Heap & _ & _ & BsTx & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(Gap:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Segments:forall row,reusable_instance_ready s hp row ->
apart_from(message_table_regions bs pl rows n bo arr tx log builder fence first)row ->
forall b len a,instance_segments row b len ->contained_word b len a ->memory t a=memory s a).
{ intros row (Base & Width & Wide & Contents) Sep b len a Seg [Low End].
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)
as(FloorB & Size & Limit).
specialize(Sep _ _ b len Gap Seg);unfold segment_apart in Sep.
change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia. }
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Indexes Ptr Stop (proj1 Span)Domain Byte (Cells 8 ltac:(lia))_ _).
+ unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros base off q _ _ Ready Apart;exact(Segments q (proj1 Ready)Apart).
- split.
+ apply(transaction_field_floor_frame s t tx Floor);intros spec Member;exact(Cells _ (field_fit spec Member)).
+ intros spec Member;destruct(Links spec Member)as(h & q & H & Slot & Linked).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first spec (table_address q)
Tables Member Slot)as(h & actual & Hp & _ & Addr & _ & Ready & Apart).
assert(Eq:actual=q)by(exact(reusable_address_unique s h hp actual q Ready(proj1 Linked)Addr));subst actual.
exists stop,q;split;[exact Stop|split;[rewrite Cells by(exact(field_fit spec Member));exact Slot|]].
apply(widen_truncate_row t hp stop q (proj1 Span)).
exact(truncate_row_segments s t hp q Linked Domain Byte(Segments q (proj1 Linked)Apart)).
Qed.
End Qaqe.

Module QFu.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb6 QcB Qah Qav Qap Qak QcX QaP Qaqe Qe8 QQ Qcb Qai Qaf Qan QJ Qcg QFD QaH QN Qhr QG Qad Qfk Qil Qe3 Qae Qfg.

Open Scope N_scope.

Theorem returning_witness_block_heap_effect input ctxt initial k en last lower (bs hp nib:word 64) ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock last ->
heap_ptr_at en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
exists next,heap_ptr_at last next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs last=memaddrs en /\be last=be en /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Ptr Al (Room & Hi)Sponge Nib Below Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain _ _ _ D)]).
pose proof(Qav.declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 Map) _ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(witness_word_kept en last a ret Code);[|exact Run].
exact(initialized_witness_word input ctxt initial k en last hp nib a lower ret
D At Ptr Hi Fit Nib ltac:(lia) ltac:(lia) Earlier Saved Run Low). }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)ret Code
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Init:heap_in_range en).
{ exists hp;split;[exact Ptr|unfold valid_heap_mark].
assert(Source:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 Map)Base
(source_release_marks start Map Base)(after_block_read,en)At eq_refl _ _ Run
Logic.I (N.le_0_l _)Init)as(other & PtrAfter & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in PtrAfter;injection PtrAfter as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Globals:withdrawal_global_frame en last).
{ intros g Member.
pose proof witness_withdrawal_globals as Checks;rewrite forallb_forall in Checks.
specialize(Checks g Member);apply andb_true_iff in Checks as(Closed & Scope).
exact(run_keeps_key _ _ Closed (_,en) Code Scope _ _ Run). }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[|split;[|exact(conj Domain(conj Byte Old))]]]]].
all:apply Globals;unfold withdrawal_globals;cbn[List.map List.In];tauto.
Qed.

Theorem returning_witness_keeps_runtime_tables input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock last ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
runtime_message_tables last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Tables Sponge Nib Below Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Hi & BsFit & TxFit & Fence & Msg & First & _).
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib ret
D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)
as(next & Stop & Align & Span & Block & Tx & Domain & Byte & Cells).
exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next
Tables Ptr Stop Align Span Block Tx Domain Byte Cells).
Qed.

Import Qam.

Theorem returning_witness_keeps_indexed_tables_and_message input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock last ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
indexed_transfer_tables last bs pl rows n bo arr tx log builder msg fence first /\
forall a,contained_word msg 176 a ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
pose proof(proj1 Live)as(hp & old & fresh & warm & Ptr & Al & Hi & BsFit & TxFit & Fence & Msg & First & _).
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib ret
D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)
as(next & Stop & Align & Span & Block & Tx & Domain & Byte & Cells).
split.
- exact(indexed_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next
Live Ptr Stop Align Span Block Tx Domain Byte Cells).
- intros a Cell;unfold contained_word in Cell;apply Cells;lia.
Qed.

Theorem returning_witness_keeps_indexed_tables input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock last ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
indexed_transfer_tables last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
exact(proj1(returning_witness_keeps_indexed_tables_and_message input ctxt initial k en last lower
bs pl rows n bo arr tx log builder msg fence first nib ret
D At Earlier Saved Low Live Sponge Nib Below Run)).
Qed.
End QFu.

Module QapX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import Qgo Qa3.
Import QDC.
Lemma set_keeps_tx_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_account_reads s tx ->
heap_ptr_at s hp ->reusable_instance_ready s hp r ->
apart_from owns r ->(forall q,truncate_row s hp q ->leaf_table_slot s tx 8(table_address q) ->apart_from(instance_segments q)r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->linked_account_reads t tx.
Proof.
intros owns (h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
(h0 & q & P0 & Slot & Row & Size) Ptr Ready Outside Peers M T K V Run.
unfold heap_ptr_at in H,P0;rewrite Ptr in H,P0;injection H as <-;injection P0 as <-.
pose proof(reusable_set_segment s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(setter_layout_globals s t hp ret M Ptr Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L & N & End).
rewrite(W tx 72 _ L N End (proj1(apart_as_segments _ _)Outside tx 72 O));[exact Cell|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(widen_truncate_row t hp stop q (proj1 Span)).
apply(truncate_row_segments s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base & WidthQ & Stride & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(Peers q Row Slot)b len Seg) C).
Qed.
Theorem block_set_keeps_tx_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_account_reads s tx ->
gas_cell s bs 72=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->linked_account_reads t tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Mem:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Mem)as(pre & r & post & Eo & ((_ & Cell) & _));change(gas_cell s bs 72=Word(table_address r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
apply(set_keeps_tx_index s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
destruct(row_binding_member s tx tx_rows fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))as(p & actual & z & Ef & ((_ & Cell) & _)).
assert(In:List.In actual fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(gas_cell s tx 8=Word(table_address actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=pre++r::(post++fresh++warm))by(rewrite Eo;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address(post++fresh++warm))(table_address r) ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto.
Qed.
End QapX.

Module QakI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import Qgo Qa3.
Import QDC.
Import QapX.
Theorem block_mark_keeps_account_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->linked_account_reads s tx ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->linked_account_reads t tx.
Proof.
intros G C M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Field:gas_cell en bs(record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(account_reads_frame fin t tx Exit).
exact(block_set_keeps_tx_index en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(account_reads_frame s en tx Entry C) Field Me T K V Body).
Qed.
End QakI.

Module Qbu0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import QamZ.
Import Qh3.
Lemma linked_cache_block_words {F}(s t:state 64 F)hp stop (bs:word 64) tx buf:
linked_code_cache s tx buf ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->
w2n bs<=w2n buf ->w2n bs<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->linked_code_cache t tx buf.
Proof.
intros(h & item & H & (D & G) & R & Width & Lo) Ptr New Grow End Bbuf Btx Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact G| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split;[|exact(conj Width Lo)];apply(widen_truncate_row t hp stop item Grow).
apply(truncate_row_segments s t hp item R Dom Byte);intros b len a Seg [L E].
pose proof R as((Base & Wi & Stride & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Roof).
pose proof Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Layout & _);destruct Layout as((F0 & N0 & O0) & K0 & K1 & _).
apply Keep;[destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]|];lia.
Qed.
End Qbu0.

Module QaNT.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import Qa3.
Import Q8c.
Import QLD QLt QDC.
Import Qgo.
Import QhW QWN Qam.
Theorem read_indexes_key_copy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=block_key_address bs in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t (w2n buf)52 ->read_indexes t bs tx.
Proof.
intros buf Tables Idx Lo End G D B W.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & Rest).
apply(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Idx H);try assumption.
- unfold heap_ptr_at;now rewrite G.
- lia.
- unfold gas_cell;apply W;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply W;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg [L E].
assert(Key:message_table_regions bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold segment_apart in Away;apply W;lia.
Qed.
Theorem read_indexes_block_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->read_indexes t bs tx.
Proof.
intros Tables Idx H Ptr Grow D B W.
pose proof Tables as(h & old & fresh & warm & Eq & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & Rest).
unfold heap_ptr_at in Eq;rewrite H in Eq;injection Eq as <-.
apply(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Ptr Grow D B).
- unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg [L E].
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(FloorB & Size & Roof).
assert(P:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
Qed.
End QaNT.

Module Qang.
Import Qbd Q1y Qaw Qam.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcn.
Import QFD QaH Qsf Qbu0.
Import QhW QaNT.
Theorem runtime_witness_read_indexes input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->read_indexes en bs tx ->linked_code_cache en tx buf ->w2n bs<=w2n buf ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
runtime_message_tables last bs pl rows n bo arr tx log builder msg fence first /\linked_code_cache last tx buf /\read_indexes last bs tx.
Proof.
intros D start Sys Site U P G Idx Cache Bbuf Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post QG.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
split.
- apply(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- split;[exact(linked_cache_block_words en last hp next bs tx buf Cache Hp H (proj1 Span) ltac:(lia) Bbuf ltac:(lia) Dom Byte Old)|exact(read_indexes_block_words en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H (proj1 Span) Dom Byte Old)].
Qed.
End Qang.

Module QVp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg QIE Qb0 Qaw.
Import Qd1 QQB QWN.
Import Qsf.
Import Qy9.
Import Qa3 QjZ.
Import QLD Q8c.
Import QDC Qgo QLt.
Theorem heap_block_read_returns_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->heap_block_read s bs key ->
mapped s ->has_word s(strlit "addr")key ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t /\linked_block_index t bs.
Proof.
intros R Tables(hp & item & Ptr & Slot & Row & Size & Pos) M K Run.
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en bs 72=Word(table_address item))
by(change(gas_cell(state_frame en)bs 72=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(runtime_relative_set en fin bs pl rows n bo arr tx log builder msg fence first block_fields account_index_table item hp key (n2w 1)rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables) Member Field (truncate_row_frame s en hp item Entry Row) Pe Al Limit Pos Me T Key V Body)
as(stop & target & Hp & Span & Addr & Sz & Done & Rt & Keep).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Rt]|].
apply(block_index_frame fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D & Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(state_frame en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold gas_cell in *;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(state_frame en)(bs+n2w 72)%w=Word(table_address item));rewrite Entry;exact Slot.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.

Qed.
Lemma forget_account_read_position {F}initial(s:state 64 F)tx key:heap_account_read initial s tx key ->linked_account_reads s tx.
Proof. intros(h & q & H & S & R & Sz & _);exists h,q;auto 7. Qed.
Lemma forget_block_read_position {F}(s:state 64 F)bs key:heap_block_read s bs key ->linked_block_index s bs.
Proof. intros(h & q & H & S & R & Sz & _);exists h,q;auto 7. Qed.
End QVp.

Module QWO.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import Qcn.
Import QER Qyy Qe3 Qfg Q4b QhF Qe0 Qam.
Import QFu QaH Qgo Qy9 Qsf Qg6.
Import QDC QhW QakI Qang.
Import QLD QVp.
Theorem heap_prestate_read_indexes input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R st ->linked_account_reads st tx ->heap_block_read st bs target ->linked_code_cache st tx buf ->w2n bs<=w2n buf ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->R last /\linked_code_cache last tx buf /\read_indexes last bs tx.
Proof.
intros D start Sys Site U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply runtime_msg_state_frame;[exact Eq|exact Tables]|exact(conj(linked_cache_state_frame st last _ _ Eq Cache)(read_indexes_state_frame st last _ _ Eq(conj Acc(forget_block_read_position st bs target Block))))].
- pose proof(runtime_msg_state_frame st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(heap_block_read_returns_index en fin bs pl rows n bo arr tx log builder msg fence first target v Re(heap_block_read_frame st en bs target Entry Block) Me Key Mark)as(Rf & Bf).
pose proof(block_mark_keeps_account_index en fin bs pl rows n bo arr tx log builder msg fence first v Re (account_reads_frame st en tx Entry Acc) Me Mark)as Af.
pose proof(block_account_mark_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(linked_cache_state_frame st en _ _ Entry Cache) Me Mark)as Cf.
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(runtime_witness_read_indexes input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P (runtime_msg_state_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(read_indexes_state_frame fin before _ _ Next(conj Af Bf))(linked_cache_state_frame fin before _ _ Next Cf) Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Rw]|exact(conj(linked_cache_state_frame done_ last _ _ Exit Cw)(read_indexes_state_frame done_ last _ _ Exit Iw))].
Qed.
End QWO.

Module QdbZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import Qa3.
Import Q8c.
Import QLD QLt QDC.
Import Qgo.
Import QhW.
Theorem code_set_keeps_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->gas_cell s tx 40=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->read_indexes t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh code_row Tx Mem)as(pre & r & post & Ef & ((_ & Cell) & Size & _)).
change(gas_cell s tx 40=Word(table_address r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold gas_cell.
apply(W base len _ L Le End (proj1(apart_as_segments _ _)Away base len Own));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
apply(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp (proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)rs items ->List.In rw rs ->
leaf_table_slot s base(record_offset rw)(table_address q) ->List.In q((old++fresh)++warm) /\table_bytes q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(row_binding_member s owner rs items rw Bind Member)as(p & actual & z & Eq & ((_ & Sc) & Wi & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\table_bytes q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find account_index_table _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto) Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find (Build_record_table 8 20 24 32) _ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto) Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq & Width).
assert(Ne:table_address r<>table_address q)by(intro Eq;pose proof(reusable_address_unique s hp hp r q Ready(proj1 Row)Eq)as ->;change(table_bytes q=52)in Size;lia).
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End QdbZ.

Module Qdb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import Qa3.
Import Q8c.
Import QLD QLt QDC.
Import Qgo.
Import QhW.
Import QdbZ.
Lemma code_mark_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->mapped s ->
has_word s(strlit "k")key ->evaluate(mark_read_call 40 "k",s)=(None,t) ->read_indexes t bs tx.
Proof.
intros G I M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh code_row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Field:gas_cell en tx 40=Word(table_address item))by(change(gas_cell(state_frame en)tx 40=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(read_indexes_state_frame fin t bs tx Exit).
exact(code_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv (runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(read_indexes_state_frame s en _ _ Entry I) Field Me T K V Body).
Qed.
End Qdb0.

Module Qcvb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qbi QWN Qg6 Q47 QaH.
Import Qdb0 QhW QaNT.
Theorem runtime_get_code_read_indexes {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->read_indexes s bs tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
read_indexes t bs tx.
Proof.
intros buf R Tables Idx Lo Floor M Buf Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Bound:w2n buf+64<=w2n heap_limit)by lia.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(read_indexes_data s t _ _ Idx (f_equal snd Data) D B (f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(runtime_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al (conj (N.le_refl _) Lim) _ _ _ _ _).
- unfold heap_ptr_at;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ie:read_indexes en bs tx)by(apply(read_indexes_data s en _ _ Idx Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as(Gz & Around);
assert(Rentry:R entry)by(eapply (runtime_msg_state_frame en entry);[reflexivity|exact Re]);
pose proof(runtime_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Rz;
pose proof(read_indexes_key_copy entry z bs pl rows n bo arr tx log builder msg fence first Rentry (read_indexes_state_frame en entry _ _ eq_refl Ie) Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Iz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply (runtime_msg_state_frame z u);[unfold u;reflexivity|exact Rz]).
pose proof(code_mark_read_indexes u mid bs pl rows n bo arr tx log builder msg fence first buf Ru (read_indexes_state_frame z u _ _ eq_refl Iz) Mu Key Write)as Iend.
apply(read_indexes_data mid t _ _ Iend Gl);[rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))| |exact Mem].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)).
Qed.
End Qcvb.

Module QWZ.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 QGg Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 QO6 Qy9 Qsf Qg6.
Import QhW QaNT Qcvb.
Theorem ext_code_returns_indexes input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let buf:=block_key_address bs in
R ex ->linked_code_cache ex tx buf ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->
(forall mark after result rv,state_frame mark=state_frame ex ->has_word mark(strlit "addr")target ->
evaluate(mark_read_call 8 "addr",mark)=(None,after) ->linked_code_cache after tx buf ->
reached(function_body guestFn_ext_code_of)ex (after_account_mark(function_body guestFn_get_account_optional))after ->
evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
R result /\linked_code_cache result tx buf /\read_indexes result bs tx) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef /\linked_code_cache ef tx buf /\read_indexes ef bs tx.
Proof.
intros D start Sys Site R buf Tables C Order Key Prefix Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:R mark)by(eapply runtime_msg_state_frame;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
pose proof(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame ex mark _ _ Entry C) (or_introl eq_refl) eq_refl Mm Addr Mark)as Ca.
destruct(Prefix mark after result rv Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdd.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:R lookup)by(eapply(runtime_message_frame result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(linked_cache_older_words result lookup hp next tx buf Cr H Hn (proj1 Span) ltac:(lia) Dom Byte Old)as Ck.
destruct(runtime_get_code_tables lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ck (proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root) Buf Code)as(Rf & Cf).
pose proof(read_indexes_block_words result lookup bs pl rows n bo arr tx log builder msg fence first hp next Rr Ir H Hn (proj1 Span) Dom Byte (fun a _=>Old a))as Ik.
pose proof(runtime_get_code_read_indexes lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ik (proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root) Buf Code)as Ifin.
split;[eapply runtime_msg_state_frame;[exact Exit|exact Rf]|exact(conj(linked_cache_state_frame codefin ef _ _ Exit Cf)(read_indexes_state_frame codefin ef _ _ Exit Ifin))].
Qed.
End QWZ.

Module Qbhm.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import Qcn.
Import QER Qyy Qe3 Qfg Q4b QhF Qe0 Qam.
Import QFu QaH Qgo Qy9 Qsf Qg6.
Import QDC QhW QakI Qang.
Theorem high_prestate_read_indexes input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R st ->read_indexes st bs tx ->linked_code_cache st tx buf ->w2n bs<=w2n buf ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->R last /\linked_code_cache last tx buf /\read_indexes last bs tx.
Proof.
intros D start Sys Site U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[eapply runtime_msg_state_frame;[exact Eq|exact Tables]|exact(conj(linked_cache_state_frame st last _ _ Eq Cache)(read_indexes_state_frame st last _ _ Eq Idx))].
- pose proof(runtime_msg_state_frame st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(high_block_read_mark en fin bs pl rows n bo arr tx log builder msg fence first target v Re(block_index_frame st en bs Entry (proj2 Idx)) High Fit Me Key Mark)as(Rf & Bf).
pose proof(block_mark_keeps_account_index en fin bs pl rows n bo arr tx log builder msg fence first v Re (account_reads_frame st en tx Entry (proj1 Idx)) Me Mark)as Af.
pose proof(block_account_mark_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(linked_cache_state_frame st en _ _ Entry Cache) Me Mark)as Cf.
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(runtime_witness_read_indexes input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P (runtime_msg_state_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(read_indexes_state_frame fin before _ _ Next(conj Af Bf))(linked_cache_state_frame fin before _ _ Next Cf) Low Floor Read ltac:(lia))as(Rw & Cw & Iw).
split;[eapply runtime_msg_state_frame;[exact Exit|exact Rw]|exact(conj(linked_cache_state_frame done_ last _ _ Exit Cw)(read_indexes_state_frame done_ last _ _ Exit Iw))].
Qed.
End Qbhm.

Module QXa.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 QO6 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QhW Qbhm QWZ.
Theorem initialized_high_ext_read_indexes input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let buf:=block_key_address bs in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->w2n sponge_frontier<=w2n bs ->
R ex ->linked_block_index ex bs ->linked_account_reads ex tx ->linked_code_cache ex tx buf ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->
w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef /\linked_code_cache ef tx buf /\read_indexes ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
apply(ext_code_returns_indexes input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(high_account_read_mark mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(account_reads_frame ex mark tx Entry A) High Fit Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_block_index mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(block_index_frame ex mark _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(high_account_read_mark m z bs pl rows n bo arr tx log builder msg fence first target Rm (account_reads_frame after m tx Fm Aa) High Fit M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_block_index m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(block_index_frame after m _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
destruct(high_prestate_read_indexes input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys (reached_trans _ _ _ _ _ _ Site Where) U P Rz (conj Az Bz) Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 High Fit Read Time)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
Qed.
End QXa.

Module QXC.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 QO6 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Theorem initialized_heap_ext_read_indexes input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
let buf:=block_key_address bs in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->w2n sponge_frontier<=w2n bs ->
R ex ->heap_block_read ex bs target ->heap_account_read true ex tx target ->linked_code_cache ex tx buf ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef /\linked_code_cache ef tx buf /\read_indexes ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
apply(ext_code_returns_indexes input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(heap_account_read_mark true mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_account_read_frame true ex mark tx target Entry A) Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_heap_block mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_block_read_frame ex mark _ _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj(forget_account_read_position false after tx target Aa)(forget_block_read_position after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(heap_account_read_mark false m z bs pl rows n bo arr tx log builder msg fence first target Rm (heap_account_read_frame false after m tx target Fm Aa) M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_heap_block m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(heap_block_read_frame after m _ _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
destruct(heap_prestate_read_indexes input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys (reached_trans _ _ _ _ _ _ Site Where) U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 Read Time)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
Qed.
End QXC.

Module Qja.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Definition lookup_indexes {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\
linked_code_cache s tx(block_key_address bs) /\read_indexes s bs tx.
Definition lookup_key {F}(s:state 64 F)bs tx (addr:word 64):=
(w2n heap_limit<=w2n addr /\w2n addr+20<=dimword 64) \/(heap_account_read true s tx addr /\heap_block_read s bs addr).
Lemma lookup_indexes_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R & C & I) G D B;split;[eapply runtime_tables_data;eassumption|].
split;[eapply linked_cache_frame;[exact C|exact(f_equal snd G)|exact D|exact B|exact(f_equal fst G)]|exact(read_indexes_data s t _ _ I (f_equal snd G) D B (f_equal fst G))].
Qed.
Theorem initialized_lookup_indexes input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->
lookup_key ex bs tx target ->evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
lookup_indexes ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Site U P Time Floor (R & C & A & B) Order Key [(High & Fit)|(Ap & Bp)] Run.
- exact(initialized_high_ext_read_indexes input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R B A C Order Key High Fit Run).
- exact(initialized_heap_ext_read_indexes input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R Bp Ap C Order Key Run).
Qed.
End Qja.

Module Qbyd.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qaz Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qja Q8c Qb0.
Import QO5 QaNT Qd1 Qbi.
Theorem lookup_heap_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp addr:
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->lookup_key s bs tx addr ->heap_ptr_at s hp ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\lookup_key t bs tx addr.
Proof.
intros(R & Cache & Idx) Key Ptr G Dom Byte Keep.
pose proof R as(h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
split.
- split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp R Ptr Pt Al(conj(N.le_refl _)Lim));try assumption;now rewrite G|].
split;[exact(linked_cache_older_words s t hp hp tx _ Cache Ptr Pt (N.le_refl _)ltac:(lia) Dom Byte Keep)|exact(read_indexes_block_words s t bs pl rows n bo arr tx log builder msg fence first hp hp R Idx Ptr Pt (N.le_refl _) Dom Byte(fun a _=>Keep a))].
- destruct Key as[High|(A & B)];[now left|right].
assert(Carry:forall base off,w2n base+off+8<=w2n hp ->
(exists h item,heap_ptr_at s h /\leaf_table_slot s base off(table_address item) /\truncate_row s h item /\table_bytes item=20 /\first_read_key h item addr) ->
exists h item,heap_ptr_at t h /\leaf_table_slot t base off(table_address item) /\truncate_row t h item /\table_bytes item=20 /\first_read_key h item addr).
{ intros base off End (h & item & P & (D & Cell) & Row & Size & Pos);unfold heap_ptr_at in P;rewrite Ptr in P;injection P as <-.
exists hp,item;split;[exact Pt|split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[apply(truncate_row_segments s t _ _ Row Dom Byte)|exact(conj Size Pos)].
intros b len a Seg [_ Top];pose proof Row as((Base & Wi & Str & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & EndB);apply Keep;lia. }
exact(conj(Carry tx 8 ltac:(lia) A)(Carry bs 72 ltac:(lia) B)).
Qed.
End Qbyd.

Module Q6f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import Qj3.
Theorem transaction_read_mark_layout {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
forall k,List.In k setter_layout_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
intros k InK;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals(state_frame s))k);rewrite Exit,<-Entry.
exact(proj1(setter_layout_globals en fin hp ret Me Ptr Al Limit Body) k InK).
Qed.
End Q6f.

Module Qaav.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qja Q47 Q6f Qj3.
Local Opaque guestAst guest_table evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(linked_account_reads s tx /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/heap_account_read initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:state_frame t=state_frame s ->
account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A & Hi & Fit)|H];[left;exact(conj(account_reads_frame s t tx E A)(conj Hi Fit))|right;exact(heap_account_read_frame phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables [(A & Hi & Fit)|H] M Key Run.
- destruct(high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt & At).
split;[exact Rt|intros _;left;auto].
- destruct(heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt & Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End Qaav.

Module QaWq.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qja Q47 Q6f Qj3.
Local Opaque guestAst guest_table evaluate.
Import Qbhm QWO QVp.
Theorem optional_account_indexes input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
let buf:=block_key_address bs in lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->lookup_key ex bs tx target ->state_frame mark=state_frame ex ->has_word mark(strlit "addr")target ->
evaluate(mark_read_call 8 "addr",mark)=(None,after) ->linked_code_cache after tx buf ->
reached(function_body guestFn_ext_code_of)ex (after_account_mark(function_body guestFn_get_account_optional))after ->
evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
lookup_indexes result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf (Tables & C & Tx & Bx) Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qak.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High & Fit)|(A & B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(high_account_read_mark mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(account_reads_frame ex mark tx Entry A) High Fit Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_block_index mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(block_index_frame ex mark _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(high_account_read_mark m z bs pl rows n bo arr tx log builder msg fence first target Rm (account_reads_frame after m tx Fm Aa) High Fit M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_block_index m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(block_index_frame after m _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
destruct(high_prestate_read_indexes input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys (reached_trans _ _ _ _ _ _ Site Where) U P Rz (conj Az Bz) Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 High Fit Read Time)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
destruct(heap_account_read_mark true mark after bs pl rows n bo arr tx log builder msg fence first target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_account_read_frame true ex mark tx target Entry A) Mm Addr Mark)as(Ra & Aa).
pose proof(transaction_read_keeps_heap_block mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target (runtime_msg_state_frame ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(heap_block_read_frame ex mark _ _ Entry B)(or_introl eq_refl) Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- split;[eapply runtime_msg_state_frame;[exact Hit|exact Ra]|exact(conj(linked_cache_state_frame after result _ _ Hit Ca)(read_indexes_state_frame after result _ _ Hit(conj(forget_account_read_position false after tx target Aa)(forget_block_read_position after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(heap_account_read_mark false m z bs pl rows n bo arr tx log builder msg fence first target Rm (heap_account_read_frame false after m tx target Fm Aa) M2 K2 Write)as(Rz & Az).
pose proof(account_read_mark_keeps_code_cache m z bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame after m _ _ Fm Ca) (or_introl eq_refl) eq_refl M2 K2 Write)as Cz.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(transaction_read_keeps_heap_block m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm(heap_block_read_frame after m _ _ Fm Ba)(or_introl eq_refl) M2 K2 Write)as Bz.
destruct(heap_prestate_read_indexes input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys (reached_trans _ _ _ _ _ _ Site Where) U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia) Floor K3 Read Time)as(Rf & Cf & Ifin).
split;[eapply runtime_msg_state_frame;[exact Final|exact Rf]|exact(conj(linked_cache_state_frame last result _ _ Final Cf)(read_indexes_state_frame last result _ _ Final Ifin))].
}
Qed.
End QaWq.

Module QgK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qjf Qee QbL Qfd QaF QaO.
Import Qaj Qez Qim Qa4 Qiw QiD Qei QY QZ.
Import Qwm QAM Qf1 Qg0.
Import Q0Y Qmu Qeg QdM Qaq Qa6.
Import Qag Qc0 Qbz Qel Qct QiR QbE Qii.
Definition buffer_offset (i:N):=i=24 \/i=32 \/i=40.
Lemma buffer_fields_transfer {F}(s t:state 64 F)ev:
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->
(forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i) ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros Key Cells (fp & Ptr & Low & Len & Fit);exists fp;unfold load_table;unfold gas_cell in Cells;rewrite Key,!Cells by(unfold buffer_offset;auto);exact(conj Ptr(conj Low(conj Len Fit))).
Qed.
Lemma buffer_data_transfer {F}(s t:state 64 F)ev:memory_globals t=memory_globals s ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof. intro E;apply buffer_fields_transfer;[rewrite(f_equal snd E:globals t=globals s)|intros;unfold gas_cell;rewrite(f_equal fst E:memory t=memory s)];reflexivity. Qed.
Lemma slot_buffer {F}(s t:state 64 F)f args p ls rt ev r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros Name M Ev Enter Run P.
destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *;pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i [24;32;40] ->gas_cell t ev i=gas_cell s ev i).
{ intros i In;assert(Away:forall j,List.In j mark_safe_slots ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(frame_slots_separate p en ev _ _ _ (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en _ (proj1 M) Safe (p,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run). }
assert(Keys:forall k,List.In k (List.map strlit ["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(preserves_key_sound k 5 f ((proj1(forallb_forall _ _))Q f (member_name_in _ _ Name)) vs p ls rt L en t r (proj1 M) Run). }
apply(buffer_fields_transfer s t ev);[apply Keys;cbn;auto|intros i I;apply Keep;destruct I as[->|[->| ->]];cbn;auto|exact P].
Qed.
Lemma pop_buffer {F}(s t:state 64 F)ev r:mapped s ->frame_record ev ->active_child s ev ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Ev Run Flow P;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(gas_cell s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read s ev 16 sp Ev);[apply(scalar_frame_access s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(stack_pop_frame s t ev sp rv Ev Read Run)as(Gl & _ & Rest).
apply(buffer_fields_transfer s t ev);[now rewrite Gl| |exact P].
intros i I;unfold gas_cell;apply Rest;intro Eq;apply offset_equal in Eq;unfold buffer_offset in I;change(dimword 64)with 18446744073709551616 in *;intuition lia.
- exact(buffer_data_transfer s t ev(pop_exception_memory s t tag ex (proj1 M) Run)P).
Qed.
Lemma push_buffer {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Ev Stack Width Run Flow P.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,buffer_offset i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold buffer_offset in I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,buffer_offset i ->away_stack_fields ev(ev+n2w i)%w).
{ intros i I j [<-|[<-|[<-|[]]]] E;unfold buffer_offset in I;apply offset_equal in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(buffer_fields_transfer s t ev);[| |exact P].
{ refine(full_globals_sound _ _ (preserves_key_sound _ 6) (function_body guestFn_stack_push) _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold gas_cell;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) _ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End QgK.

Module QaQD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qbi QWN Qg6 Q47 QaH.
Theorem runtime_get_code_high {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a High.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Bound:w2n buf+64<=w2n heap_limit)by lia.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(runtime_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al (conj (N.le_refl _) Lim) _ _ _ _ _).
- unfold heap_ptr_at;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as(Gz & Around);
assert(Rentry:R entry)by(eapply (runtime_msg_state_frame en entry);[reflexivity|exact Re]);
pose proof(runtime_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Rz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply (runtime_msg_state_frame z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(transaction_read_mark_high u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write a High).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
Import Qaq QgK.
End QaQD.

Module QbPp.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qja Q47 Q6f Qj3.
Local Opaque guestAst guest_table evaluate.
Import Qaav QaWq QaQD QTa.
Import QgK Qct QdM Qaq QsG.
Example ext_keeps_frame_pointer:keeps_key frame_ptr_key leaves_frame_ptr(function_body guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
End QbPp.

Module QciJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qax QcD QLF QiU QGH QaT Qat QU.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition normal_or_return (r:option(result 64)) :=
match r with None|Some(panSem.Return _)=>True | _=>False end.

Import Qau.
Theorem validate_items_returns_mark {F}(s t:state 64 F)sp v:
code s=guest_table ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(function_body guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp).
Proof.
intros C Ptr E.
unfold function_body in E;cbn [guestFn_rlp_validate_items body] in E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite C in L.
destruct (mark_result pc ls rt s z sp mark L Ptr Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (zero & y & [= <-] & Body & ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set (start:=entry) in *;set (h:=handler) in * end.
assert (No:forall (a b:state 64 F) v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct (caught_call_exit _ _ _ _ _ _ a b _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ No Body) as (middle & Hand & Tail).
destruct (caught_call_exit _ _ _ _ _ _ start middle _ Hand I) as (vs & body0 & ls0 & sh & result0 & parsed & A & L0 & Run & _ & ->).
assert(Cp:code parsed=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
assert (NoR:forall (a b:state 64 F) v,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word start (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn [extra.OPT_MMAP eval set_locals locals] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_locals code] in Look;rewrite Cp in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
pose proof (return_zero_state _ _ _ Finish) as Final. subst y.
change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QciJ.

Module Q8Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbV QT Qah QdS QQ QciJ QN.

Local Opaque evaluate guest_table.

Definition scratch_key:=strlit "scratch_ptr".
Definition scratch_value(sp:word 64)(g:fmap mlstring(panSem.v 64)):=FLOOKUP g scratch_key=Some(ValWord sp).
Lemma scratch_unrelated sp g k v:safe_destination Global k=true ->scratch_value sp g ->scratch_value sp(g |+ (k,v)).
Proof. intros Ok V;apply bool_decide_spec in Ok;unfold scratch_value,scratch_key in *;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || tauto. Qed.
Definition scratch_pure_names:=List.map strlit ["acct_empty";"acct_new";"alloc";"get_code";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_fail";"rlp_item_header";"rlp_item_total_unchecked";"rlp_read_length";"scratch_mark";"sk_make";"trap_with";"trie_lookup";"trie_walk";"ws_account_leaf";"ws_get_code"].
Definition scratch_pure f:=existsb(fun g=>bool_decide(f=g))scratch_pure_names.
Example scratch_pure_closed:forallb(Qah.entry_ok scratch_key scratch_pure)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition scratch_seed f:=bool_decide(f=strlit "rlp_validate_items") ||scratch_pure f.
Lemma scratch_seed_env {F} sp:@credit_env(scratch_value sp) F scratch_seed.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold scratch_seed in Q;apply orb_true_iff in Q as[V|Pure].
- apply bool_decide_spec in V;subst f.
assert(Fn:FLOOKUP guest_table(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_validate_items,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(validate_items_returns_mark (set_locals ls s)t sp v (proj1 M) S E).
- destruct(FLOOKUP guest_table f)as[[args [b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold scratch_value in *;rewrite(run_keeps_key _ _ scratch_pure_closed (_,set_locals ls s)(proj1 M)(lookup_guest_entry _ _ _ _ _ _ scratch_pure_closed Decl Pure) _ _ E);exact S.
Qed.
Definition scratch_rlp_helpers:=List.map strlit ["rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_list_to_slices"].
Definition scratch_rlp:=Eval vm_compute in fold_left add_arena_routine scratch_rlp_helpers scratch_seed.
Lemma scratch_rlp_env {F} sp:@credit_env(scratch_value sp) F scratch_rlp.
Proof. exact(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) scratch_rlp_helpers scratch_seed (scratch_seed_env sp)). Qed.
End Q8Q.

Module Qara.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaV QmK Qp2 QgG Qay QnQ Qq4 Qan QbR Qe8 QeU Qad Qaf QbG Qcx.
Import QT Qbm QU QhL QgZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QrF Qu5 QAg Qy8 Qh8 Qbc Qau QaT Qnt Qdj Qbo Qao QaI QaM QaG.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qu5 Q8t.
Import Qse QbFB QpE Qapm Qp8 Qjw Qm1 Qa4 QbC QaG Qax Qnt Qbt.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.
Import Q8Q QchB QdS QbV Qau QaT.
Lemma caught_scratch_global {F}(s t:state 64 F)sp r:
mapped s ->scratch_value sp(globals s) ->evaluate(caught_item,s)=(r,t) ->launch_flow r ->
r=None /\scratch_value sp(globals t).
Proof.
intros M Ptr E Flow;pose proof(proj1 M)as C.
unfold caught_item,catch_rlp_code in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b [ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as <- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
split;[reflexivity|rewrite C in L;exact(scratch_rlp_env sp (strlit "rlp_decode_fully") eq_refl vs b ls sh L (dec_clock s) z v M Ptr Body)].
- destruct(bool_decide _)in E.
+ destruct(FLOOKUP _ _)in E;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
exfalso;eapply fail_has_no_flow;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C).
+ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(safe_caught_callee_sound 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _ (or_introl eq_refl)) _ _ _ _ L (set_locals ls(dec_clock s)) z _ C Body).
Qed.
Example decoder_tail_scratch_check:arena_check scratch_rlp account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decoder_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(decoder_body,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Ptr E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & _ & E1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E1)as(y & z & _ & E2 & ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(en:=st)in * end.
change(evaluate(Seq caught_item account_tail,en)=(Some(panSem.Return v),z))in E2.
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite fix_clock_evaluate in E2.
destruct(evaluate(caught_item,en))as[[r|]mid]eqn:Call.
- injection E2 as -> <-;destruct(caught_scratch_global en mid sp _ M Ptr Call Logic.I)as[Bad _];discriminate Bad.
- destruct(caught_scratch_global en mid sp _ M Ptr Call Logic.I)as[_ V].
exact(credit_check_sound _ (scratch_unrelated sp) _ (scratch_rlp_env sp) _ decoder_tail_scratch_check mid z _ (mapped_preserved _ _ _ _ Call M) V E2 Logic.I).
Qed.
End Qara.

Module QahU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbV QT Qse Qara QdS QQ Q8Q QN.

Local Opaque evaluate guest_table.

Definition ext_scratch_seed f:=bool_decide(f=strlit "decode_account_from_leaf") ||scratch_pure f.
Lemma ext_scratch_seed_env {F} sp:@credit_env(scratch_value sp) F ext_scratch_seed.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold ext_scratch_seed in Q;apply orb_true_iff in Q as[D|Pure].
- apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(decoder_returns_scratch (set_locals ls s)t sp v M S E).
- exact(scratch_seed_env sp f (proj2(orb_true_iff _ _)(or_intror Pure)) vs pc ls sh L s t v M S E).
Qed.
Definition ext_scratch_helpers:=List.map strlit ["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account"].
Definition ext_scratch_calls:=Eval vm_compute in fold_left add_arena_routine ext_scratch_helpers ext_scratch_seed.
Example ext_scratch_check:arena_check ext_scratch_calls(function_body guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ext_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) ext_scratch_helpers ext_scratch_seed (ext_scratch_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ ext_scratch_check s t _ M Sp Run Logic.I).
Qed.
End QahU.

Module QbKD.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qja Q47 Q6f Qj3.
Local Opaque guestAst guest_table evaluate.
Import Qaav QaWq QaQD QTa.
Import QgK Qct QdM Qaq QsG.
Import QbPp QahU Q8Q Qcu QbL QaK Qk1.
Definition ext_full_calls f:=scratch_pure f ||existsb(fun g=>bool_decide(f=g))(List.map strlit["_rlp_validate_items_body";"decode_account_from_leaf";"ext_code_of";"get_account";"get_account_optional";"get_pre_state_account_optional";"rlp_decode_fully";"rlp_item";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"rlp_validate_items";"scratch_alloc";"scratch_release";"ws_get_account_optional"]).
Definition live_keys:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Example ext_live_keys:forallb(fun k=>forallb(Qah.entry_ok k ext_full_calls)(functions guestAst) &&keeps_key k ext_full_calls(function_body guestFn_ext_code_of))live_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ext_returns_placement {F}(s t:state 64 F)ev rec v:
mapped s ->startup_stack s ev rec ->child_arena s rec ->
(forall i,i<280 ->gas_cell t ev i=gas_cell s ev i) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->startup_stack t ev rec /\child_arena t rec.
Proof.
intros M (Active & Cont & (w & Empty) & base & height & cap & fp & top & B & H & C & Hc & Cf & Bl & Br & Top & Fp & Low & Ord & Bound) (fp' & sp' & Fp' & Sp' & Fit) Fields Run.
assert(G:forall k,List.In k live_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))ext_live_keys k In)as Checks;apply andb_true_iff in Checks as[Closed Check];exact(run_keeps_key _ _ Closed (_,s)(proj1 M)Check _ _ Run). }
assert(Pt:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top))by(exact(ext_returns_scratch s t top v M Top Run)).
rewrite Top in Sp';injection Sp' as <-.
assert(Ft:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite G;[exact Fp|unfold live_keys;cbn[List.In List.map];tauto]).
rewrite Fp in Fp';injection Fp' as <-.
split;[|exists fp,top;auto].
unfold startup_stack,active_child;split;[rewrite G;[exact Active|left;reflexivity]|split;[rewrite G;[exact Cont|right;left;reflexivity]|split]].
- exists w;rewrite G;[exact Empty|right;right;left;reflexivity].
- exists base,height,cap,fp,top;rewrite !Fields by lia;repeat split;tauto.
Qed.
End QbKD.

Module Qb8V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qaw Qa7.
Import Qcn.
Import Qyy Qam.
Import Qf7 Qqf Qg6 QqE Qzw Qc6 QTD Qaq QbE Qbg.
Import QaH QWN QO6.
Theorem runtime_code_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret floor child account storage:
let buf:=block_key_address bs in mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
frame_record child ->child_access_rows s floor child account storage ->child_message_links s child msg ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,child_access_rows t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data) Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(runtime_tables_data s en bs pl rows n bo arr tx log builder msg fence first G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(child_message_links_frame s en child msg(f_equal fst Before)Links)as Le.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
destruct(key_buffer_child_rows entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage (runtime_msg_state_frame en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)(child_access_rows_frame en entry _ _ _ _ eq_refl Re) Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as(Rz & Lz);
pose proof(runtime_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first (runtime_msg_state_frame en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0) Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(runtime_msg_state_frame z u bs pl rows n bo arr tx log builder msg fence first eq_refl Gz0)as Runtime.
pose proof(child_access_rows_frame z u _ _ _ _ eq_refl Rz)as Ru.
destruct(rebase_child_rows u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru (proj1 Lz)(proj2 Lz))as(h & H & Al & Lim & R).
pose proof(transaction_read_mark_child_rows u mid bs pl rows n bo arr tx log builder msg fence first h child account storage (Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz) ltac:(cbn;tauto) Key Write)as Rm.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qb8V.

Module QapY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import Qkq Qaw.
Theorem transaction_read_mark_owned {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first row name key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
forall b len a,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->
contained_word b len a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bound).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & ListEq & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(returning_mark_read s t _ name tx (table_address item)key (proj1 M) TG Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bound b len Own)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(reusable_set_segment en fin hp item key (n2w 1) ret Re Ptr Limit Me T Key V Body b len a Low Size End (proj1(apart_as_segments _ _)Apart b len Own)Cell).
Qed.
End QapY.

Module Qaut.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qaw Qa7.
Import Qcn.
Import Qyy Qam.
Import Qf7 Qqf Qg6 QqE Qzw Qc6 QTD Qaq QbE Qbg.
Import QaH QWN QO6.
Import Qar Qjd Qb0 QaX Qef Q47 QapY.
Lemma truncate_row_raise_bound {F}(s:state 64 F)hp next r:
truncate_row s hp r ->w2n hp<=w2n next ->truncate_row s next r.
Proof.
intros((Base & Wi & Str & Rep) & Shape) Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(reusable_contents_frame s s hp next _ _ _ (table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma child_rows_raise_bound {F}(s:state 64 F)hp next child a b:
child_access_rows s hp child a b ->w2n hp<=w2n next ->child_access_rows s next child a b.
Proof.
intros(A & B & Wa & Wb & Ra & Rb & Sep) Le.
exact(conj A(conj B(conj Wa(conj Wb(conj(truncate_row_raise_bound s hp next a Ra Le)(conj(truncate_row_raise_bound s hp next b Rb Le)Sep)))))).
Qed.
Lemma two_region_links {F}(s t:state 64 F)child msg (fence first:word 64):
frame_record child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
(forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->
child_message_links s child msg ->child_message_links t child msg.
Proof.
intros(Hi & Fit & Al) Lo End Above Below Links.
assert(C:forall i,i<280 ->load_table(memory t)child i=load_table(memory s)child i).
{ intros i Small;unfold load_table;f_equal;apply Above;rewrite frame_slot_offset by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Small;unfold load_table;f_equal;apply Below;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
unfold child_message_links in *;rewrite !C,!B by lia;exact Links.
Qed.
Theorem transaction_mark_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key child:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->has_word s(strlit name)key ->
evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->frame_record child ->child_message_links s child msg ->child_message_links t child msg.
Proof.
intros R Member M Key Run Fr Links;pose proof R as(h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _).
apply(two_region_links s t child msg fence first Fr Fence Msg);[| |exact Links].
- exact(transaction_read_mark_high s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run).
- intros a Lo End;exact(transaction_read_mark_owned s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run fence (w2n first-w2n fence) a (or_intror(conj eq_refl eq_refl)) ltac:(unfold contained_word;lia)).
Qed.
End Qaut.

Module Qcvc.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qja Q47 Q6f Qj3.
Local Opaque guestAst guest_table evaluate.
Import Qaav QaWq QaQD QTa.
Import Qf7 Qc6 Qb8V Qaut QqE QbE Qaq QOE Qqf.
Lemma ordered_region_links {F}(s t:state 64 F)child msg (fence first:word 64):
frame_record child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
(forall a,w2n child<=w2n a ->memory t a=memory s a) ->
(forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->
child_message_links s child msg ->child_message_links t child msg.
Proof.
intros(Hi & Fit & Al) Lo End Above Below Links.
assert(C:forall i,i<280 ->load_table(memory t)child i=load_table(memory s)child i).
{ intros i Small;unfold load_table;f_equal;apply Above;rewrite frame_slot_offset by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Small;unfold load_table;f_equal;apply Below;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
unfold child_message_links in *;rewrite !C,!B by lia;exact Links.
Qed.
End Qcvc.

Module Q2f.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qja Q47 Q6f Qj3.
Local Opaque guestAst guest_table evaluate.
Import Qaav QaWq QaQD QTa.
Import QgK Qct QdM QsG.
Import QbKD QbPp QahU Qcu Qk1.
Import Qrd Qkr Qeg Qf7.
Import Qcvc QbE Qaq.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=
w2n bs<=w2n(load_table(memory s)msg 152) /\w2n bs<=w2n(load_table(memory s)msg 160).
End Q2f.

Module Qdb1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qal5 QacO QeN QTs Qj3 Qs3 QaH Qh3 Qae Qbi QaX.
Import QcE QaD QcS.
Import Qof Qah2 QIE Qbff.
Import Qpg Qbhf.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qct QgK QsG Q1G Qaqv.
Theorem first_warm_account_setup_high {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first value ret:
frame_record ev ->frame_record root ->mapped s ->
let tab:=load_table(memory s)ev 168 in
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
root_known_empty s tab ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab ((hp0 & fp & top & Ptr & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) Zero Tab Val Run.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=tab)by(unfold tab;congruence).
assert(Field:gas_cell s msg 152=panSem.Word tab)by(unfold tab;rewrite Av;apply load_cell_word).
pose proof(runtime_message_empty_set s t bs pl rows n bo arr tx log builder msg fence first warm_fields (Build_record_table 152 20 24 4) tab value ret Tables (or_introl eq_refl) Field M Tab Zero Val Run)as(New & Regions & High).

exact High.
Qed.
Theorem positioned_warm_set_with_room_high {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
frame_record ev ->frame_record root ->mapped s ->
let tab:=load_table(memory s)ev 168 in
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
table_insertion_space s tab ->warm_key_position s tab key ->w2n key+20<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab ((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) Space HighKey Fit Tab K V Run.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=tab)by(unfold tab;congruence).
assert(Field:gas_cell s msg 152=panSem.Word(table_address a))by(rewrite Addr;unfold tab;rewrite Av;apply load_cell_word).
rewrite <-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
assert(Sep:separated_query(table_address a)(array_order(table_arrays_at a))(array_capacity(table_arrays_at a))key(table_bytes a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite <-Addr in Rel. destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold key_above_table;change(w2n(array_order(table_arrays_at a))+(array_capacity(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite <-Wa in Fit;pose proof(public_separated_key_frame s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
assert(High:forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold contained_word;lia].
apply(proj1(apart_as_segments(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width [-> ->] Seg;right;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }

exact High.
Qed.
Theorem relative_warm_set_high {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
frame_record ev ->frame_record root ->mapped s ->
let tab:=load_table(memory s)ev 168 in
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
warm_relative_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab ((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) (start & Start & Rel) Tab K V Run.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=tab)by(unfold tab;congruence).
assert(Field:gas_cell s msg 152=panSem.Word(table_address a))by(rewrite Addr;unfold tab;rewrite Av;apply load_cell_word).
rewrite <-Addr in Tab,Rel;unfold heap_ptr_at in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold contained_word;lia].
apply(proj1(apart_as_segments(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width [-> ->] Seg;right;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }

exact High.
Qed.
End Qdb1.

Module QcMz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qbx QaA Qfx QhI QaD Qaj.
Import QaqL QOD.
Import Q1G Qaqv Qal5.
Import Q3o Qct QgK.
Import Qdb1 Qae.
Theorem warm_account_high {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:
frame_record child ->frame_record root ->mapped s ->
message_setup_state s child rec root bs pl rows n bo arr tx log builder msg fence first ->
supported_warm_entry s child ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=load_table(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(scalar_frame_access s child 168 M Fr);[lia|reflexivity]).
pose proof(load_cell_word s child 168)as Slot.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:message_setup_state en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(message_setup_same s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:forall addr,w2n heap_limit<=w2n addr ->memory fin addr=memory en addr).
{ destruct Empty as[Z|[(Space & addr & Addr & High & Fit)|(addr & Addr & Relative)]].
- exact(first_warm_account_setup_high en fin child rec root bs pl rows n bo arr tx log builder msg fence first (Word(n2w 1)) rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
exact(positioned_warm_set_with_room_high en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr (n2w 1) rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
exact(relative_warm_set_high en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr (n2w 1) rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
intros addr High;rewrite(f_equal (@memory _ _)FrT:memory t=memory fin);exact(Post addr High).
Qed.
End QcMz.

Module Qbry.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qbx QaA Qfx QhI QaD Qaj.
Import QaqL QOD.
Import Q1G Qaqv Qal5.
Import Q3o Qct QgK.
Import QcMz QsG Qae.
Theorem warm_account_buffer {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:
frame_record child ->frame_record root ->mapped s ->
message_setup_state s child rec root bs pl rows n bo arr tx log builder msg fence first ->
supported_warm_entry s child ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
placed_frame_buffer s child ->placed_frame_buffer t child.
Proof.
intros Fr Root M Live Key Run;apply(buffer_fields_transfer s t child).
- exact(unchanged_frame_pointer (function_body guestFn_warm_address)s t _ (proj1 M) ltac:(vm_compute;reflexivity)Run).
- intros j I;unfold gas_cell;apply(warm_account_high s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Key Run).
destruct Fr as(Low & Roof & _);change(scratchStart<=w2n(child+n2w j)%w);change(w2n child+280<=2965299200)in Roof;unfold buffer_offset in I;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qbry.

Module Qami.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QaL Qbu Qqp.
Import Qrd Qan Qbt.
Import QbG Q7f Q4R Qxc Q2X Qbo Qb5 Qaj.
Import Qxn Q9u Qbp QmM.
Import Q3o Q8x Qcf.
Import Qwx QWM.
Import QRT QEC.
Import Qbx Qf1 Q2Y Q1G Qba Qa6.
Import Q7g Qacq.
Import QYt Qbry QgK Qct QiH.
Lemma delegated_warm_buffer {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->has_word s(strlit "code_address")key ->warm_relative_key s(load_table(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Root P Live Word Key E Buf;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(buffer_data_transfer z t ev (f_equal (@memory_globals _)Frame)).
apply(warm_account_buffer en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run|exact Buf].
Qed.
Theorem priced_gate_buffer {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->priced_address s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word s(strlit "code_address")key) ->
evaluate(delegation_gate,s)=(None,t) ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E Buf.
change(evaluate(If (Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm) panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;exact Buf.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(delegation_charge_key s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
assert(Bm:placed_frame_buffer mid ev).
{ destruct(returning_local_call s mid None _ _ C)as(p & ls & rt & rv & z & Enter & Call & Frame & _).
apply(buffer_data_transfer z mid ev(f_equal (@memory_globals _)Frame)).
exact(slot_buffer s z (strlit "charge_gas") _ p ls rt ev _ eq_refl M (proj1(proj1(proj2(proj2 Live)))) Enter Call Buf). }
refine(delegated_warm_buffer mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key (mapped_preserved _ _ _ _ C M) Fr Root Pm _ At E Bm).
unfold has_word;now rewrite L.
Qed.
End Qami.

Module Qm8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qk4 Qj6.
Import QgK Qct Qcu.
Definition buffered_stack {F}(s:state 64 F)ev rec:=startup_stack s ev rec /\placed_frame_buffer s ev.
Lemma buffered_same_data {F}(s t:state 64 F) ev rec:memory_globals t=memory_globals s ->buffered_stack s ev rec ->buffered_stack t ev rec.
Proof. intros E(S & B);split;[exact(startup_stack_data s t ev rec E S)|exact(buffer_data_transfer s t ev E B)]. Qed.
Theorem buffered_phrase {F}p(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)p=true ->mapped s ->frame_record ev ->
buffered_stack s ev rec ->evaluate(p,s)=(r,t) ->launch_flow r ->buffered_stack t ev rec.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>buffered_stack x ev rec).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(buffered_same_data x y ev rec E)).
refine(checked_effects_sound p s P Transport _ (checked_function_invocation p s P Transport stack_effect _ M fuel) M p Static s r t (reached_root _ _) Live Run Flow).
- intros site f args Check Here x body ls rt o z Visit ((Ex & Cur & Empty & Sx) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key handler_global_keys ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f (effect_member f Check))as K.
exact(preserves_key_sound key 7 f K vs body ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
assert(Global:active_child z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold active_child;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w & Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:placed_stack z ev ->placed_frame_buffer z ev ->P z)by(intros St Buf;split;[unfold startup_stack;tauto|exact Buf]).
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ apply Finish;[exact(slot_helper_placed x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(slot_buffer x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
apply Finish;[exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Body Good)|exact(pop_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Good (buffer_data_transfer x _ ev eq_refl Gx))].
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args body ls rt (proj1 Mx) Enter)as(-> & Width).
apply Finish;[exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Good)|].
exact(push_buffer (set_locals ls(dec_clock x)) z ev o Mx Fr Ex Sx Width Body Good (buffer_data_transfer x _ ev eq_refl Gx)).
Qed.
End Qm8.

Module QLd.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QvS.
Import QvT.
Import QbM QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH Qks QjF.
Import Qdm Qbz QQ QBL Qkc QbL QZ.
Import QDN Qvd QsN Qev Qee QaU Qag Qac QbS.
Import Qaq QaC.
Local Opaque guestAst guest_table evaluate.
Import QBb QfC Q2d ProtectedGlobal Qah QqP QaY3 QU Qab Qae Qad Qul Qaw Qaj QQ.
Import Parameters.

Import Qjy Qct QbE Qa0c QaWh QaU Qa2F Qbl2 QfC Qev.
Lemma quiet_start_frame_pointer {F}(s t:state 64 F)child rec ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
quiet_system_message s child ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr").
Proof.
intros M Ev Cur Quiet Run.
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals before)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z child (Some(panSem.Return v)) M Ev Quiet Entry ltac:(discriminate) Body))as Same;injection Same as Mt Gt;rewrite Gt;split;[exact Cur|reflexivity].
- pose proof(quiet_prologue_data s en z child (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Quiet Entry ltac:(discriminate) Body)as Same.
destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
pose proof(eq_trans(f_equal (@memory_globals F) Hst) Same)as St;pose proof(f_equal snd St:globals st=globals s)as G.
assert(Cs:code st=guest_table)by exact Hcode.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite G.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite G.
destruct(handler_stops_pc st u child rec rv Cs V R Hand)as(_ & Cu & _).
assert(Key:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr")).
{ refine(full_globals_sound _ _ (preserves_key_sound _ 5) exception_fn _ st u _ Cs Hand);vm_compute;reflexivity. }
pose proof(f_equal (@memory_globals F) Res)as Fin;change(memory_globals before=memory_globals u)in Fin;injection Fin as Bm Bg;rewrite Bg;split;[exact Cu|rewrite Key,G;reflexivity]. }
destruct Pre as[R P];destruct(startup_tail_writes _ _ _ _ R Tail)as(Gl & _);injection End as _ G;now rewrite G,Gl.
Qed.
Lemma quiet_start_buffer {F}(s t:state 64 F)child rec ret:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->w2n rec+104<=w2n child ->quiet_system_message s child ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->placed_frame_buffer s child ->placed_frame_buffer t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(quiet_start_table_words s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_ & Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold placed_frame_buffer,load_table in *;rewrite !Fields by auto.
rewrite(quiet_start_frame_pointer s t child rec ret M Ev Cur Quiet Run);exact P.
Qed.
End QLd.

Module Qx9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qvv.
Import Qeg Qafm QgU Qcu.
Import lemmas.
Import Qm8 QgK Qjy Qct QLd QfH QJ1.
Lemma exception_buffer {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Empty Ev Cur Fr Gap Arg Run Buf.
destruct(exception_table_frame s t ev rec err rv M Empty Ev Cur Fr Gap Arg Run)as(_ & Keep).
apply(buffer_fields_transfer s t ev);[| |exact Buf].
- refine(full_globals_sound _ _ (preserves_key_sound _ 5) exception_fn _ s t _ (proj1 M) Run);vm_compute;reflexivity.
- intros i I;unfold gas_cell;apply Keep;unfold buffer_offset in I;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros j J E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Lemma buffered_frame_transfer {F}(s t:state 64 F)ev rec:state_frame t=state_frame s ->buffered_stack s ev rec ->buffered_stack t ev rec.
Proof. intro E;apply buffered_same_data;exact(f_equal (@memory_globals F) E). Qed.
Theorem buffered_handler_frame_call {F}(s t:state 64 F)ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->buffered_stack s ev rec ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->buffered_stack z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->buffered_stack t ev rec.
Proof.
intros Fetch M Fr Gap G Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(buffered_frame_transfer z (set_locals (locals s) z) ev rec eq_refl (Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(buffered_frame_transfer z entry ev rec eq_refl Pre)as((Ez & Cz & Bz & Sz) & Gz).
destruct(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
apply(buffered_frame_transfer u t ev rec End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(exception_buffer entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz).
Qed.
Theorem buffered_dispatch_step {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->buffered_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->buffered_stack t ev rec.
Proof.
intros Check Fetch M Fr Gap L Call;apply(buffered_handler_frame_call s t ev rec op Fetch M Fr Gap L);[|exact Call].
intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost [leaf|]]|]eqn:Path;try discriminate Check.
destruct(dispatch_route_sound _ _ _ Path (dispatch_entry s op) eq_refl)as(_ & Eq & _);rewrite Eq in Run.
eapply(buffered_phrase leaf (dispatch_entry s op) z ev rec fuel r Check M Fr (buffered_frame_transfer s (dispatch_entry s op) ev rec eq_refl L) Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qx9.

Module QB4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import QDQ Qmt Qeg QgU QDn Qok Qrk QpI Qcu QaH.
Import Qkr.
Import Qb3 Qx9 Qm8 QJ1 Qaj.
Definition active_buffered_frame {F}(s:state 64 F):=exists ev rec,frame_record ev /\w2n rec+104<=w2n ev /\buffered_stack s ev rec.
Definition buffer_opcode_case {F}(s:state 64 F)(op:word 8):=
opcode_effect_check stack_effect 3 (w2w op)=true \/(pop_opcode(w2w op)=true /\eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0))).
Lemma active_buffer_transfer {F}(s t:state 64 F):state_frame t=state_frame s ->active_buffered_frame s ->active_buffered_frame t.
Proof. intros Eq (ev & rec & Fr & Gap & Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|exact(buffered_frame_transfer s t ev rec Eq Stack)]]. Qed.
Lemma checked_buffer_step {F}(s t:state 64 F)(op:word 8):buffer_opcode_case s op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->active_buffered_frame s ->
evaluate(frame_dispatch_call,s)=(None,t) ->active_buffered_frame t.
Proof.
intros Check Fetch M (ev & rec & Fr & Gap & Stack) Run;exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Check as[Static|(Pop & Empty)].
- exact(buffered_dispatch_step s t ev rec (w2w op) 3 Static Fetch M Fr Gap Stack Run).
- apply(buffered_handler_frame_call s t ev rec (w2w op) Fetch M Fr Gap Stack);[|exact Run].
intros z r Body Flow;pose proof(proj2(empty_pop_dispatch (dispatch_entry s(w2w op)) z _ r Pop eq_refl (proj1 M) Empty Body))as Eq.
exact(buffered_frame_transfer s z ev rec Eq Stack).
Qed.
End QB4.

Module QbBR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qk4.
Import QDW QD1 QDm QE6 Qm7 QcX QES Qa6 Qj6.
Import Qei QBe Qhz QgR QAv QdM QaI QaB Qa8.
Import asm.
Import lemmas.
Import Q7e Q3S QaT Qba Qc0 Qbz.
Import Qb05 QgU.
Import Qx9 Qm8 QgK.
Lemma buffered_stack_store {F}(s t:state 64 F)ev rec a e dst r:
frame_record ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
buffered_stack s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->
buffered_stack t ev rec.
Proof.
intros Fr Low High A Width ((V & C & B & Stack) & G) E.
destruct(bounded_store_effect a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia) ltac:(intros v Read;pose proof(Width v Read);lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite frame_slot_offset by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(buffer_fields_transfer s t ev);[now rewrite Gl| |exact G].
intros off I;unfold gas_cell;apply Keep;right;unfold buffer_offset in I;rewrite frame_slot_offset by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma stack_swap_buffered_return {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
buffered_stack s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
buffered_stack t ev rec.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
assert(Rd:forall k v,List.In k [8;16] ->gas_cell s ev k=panSem.Word v ->eval s(gas_load(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(frame_slot_read s ev k v Ev);[apply(scalar_frame_access s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(gas_load(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto) Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(gas_load(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(gas_load(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto) Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(swap_address(strlit "i"))=Some v3)in A3.
assert(Sa:has_word s2(strlit "stk")base)by(apply bind_same).
assert(Sh:has_word s2(strlit "sp")sp)by(apply bind_other;[discriminate|apply bind_same]).
assert(Si:has_word s2(strlit "i")i)by(unfold s2,s1;repeat apply bind_other;try discriminate;exact I).
rewrite(swap_address_value s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=swap_pointer base sp i);set(pb:=swap_pointer base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(swap_address(strlit "j"))=Some v4)in A4.
assert(Sj:has_word s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply bind_other;try discriminate;exact J).
assert(Sa3:has_word s3(strlit "stk")base)by(apply bind_other;[discriminate|exact Sa]).
assert(Sh3:has_word s3(strlit "sp")sp)by(apply bind_other;[discriminate|exact Sh]).
rewrite(swap_address_value s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(quad_setup_width _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(quad_setup_width _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(return_after_store _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(return_after_store _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(swap_pointer_bounds base sp i cap ev Gap Size Li)as(LoA & HiA);destruct(swap_pointer_bounds base sp j cap ev Gap Size Lj)as(LoB & HiB).
pose proof(buffered_stack_store s6 u ev rec _ _ pa None Fr ltac:(unfold pa;lia) HiA A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB) (buffered_frame_transfer s s6 ev rec eq_refl Live) WriteA)as Lu.
destruct(store_keeps_bindings _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(buffered_stack_store u z ev rec _ _ pb None Fr ltac:(unfold pb;lia) HiB B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA) Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;eapply(buffered_frame_transfer z);[reflexivity|exact Lz]|discriminate End].
Qed.
End QbBR.

Module QT3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qk4.
Import QDW QD1 QDm QE6 Qm7 QcX QES Qa6 Qj6.
Import Qei QBe Qhz QgR QAv QdM QaI QaB Qa8.
Import asm.
Import lemmas.
Import Q7e Q3S QaT Qba.
Import Qjw Qm1 QdU QB3 Qa1 Qc0 Qbz.
Import asm.
Import lemmas.
Import Qbrr Qx9 Qm8 QbBR QLc QB4.
Lemma swap_call_buffered_bounds {F}(s t:state 64 F)ev rec item sp r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
buffered_stack s ev rec ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
buffered_stack t ev rec.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(buffered_frame_transfer u (set_locals (locals s) u) ev rec eq_refl);exact(stack_swap_buffered_return en u ev rec (n2w 0) item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits (buffered_frame_transfer s en ev rec eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem op_swap_buffered {F}(s t:state 64 F)ev rec item r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->
buffered_stack s ev rec ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
buffered_stack t ev rec.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(buffered_phrase _ s x ev rec 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- pose proof(buffered_phrase _ s x ev rec 1 _ (push_charge_checked _) M Fr Live Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof Lx as((V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)) & _).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(buffered_frame_transfer x (empty_locals x) ev rec eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(swap_call_buffered_bounds x u ev rec item sp _ Mx Fr It Height Test Lx Swap Flow).
* pose proof(swap_call_buffered_bounds x u ev rec item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(buffered_phrase swap_end u t ev rec 1 r eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem swap_dispatch_buffer {F} b (s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
buffered_stack s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
buffered_stack t ev rec.
Proof.
intros Range O M Fr Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold QLc.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(op_swap_buffered en u ev rec _ result M Fr A Live Body G)as Lu.
exact(buffered_same_data u t ev rec End Lu).
Qed.
End QT3.

Module Qdb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qk4.
Import QDW QD1 QDm QE6 Qm7 QcX Qa8 QES Qa6 Qj6.


Import QgU Qeg Qbi QOS QaH Qf7 Qc6.
Import QgK Qm8.
Theorem immediate_suffix_buffered {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
buffered_stack s ev rec ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->buffered_stack t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;pose proof Live as((V & C & B & Stack) & G).
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:buffered_stack u ev rec).
{ split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(buffer_fields_transfer s u ev);[now rewrite Gl|intros i I;apply Upper;unfold buffer_offset in I;intuition lia|exact G]. }
pose proof(buffered_phrase immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
exact(buffered_same_data z t ev rec (eq_trans End Last) Lz).
Qed.
End Qdb2.

Module QUd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qk4.
Import QDW QD1 QDm QE6 Qm7 QcX Qa8 QES Qa6 Qj6.
Import Qa1 QhS QPY QSc QSv.
Import QB3 Qdb2 Qx9 Qm8.
Lemma immediate_body_buffered {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
buffered_stack s ev rec ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->
buffered_stack t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(buffered_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Live E Good).
- pose proof(buffered_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Hu:FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite(full_globals_sound (strlit "heap_ptr") _ (preserves_key_sound _ 4) (push_charge nbytes) eq_refl s u None (proj1 M) E);exact Hp. }
exact(immediate_suffix_buffered u t ev rec hp nbytes r (mapped_preserved _ _ _ _ E M) Fr A Size Hu Hi Lu Run Good).
Qed.
Theorem immediate_dispatch_buffered {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
buffered_stack s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
buffered_stack t ev rec.
Proof.
intros Range O M Fr Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(immediate_body_buffered en u ev rec hp _ result M Fr A Size Hp Hi (buffered_frame_transfer s en ev rec eq_refl Live) Body G)as Lu.
exact(buffered_same_data u t ev rec End Lu).
Qed.
End QUd.

Module QNF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbL QY Qeq Qc7 QoP QaK Qco QaS QJ Qaf Qaa QhT QbM Qbf QdL QaF QaO QbB Qca Qbz Qlu QBb Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qk4 QaU Qhp Qd8 Qaq QZ Qab Qmj Qc5 Qbf QiO QaB QDJ Qag QbO QdU.
Import Parameters.
Import QDQ Qmt Qeg QgU QDn Qok Qrk QpI Qcu QaH.
Import Qkr.
Import Qb3 Qx9 Qm8 QJ1 Qaj.
Import QB4 QT3.
Import QUd Qae.
Definition buffer_heap_bounded {F}(s:state 64 F):=exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n heap_limit.
End QNF.

Module Qdb3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qal5 QacO QeN QTs Qj3 Qs3 QaH Qh3 Qae Qbi QaX.
Import QcE QaD QcS.
Import Qof Qah2 QIE Qbff.
Import Qpg Qbhf.
Import Qbk QOS.
Import Qba QaA Qbjh QaA8 QlC Qa8 QcP Qbx Qaq.
Import Qbmc QNF Qct QgK.
Lemma allocated_copy_high {F}(s t:state 64 F) name src rest ret:
mapped s ->buffer_heap_bounded s ->
evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists u last,mapped u /\(forall addr,w2n heap_limit<=w2n addr ->memory u addr=memory s addr) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M (hp & Ptr & Ceiling) Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 M) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at s p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(returning_sequence (copy_twenty name src) rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(K:has_word before name hp)by apply bind_same.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(mapped_preserved _ _ _ _ Copy Mb)|split;[|split;[exact Keys|split;[exact Tail|now rewrite Exit]]]].
intros addr Above;rewrite(Kept addr);[exact(f_equal(fun m=>m addr)Mem)|right].
change(w2n stop<=scratchStart)in Limit;change(scratchStart<=w2n addr)in Above;lia.
Qed.
End Qdb3.

Module Qdb4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qal5 QacO QeN QTs Qj3 Qs3 QaH Qh3 Qae Qbi QaX.
Import QcE QaD QcS.
Import Qof Qah2 QIE Qbff.
Import Qpg Qbhf.
Import Qbk QOS.
Import QaA Qbjh QaA8 QlC Qa8 QcP Qbx Qaq.
Import Qbp Qbmc Qba Qxn.
Import Qacq QRT Q1G.
Import QNF Qct QgK.
Import Qdb3.
Theorem delegation_price_preserves {F}(s t:state 64 F)(P:state 64 F->Prop) ret:
(forall x y, (forall a,w2n heap_limit<=w2n a ->memory y a=memory x a) -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y) ->
mapped s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z /\buffer_heap_bounded z) ->P t.
Proof.
intros Frame M Run Code.
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->P x ->P y)by(intros x y Eq;apply Frame;[intros;now rewrite(f_equal fst Eq:memory y=memory x)|intros;now rewrite(f_equal snd Eq:globals y=globals x)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto) Call)as(Bz & Hz).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Bg:P gate)by exact(Same z gate Ec Bz).
assert(Hg:buffer_heap_bounded gate)by(destruct Hz as(h & Hp & Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Same gate after (arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_guard (proj1(proj2 delegation_readers)) gate after _ (proj1 Mg) Guard) Bg).
- pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_guard (proj1(proj2 delegation_readers)) gate after _ (proj1 Mg) Guard)as Data.
assert(Ha:buffer_heap_bounded after)by(destruct Hg as(h & Hp & Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(allocated_copy_high after fin (strlit "da") cost_src cost_query ret (mapped_preserved _ _ _ _ Guard Mg) Ha Decision)as(u & out & Mu & High & Keys & Q & Eq).
assert(Bu:P u)by(exact(Frame after u High Keys (Same gate after Data Bg))).
apply(Same out fin(f_equal (@memory_globals _)Eq)).
exact(Same u out (arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_query (proj2(proj2 delegation_readers)) u out _ (proj1 Mu) Q) Bu).
Qed.
End Qdb4.

Module Qaly.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qal5 QacO QeN QTs Qj3 Qs3 QaH Qh3 Qae Qbi QaX.
Import QcE QaD QcS.
Import Qof Qah2 QIE Qbff.
Import Qpg Qbhf.
Import Qbk QOS.
Import QaA Qbjh QaA8 QlC Qa8 QcP Qbx Qaq.
Import Qbp Qbmc Qba Qxn.
Import Qacq QRT Q1G.
Import QNF Qct QgK.
Import Qdb4.
Theorem delegation_price_buffer {F}(s t:state 64 F)ev ret:
mapped s ->frame_record ev ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->placed_frame_buffer z ev /\buffer_heap_bounded z) ->placed_frame_buffer t ev.
Proof.
intros M Fr Run Code;apply(delegation_price_preserves s t (fun u=>placed_frame_buffer u ev)ret);[|exact M|exact Run|exact Code].
intros x y High Keys;apply(buffer_fields_transfer x y ev).
- apply Keys;discriminate.
- intros i I;unfold gas_cell;apply High;destruct Fr as(Low & Roof & _).
change(w2n ev+280<=2965299200)in Roof;unfold buffer_offset in I;change(scratchStart<=w2n(ev+n2w i)%w);rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qaly.

Module Q14.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qja Q8c Qb0.
Lemma lookup_key_data {F}(s t:state 64 F)bs tx addr:
lookup_key s bs tx addr ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->lookup_key t bs tx addr.
Proof.
intros[High|(A & B)] Eq Dom Byte;[now left|right].
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as G.
assert(Carry:forall base off,(exists hp item,heap_ptr_at s hp /\leaf_table_slot s base off(table_address item) /\truncate_row s hp item /\table_bytes item=20 /\first_read_key hp item addr) ->
exists hp item,heap_ptr_at t hp /\leaf_table_slot t base off(table_address item) /\truncate_row t hp item /\table_bytes item=20 /\first_read_key hp item addr).
{ intros base off(h & item & P & (D & Cell) & R & Sz & Pos);exists h,item;split;[unfold heap_ptr_at;now rewrite G|].
split;[split;[now rewrite Dom|unfold gas_cell in *;now rewrite Mem]|exact(conj(truncate_row_data s t _ _ Mem Dom Byte R)(conj Sz Pos))]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Definition priced_lookup_key {F}(s:state 64 F)bs tx ret:=
exists flag addr fee,ret=panSem.RStruct[ValWord(n2w flag);ValWord addr;ValWord(n2w fee)] /\lookup_key s bs tx addr.
Lemma priced_lookup_key_data {F}(s t:state 64 F)bs tx ret:
priced_lookup_key s bs tx ret ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->priced_lookup_key t bs tx ret.
Proof. intros(flag & addr & fee & Val & Key)E D B;exists flag,addr,fee;exact(conj Val(lookup_key_data s t _ _ _ Key E D B)). Qed.
End Q14.

Module Qb1i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg QIE Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qy9.
Import QDC Qake Q8c.
Import QLt QLD Qgo Qh3 Qd1.
Lemma fresh_positioned_index {F}(s t:state 64 F)base off hp stop:
(exists h item,heap_ptr_at s h /\leaf_table_slot s base off(table_address item) /\truncate_row s h item /\table_bytes item=20) ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->w2n base+off+8<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
exists item,leaf_table_slot t base off(table_address item) /\truncate_row t stop item /\table_bytes item=20 /\first_read_key stop item hp.
Proof.
intros(h & item & H & (D & Cell) & R & Width) Ptr Next Al End Room Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof R as((Base & W & Str & Rep) & _);pose proof Rep as(_ & _ & _ & _ & Roof & _).
exists item;split;[split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|].
split;[apply(widen_truncate_row t hp stop item ltac:(lia));apply(truncate_row_segments s t _ _ R Dom Byte)|].
- intros b len a Seg [L E];destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & Cap);apply Keep;lia.
- split;[exact Width|right;split;[exact Roof|split;[exact Al|now rewrite Width]]].
Qed.
Lemma copied_address_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
linked_account_reads s tx ->linked_block_index s bs ->heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
heap_account_read true t tx hp /\heap_block_read t bs hp.
Proof.
intros(h & old & fresh & warm & H & A & Lim & BsLo & TxLo & Fence & Msg & Hi & _) Acc Block Ptr Next Al End Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
destruct(fresh_positioned_index s t tx 8 hp stop Acc Ptr Next Al End ltac:(lia) Dom Byte Keep)as(i & S & R & W & P).
destruct(fresh_positioned_index s t bs 72 hp stop Block Ptr Next Al End ltac:(lia) Dom Byte Keep)as(j & Sj & Rj & Wj & Pj).
split;[exists stop,i;auto 8|exists stop,j;auto 8].
Qed.
End Qb1i.

Module Qdb5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qal5 QacO QeN QTs Qj3 Qs3 QaH Qh3 Qae Qbi QaX.
Import QcE QaD QcS.
Import Qof Qah2 QIE Qbff.
Import Qpg Qbhf.
Import Qbk QOS.
Import Qba QaA Qbjh QaA8 QlC Qa8 QcP Qbx Qaq.
Definition copy_twenty name(src:exp 64):prog 64:=
panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=
DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:
mapped s ->has_word s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 20.
Proof.
intros M Key Room Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(copied_range en z dst 20 ret eq_refl eq_refl ltac:(reflexivity) Room Body)as Cells;pose proof(memcpy_globals en z _ (proj1 M) Body)as Globals end.
split;[exact Loc|split;[change(globals(state_frame t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(state_frame t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import Qb8D Q1G.
Import Qbmc Qb1i Qgo QDC QLD QLt.
Import Qja Qaz QO5 QVp QhW Qsf Qbi.
Theorem indexed_lookup_alloc_copy {F}(s t:state 64 F)name src rest bs pl rows n bo arr tx log builder msg fence first ret:
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp u last,heap_ptr_at s hp /\has_word u name hp /\lookup_indexes u bs pl rows n bo arr tx log builder msg fence first /\lookup_key u bs tx hp /\
reached(alloc_copy_twenty name src rest)s rest u /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros(Tables & Cache & Acc & Block) M Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Ceiling & BsFit & TxFit & Fence & Msg & First & Rest).
unfold heap_ptr_at in Ptr.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 M) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at s p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(returning_sequence (copy_twenty name src) rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(K:has_word before name hp)by apply bind_same.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
destruct(copied_address_read_indexes s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Acc Block Ptr S Al ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1) ltac:(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)))as(Au & Bu).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a)by(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)).
assert(Ru:runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first).
{ apply(runtime_message_frame s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr S);[apply aligned_align| | | |exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[lia|exact Limit].
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity. }
pose proof(linked_cache_older_words s u hp stop tx(block_key_address bs) Cache Ptr S ltac:(lia) ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1) Old)as Cu.
exists hp,u,last;split;[exact Ptr|split;[unfold has_word;rewrite Names;exact K|split;[exact(conj Ru(conj Cu(conj(forget_account_read_position true u tx hp Au)(forget_block_read_position u bs hp Bu))))|split;[right;exact(conj Au Bu)|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]].
Qed.
End Qdb5.

Module Qa94.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qal5 QacO QeN QTs Qj3 Qs3 QaH Qh3 Qae Qbi QaX.
Import QcE QaD QcS.
Import Qof Qah2 QIE Qbff.
Import Qpg Qbhf.
Import Qbk QOS.
Import QaA Qbjh QaA8 QlC Qa8 QcP Qbx Qaq.
Import Qbp Qbmc Qba Qxn.
Import QRT Qacq Qja Q14 Qdb5.
Theorem priced_lookup_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first orig ret:
let P:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->has_word s(strlit "addr")orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->
P t /\priced_lookup_key t bs tx ret.
Proof.
intros P M Original High Fit Run Code.
assert(Transfer:forall x y:state 64 F,state_frame y=state_frame x ->P x /\priced_lookup_key x bs tx ret ->P y /\priced_lookup_key y bs tx ret).
{ intros x y E(Px & Key);split;[eapply lookup_indexes_data;[exact Px|exact(f_equal (@memory_globals _)E)|exact(f_equal (@memaddrs _ _)E)|exact(f_equal (@be _ _)E)]|exact(priced_lookup_key_data x y _ _ _ Key (f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E))]. }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Transfer last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(lookup_indexes_data z y _ _ _ _ _ _ _ _ _ _ _ _ Pz Ec D B)).
apply(Transfer fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(lookup_indexes_data y gate _ _ _ _ _ _ _ _ _ _ _ _ Py eq_refl eq_refl eq_refl)).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_guard (proj1(proj2 delegation_readers)) gate after _ (proj1 Mg) Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg & _ & Bg & _).
split;[exact(lookup_indexes_data gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)|].
assert(Kg:has_word gate(strlit "addr")orig)by(unfold gate,mid,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Original).
change(evaluate(If (Cmp Equal(Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(pricing_result 0(strlit "addr")0))panLang.Skip,gate)=(Some(panSem.Return ret),after))in Guard.
destruct(proj2(pricing_branch _ _ _ _ _ _ _ Guard)ret eq_refl)as(w & W & E).
unfold has_word in Kg;rewrite Kg in W;injection W as <-;exists 0,orig,0;split;[exact E|left;auto].
- pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_guard (proj1(proj2 delegation_readers)) gate after _ (proj1 Mg) Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg & _ & Bg & _).
pose proof(lookup_indexes_data gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)as Pa.
pose proof(mapped_preserved _ _ _ _ Guard Mg)as Ma.
rewrite cost_buffer_shape in Decision.
destruct(indexed_lookup_alloc_copy after fin (strlit "da")cost_src cost_query bs pl rows n bo arr tx log builder msg fence first ret Pa Ma Decision)as(hp & u & out & Hp & Key & Pu & Ku & Site & Q & Eq).
apply(Transfer out fin Eq);pose proof(path_mapped _ _ _ _ Ma Site)as Mu.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_query (proj2(proj2 delegation_readers)) u out _ (proj1 Mu) Q)as EndData.
pose proof(evaluate_invariants _ _ _ _ Q)as(Dq & _ & Bq & _).
split;[exact(lookup_indexes_data u out _ _ _ _ _ _ _ _ _ _ _ _ Pu EndData Dq Bq)|].
destruct(cost_query_key u out hp ret Key Q)as(fee & E);exists 1,hp,fee;exact(conj E(lookup_key_data u out _ _ _ Ku EndData Dq Bq)).
Qed.
End Qa94.

Module Qal6.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Import QaH Qbi Qaz QO5 Qy9 Qsf Qg6.
Import QDC QGg.
Import Qgo QMK.
Import QLD QKZ QLt.
Import QWO QhW QVp QWZ.
Import QXa QXC QO6.
Import Qa94 Q14 Qja QRT.
Theorem initialized_priced_lookup input ctxt s0 k sys s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys cost_program s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->w2n sponge_frontier<=w2n bs ->
let P:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
P s ->storage_key_order bs tx ->has_word s(strlit "addr")addr ->w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->P t /\priced_lookup_key t bs tx ret.
Proof.
intros D start Sys Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
apply(priced_lookup_indexes s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs & Args & Look & Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in * end.
assert(Reach:reached cost_program s(function_body guestFn_ext_code_of)u).
{ change cost_program with (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }
apply(initialized_lookup_indexes input ctxt s0 k sys u z lower addr val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Site Reach)U P Time Floor).
- exact(lookup_indexes_data s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl).
- exact Order.
- reflexivity.
- left;auto.
- exact Call.
Qed.
End Qal6.

Module Qcvd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QaL Qbu Qqp.
Import Qrd Qan Qbt.
Import QbG Q7f Q4R Qxc Q2X Qbo Qb5 Qaj.
Import Qxn Q9u Qbp QmM.
Import Q3o Q8x Qcf.
Import Qwx QWM.
Import QRT QEC.
Import Qbx Qf1 Q2Y Q1G Qba Qa6.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals s ->
(forall addr,(forall i,List.In i [64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
warm_relative_key s(load_table(memory s)ev 168)key ->warm_relative_key t(load_table(memory t)ev 168)key.
Proof.
intros Fr (_ & _ & _ & (Av & Sv) & a & b & Tables & (floor & Rows) & A & B) Gl Mem (hp & Hp & Rel).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((HL & NR & _) & _) & _).
assert(Tab:load_table(memory s)ev 168=table_address a)by congruence.
assert(Hd:load_table(memory t)ev 168=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;[reflexivity|]. intros i [<-|[<-|[]]] E;apply Qa6.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Word:forall i,i<=80 ->load_table(memory t)(table_address a)i=load_table(memory s)(table_address a)i).
{ intros i Small;unfold load_table;rewrite Mem;[reflexivity|]. intros j J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold heap_ptr_at;now rewrite Gl|]. rewrite Hd,Tab in *;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import Qbyd Qja.
Theorem charge_lookup_indexes {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
Ready s ->lookup_key s bs tx key ->evaluate(delegation_charge,s)=(None,t) ->Ready t /\lookup_key t bs tx key.
Proof.
intros M Fr Live Ready Ix Key E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Gl:globals t=globals s)by(change(globals(state_frame t)=globals s);rewrite Frame;exact(setup_helper_globals en z _ _ (or_intror eq_refl)(proj1 M) Run)).
assert(Mem:forall addr,(forall i,List.In i [64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(state_frame t)addr=memory s addr);rewrite Frame.
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) (proj1(proj1(proj2(proj2 Live)))) (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl Away). }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ z Run). }
pose proof Ix as((hp & old & fresh & warm & H & Al & Lim & Rest) & _).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(lookup_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H Gl D B).
intros addr Bound;apply Mem;intros i In Eq;rewrite Eq in Bound.
destruct Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct In as[<-|[<-|[]]];rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End Qcvd.

Module Qar1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import Qgo Qa3.
Import Q8c.
Import QLD QLt QDC.
Theorem warm_set_keeps_heap_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab addr key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_account_read true s tx addr ->heap_block_read s bs addr ->gas_cell s msg 152=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->heap_account_read true t tx addr /\heap_block_read t bs addr.
Proof.
intros Tables Acc Block Slot M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & BsRows & TxRows & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Field) & _);change(gas_cell s msg 152=Word(table_address r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Carry:forall base bytes off q,
message_table_regions bs pl rows n bo arr tx log builder fence first base bytes ->
off+8<=bytes ->List.In q(old++fresh) ->leaf_table_slot s base off(table_address q) ->
truncate_row s hp q ->first_read_key hp q addr ->
leaf_table_slot t base off(table_address q) /\truncate_row t stop q /\first_read_key stop q addr).
{ intros base bytes off q Own Fit Iq (D & Cell) Row Pos;split.
- destruct(Bounds base bytes Own)as(L & N & End);split;[now rewrite Dom|unfold gas_cell in *].
rewrite(W base bytes _ L N End (proj1(apart_as_segments _ _)Away _ _ Own));[exact Cell|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(first_read_widen _ _ _ _ (proj1 Span)Pos)].
apply(widen_truncate_row t hp stop q (proj1 Span));apply(truncate_row_segments s t _ _ Row Dom Byte).
assert(Ne:table_address r<>table_address q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq.
apply(List.NoDup_remove_2 (map table_address(old++fresh))(map table_address siblings)(table_address r) ND).
apply in_or_app;left;rewrite Eq;now apply in_map. }
pose proof(proj2 Group r q Ir (in_or_app _ _ _ (or_introl Iq)) Ne)as Sep.
intros base' len a Seg C;pose proof Row as((Lo & Wi & Str & Rep) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Lo Str base' len Seg)as(L & N & End).
exact(W base' len a L N End (proj1(apart_as_segments _ _)Sep _ _ Seg)C). }
assert(Find:forall base rs items row q,
(forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(represents_block_row s base)rs items ->List.In row rs ->
truncate_row s hp q ->leaf_table_slot s base(record_offset row)(table_address q) ->List.In q(old++fresh)).
{ intros base rs items row q Side Bind Member Row QS.
destruct(row_binding_member s base rs items row Bind Member)as(pre & actual & post & Eq & ((_ & Sc) & _)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
congruence. }
split.
- destruct Acc as(h & q & Ptr & S & R & Size & Pos);unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Find tx tx_rows fresh (Build_record_table 8 20 24 32) q (fun i I=>in_or_app _ _ _(or_intror I)) TxRows (or_introl eq_refl) R S)as I.
destruct(Carry tx 72 8 q ltac:(left;right;auto) ltac:(lia) I S R Pos)as(S' & R' & P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
- destruct Block as(h & q & Ptr & S & R & Size & Pos);unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
pose proof(Find bs _ old account_index_table q (fun i I=>in_or_app _ _ _(or_introl I)) BsRows Member R S)as I.
destruct(Carry bs 80 72 q ltac:(left;left;left;auto) ltac:(lia) I S R Pos)as(S' & R' & P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
Qed.
End Qar1.

Module Qaoh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import Qa3.
Import Q8c.
Import QLD QLt QDC.
Import Qgo.
Import QhW.
Theorem warm_set_keeps_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->gas_cell s msg 152=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->read_indexes t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Cell) & _);change(gas_cell s msg 152=Word(table_address r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold gas_cell.
apply(W base len _ L Le End (proj1(apart_as_segments _ _)Away base len Own));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
apply(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp (proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(represents_block_row s base)rs items ->List.In rw rs ->
leaf_table_slot s base(record_offset rw)(table_address q) ->List.In q(old++fresh) /\table_bytes q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(row_binding_member s owner rs items rw Bind Member)as(p & actual & z & Eq & ((_ & Sc) & Wi & _)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q(old++fresh) /\table_bytes q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find account_index_table _ old bs ltac:(intros;apply in_or_app;auto) Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find (Build_record_table 8 20 24 32) _ fresh tx ltac:(intros;apply in_or_app;auto) Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq & Width).
assert(Ne:table_address r<>table_address q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2 (map table_address(old++fresh))(map table_address siblings)(table_address r) ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(proj2 Group r q Ir (in_or_app _ _ _(or_introl Iq)) Ne)b len Seg)C).
Qed.
End Qaoh.

Module Qamj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qbx QaA Qfx QhI QaD Qaj.
Import QaqL QOD.
Import Q1G Qaqv Qal5.
Import Q3o Qct QgK.
Import QLD QLt Qg6.
Import Qaz Qja Q14 Qaoh QamZ Qsf QhW Qar1.
Theorem warm_address_lookup_indexes {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:
frame_record child ->frame_record root ->mapped s ->message_setup_state s child rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
Ready s ->lookup_key s bs tx addr ->has_word s(strlit "addr")addr ->supported_warm_entry s child ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Ready t /\lookup_key t bs tx addr.
Proof.
intros Fr Root M Live Ready (R & Cache & Idx) Mode Addr Supported Run.
pose proof(warm_account_setup s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_ & _ & _ & _ & a0 & b0 & Rt & _).
set(tab:=load_table(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(scalar_frame_access s child 168 M Fr);[lia|reflexivity]).
pose proof(load_cell_word s child 168)as Slot.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:message_setup_state en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(message_setup_same s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_ & _ & _ & (Av & Sv) & a & b & Tables & Rest).
assert(Field:gas_cell en msg 152=Word tab)by(change(gas_cell s msg 152=Word tab);change(load_table(memory s)child 168=load_table(memory s)msg 152)in Av;unfold tab;rewrite Av;apply load_cell_word).
unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
pose proof(runtime_account_set_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first (block_key_address bs) warm_fields (Build_record_table 152 20 24 4) tab addr (n2w 1) rv Tables (linked_cache_frame s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl) eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(warm_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first tab addr (n2w 1) rv Tables(read_indexes_state_frame s en _ _ eq_refl Idx) Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
split;[exact(conj Rt(conj(linked_cache_frame fin t _ _ Cf(f_equal (@globals 64 F)FrT)(f_equal (@memaddrs 64 F)FrT)(f_equal (@be 64 F)FrT)(f_equal (@memory 64 F)FrT))(read_indexes_state_frame fin t _ _ FrT Ifin)))|].
destruct Mode as[High|(Acc & Block)];[now left|right].
destruct(warm_set_keeps_heap_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr (n2w 1) rv Tables (heap_account_read_frame true s en _ _ eq_refl Acc) (heap_block_read_frame s en _ _ eq_refl Block) Field M eq_refl eq_refl eq_refl SetCall)as(Af & Bf).
exact(conj(heap_account_read_frame true fin t _ _ FrT Af)(heap_block_read_frame fin t _ _ FrT Bf)).
Qed.
End Qamj.

Module QaeE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QaL Qbu Qqp.
Import Qrd Qan Qbt.
Import QbG Q7f Q4R Qxc Q2X Qbo Qb5 Qaj.
Import Qxn Q9u Qbp QmM.
Import Q3o Q8x Qcf.
Import Qwx QWM.
Import QRT QEC.
Import Qbx Qf1 Q2Y Q1G Qba Qa6.
Import Q7g Qacq.
Import QYt Qbry QgK Qct QiH.
Import Qja Q14 Qcvd Qamj.
Lemma delegated_warm_lookup {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->frame_record root ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in Ready s ->lookup_key s bs tx key ->
has_word s(strlit "code_address")key ->warm_relative_key s(load_table(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->Ready t /\lookup_key t bs tx key.
Proof.
intros M Fr Root Live Ready Ix Mode Word Key E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(warm_address_lookup_indexes en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M
(message_setup_same s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)(lookup_key_data s en _ _ _ Mode eq_refl eq_refl eq_refl) Addr
ltac:(right;right;exists key;auto) Run)as(Iz & Kz).
split;[eapply lookup_indexes_data;[exact Iz|exact(f_equal (@memory_globals _)Frame)|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)]|exact(lookup_key_data z t _ _ _ Kz (f_equal (@memory_globals _)Frame)(f_equal (@memaddrs 64 F)Frame)(f_equal (@be 64 F)Frame))].
Qed.
Theorem priced_gate_lookup_indexes {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in Ready s ->priced_lookup_key s bs tx ret ->
priced_address s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word s(strlit "code_address")key) ->
evaluate(delegation_gate,s)=(None,t) ->Ready t /\priced_lookup_key t bs tx ret /\locals t=locals s.
Proof.
intros M Fr Root Geo Live Ready Ix (flag & addr & num & Shape & Mode) Priced Dl Project E.
change(evaluate(If (Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm) panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;split;[exact Ix|split;[exists flag,addr,num;auto|reflexivity]].
- pose proof(Project key fee R)as Word;rewrite R in Shape;injection Shape as _ Addr _;subst addr;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(delegation_charge_key s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
destruct(charge_lookup_indexes s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Live Ix Mode C)as(Im & Km).
assert(Wm:has_word mid(strlit "code_address")key)by(unfold has_word;now rewrite L).
destruct(delegated_warm_lookup mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key (mapped_preserved _ _ _ _ C M) Fr Root Pm Im Km Wm At E)as(It & Kt).
split;[exact It|split;[exists 1,key,fee;auto|]].
destruct(returning_local_call mid t None _ _ E)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);exact(eq_trans Names L).
Qed.
End QaeE.

Module QahA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QaL Qbu Qqp.
Import Qrd Qan Qbt.
Import QbG Q7f Q4R Qxc Q2X Qbo Qb5 Qaj.
Import Qxn Q9u Qbp QmM.
Import Q3o Q8x Qcf.
Import Qwx QWM.
Import QEC.
Import Qbx Qf1 Q2Y Q1G Qba Qa6.
Import Q7g Qacq.
Import QYt QRT Qak6 QuI.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq delegation_gate rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
Import Qami Qaly QNF Qct QgK.
End QahA.

Module QadX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import Qyy QGl Qaw QaY Qfq Qai QeB QZ QfV QfN QN QT.
Import QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh.
Import Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay Qbb Qbr Qfa.
Import QG Qbm QbN QeG Qau QQ Qao Qa1 Qag Qaj Qaa QbJ.
Import QaV Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF.
Import Qbc Qcr Qdi QdP Qb9 QdA Qav QY Qat QdZ Qap Qdd.
Import QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO.
Import QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv.
Import QfA Qd5 QeV Qgd Qge QaP Qf8 Qgg Qcg Qax Qgn Qgl.
Import Qgm Qfs QaA Qek Qgp Qgi Qc2 QfX QcT Qgq Qgj QfP.
Import QfI QfJ Qbu Qb7 Qdz Qgs Qb4 Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qb2 Qgr.
Import Qc4 QcV QdN Qac Qaz QeI Qet Qa2 Qar Qcd Qd3 QdC.
Import Qe2 QaE Qbj QaR Qcq QcO QaX Qey Qgx QbH Qam QbT.
Import Qbd QeM Qdq Qbe QbI Qfk Qb8 Qhj Qil Qe8 Qcx QcB.
Import QcX Qe3 Qfg Qcb Qb6 Qia Qfy Qx5 Qou Qhw QM3 QER.
Import Qul Qa7 QGg Qr2 QvR QsV QfB Qbx Qcn QIY QUL.
Import QTa Qe0 QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD.
Import QVo Qqf QaH Qbi QO5 QO6 Qy9 Qsf Qg6 QDC.
Import Qgo QMK QLD QKZ QLt QWO QhW QVp QWZ QXa QXC.
Import QaF QaO Qqj Qg0 QhG Qc0 Qbz QbD Qq2 QuC Qkd.
Import Qhf QaI QaC Qa6 QaZ QaM Qo2 Qrr QmZ QaT Qfn.
Import QrD Qll Qqe Qr1 Qcc QuJ Qk1 Qbs QeC Qcv Qem QlT.
Import Qth Qu7 Qvu QvH QbE QdT Qft Qg8 Qjn QbL QbS.
Import Qu8 Qtm QtZ Qw5 Qwc Qvr Qca QaW QcY Qqv.
Import Qko Qcu Qbg Qvl Qv6 Qeg Qi6 QvZ Qef Qb0 Qyo QgU.
Import Qt2 Qy4 Qhb Qzx QfC QmQ Qzp Qkr QrT.
Import Qur Qqp Qzq QmY Qjo Qp7 QmM Qb5 Qrd Qxc Qbt.
Import QbG Q7f Q4R Q2X Qbo Qxn Q9u Qbp Q3o Q8x Qcf Qwx.
Import QWM QRT QEC Qf1 Q2Y Q1G Qba Q7g Qacq QYt Qak6.
Import QuI Qami Qaly QNF Qct QgK Qal6 Qja Q14 QaeE.
Import QahA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QGX.
Definition actual_code_binding (rest:prog 64):=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "code_address")]rest.
Definition after_code_lookup op:=match lookup_tail op with DecCall _ _ _ _ rest=>rest|_=>panLang.Skip end.
Lemma handler_code_binding op:op=244 \/op=250 ->lookup_tail op=actual_code_binding(after_code_lookup op).
Proof. intros[->| ->];reflexivity. Qed.
End QadX.

Module QamK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QaL Qbu Qqp.
Import Qrd Qan Qbt.
Import QbG Q7f Q4R Qxc Q2X Qbo Qaj.
Import Qxn Q9u Qbp QmM.
Import Q3o Q8x Qcf.

Import QRT QEC.
Import Qbx Qf1 Q2Y Q1G Qba.
Import Q7g Qacq.
Import Qwx QWM QJl Qadq.
Import QGX QaI QaC Qb5 Qa6 QaK QgK Qct Qbry.
Definition buffer_setup_leaf (p:prog 64):=(match p with panLang.Store a e=>slot_write [64;72;184] a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p || match p with
|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=original_warm(masked_operand_name op))
|DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(masked_operand_name op)(lookup_tail op))
|_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=original_warm(masked_operand_name op) \/p=price_and_warm(masked_operand_name op)(lookup_tail op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)post_price_allow(setup_prefix op)=true /\
keeps_operand_on_descent(masked_operand_name op)(buffer_warm_leaf op)(setup_prefix op)=true /\
fallthrough_check buffer_setup_leaf post_price_allow(lookup_tail op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;auto. Qed.
Lemma normal_buffer_setup_leaf {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->
fallthrough_preserves(setup_prefix op)s(fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first /\placed_frame_buffer u ev)q.
Proof.
intros M Fr Root Order Q x y R (Px & B) Run.
assert(Ex:active_child x ev)by exact(proj1(proj1(proj2(proj2 Px)))).
split.
{ refine(ordinary_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order _ x y R Px Run).
unfold setup_leaf;apply orb_true_iff in Q as[Store|Read];apply orb_true_iff;[left|now right].
destruct q;try discriminate Store;unfold slot_write in *;destruct(frame_offset _)as[w|];try discriminate Store.
apply andb_true_iff in Store as[I S];apply andb_true_iff;split;[|exact S];cbn[existsb]in I |- *;repeat rewrite orb_true_iff in *;tauto. }
apply orb_true_iff in Q as[Store|Read].
+ destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) = _=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ x ev dst v Store Ex A V)as(i & scalar & J & -> & ->);
apply(buffer_fields_transfer x y ev);[rewrite(proj2(store_keeps_bindings _ _ _ _ Run));reflexivity|
intros j I;unfold gas_cell;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Bad;apply offset_equal in Bad;unfold buffer_offset in I;cbn in J;change(dimword 64)with 18446744073709551616 in *;intuition lia|exact B].
+ exact(buffer_data_transfer x y ev (arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x y None (path_code _ _ (proj1 M) _ _ R) Run) B).
Qed.
End QamK.

Module QanZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QaL Qbu Qqp.
Import Qrd Qan Qbt.
Import QbG Q7f Q4R Qxc Q2X Qbo Qb5 Qaj.
Import Qxn Q9u Qbp QmM.
Import Q3o Q8x Qcf.

Import QRT QEC.
Import Qbx Qf1 Q2Y Q1G Qba Qa6.
Import Q7g Qacq.
Import Qwx QWM QJl Qadq.
Import QGX Qct QgK Qbry.
Lemma original_warm_buffer {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->has_word s name(ev+n2w 240)%w ->evaluate(original_warm name,s)=(None,t) ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Root P Live Word E Buf;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Pen:P en)by exact(message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
apply(buffer_data_transfer z t ev(f_equal (@memory_globals _)Frame)).
exact(warm_account_buffer en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M Pen (masked_warm_entry en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr) Run Buf).
Qed.
End QanZ.

Module Qcve.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwx QEC.
Import QJl QGX.
Import QIa Qic.
Import QW9.

Import Qbq Qh8 Qay Qkd Qbc.
Import Qpa QaJJ QWM.
Import QJp Qbp.
Definition pre_expansion_leaf(p:prog 64):=(match p with panLang.Store a e=>slot_write [184] a e | _=>false end) ||arithmetic_read_only(arithmetic_reader 5)p.
Definition pre_expansion_call f:=member_name(List.map strlit ["charge_gas";"extend_memory_cost2";"warm_address";"calculate_delegation_cost";"ext_code_of"]) f ||arithmetic_reader 12 f.
Fixpoint expansion_path(p:prog 64):bool:=
if excludes_site expansion_mark quote_helper p then true else negb(expansion_mark p) &&
match p with
|Seq a b=>expansion_path a && expansion_path b && (excludes_site expansion_mark quote_helper b ||fallthrough_check pre_expansion_leaf pre_expansion_call a)
|If _ a b=>expansion_path a && expansion_path b
|Dec _ _ _ b=>expansion_path b
|DecCall _ _ f _ b=>quote_helper f && pre_expansion_call f &&expansion_path b
|panLang.Call(Some(None,None)) f _=>bool_decide(f=strlit "extend_memory")
|_=>false end.


Section Transfer.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis leaves:forall q,pre_expansion_leaf q=true ->fallthrough_preserves root start P q.
Hypothesis calls:forall q f args,pre_expansion_call f=true ->calls_here q f args ->returned_invocation root start P q f args.


End Transfer.
End Qcve.

Module QcMA.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import string.
Import mlstring.
Import QN QT Qjt.
Import Ast.

Import QsE Qa1 Qso Qlm Qm3 QR9 Qhm.
Import QaM Qut QgB.
Import QuR QaZ QaB.
Import QST QaT.
Import Qazc.
Import backend_common.
Import QaLa Qda Qat Qba.
Import QnU Qkd.
Import QnF QaA QaC QaI.
Import Qag Qbp Qaj Qc0 Qaq Qca QY Q7f QaJJ.
Local Opaque guest_table evaluate.
Lemma single_quote_continuation {F}(s t:state 64 F)k sh es p rv:
mapped s ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->
exists val (mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (k,val) /\evaluate(p,mid)=(Some(panSem.Return rv),last) /\memory_globals t=memory_globals last.
Proof.
intros M Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & ->).
assert(L:lookup_code guest_table(strlit "extend_memory_cost1")vs=Some(pc,(ls,rt)))by(now rewrite <-(proj1 M)).
set(en:=set_locals ls(dec_clock s))in *.
assert(Check:arithmetic_reader 12 (strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
pose proof(arithmetic_reader_sound 12 _ Check vs pc ls rt L en z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists val,mid,u end.
split;[exact(mapped_preserved _ en z _ Body M)|];split;[exact Data|auto].
Qed.
Lemma split_quote_data {F}(s t:state 64 F)g e tail rv:code s=guest_table ->
evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return rv),t) ->
memory_globals t=memory_globals s \/ evaluate(tail,s)=(Some(panSem.Return rv),t).
Proof.
intros C Run;destruct(guarded_returns _ _ _ (panLang.Return e) _ _ eq_refl Run)as(w & _ & E).
destruct(bool_decide(w=n2w 0));[now right|left].
eapply(arithmetic_read_only_sound _ (arithmetic_reader_sound 0) (panLang.Return e) eq_refl s t _);[exact C|exact E].
Qed.
End QcMA.

Module Qdb6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import string.
Import mlstring.
Import QN QT Qjt.
Import Ast.

Import QsE Qa1 Qso Qlm Qm3 QR9 Qhm.
Import QaM Qut QgB.
Import QuR QaZ QaB.
Import QST QaT.
Import Qazc.
Import backend_common.
Import QaLa Qda Qat Qba.
Import QnU Qkd.
Import QnF QaA QaC QaI.
Import Qag Qbp Qaj Qc0 Qaq Qca QY Q7f QaJJ.
Local Opaque guest_table evaluate.
Import QcMA QaK Qbz QhG QZ Q4R QgK Qct Qbo Qac.
Theorem quote_restores_length {F}(s t:state 64 F)ev rv:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(expansion_cost,s)=(Some(panSem.Return rv),t) ->gas_cell t ev 32=gas_cell s ev 32.
Proof.
intros M Fr Ev Run;destruct(single_quote_continuation _ _ _ _ _ _ _ M Run)as(a & m & u & Mm & Dm & Lm & Tail & End).
unfold gas_cell;rewrite(f_equal fst End:memory t=memory u).
destruct(split_quote_data _ _ _ _ _ _ (proj1 Mm) Tail)as[Du|Cont].
{ rewrite(f_equal fst Du:memory u=memory m),(f_equal fst Dm:memory m=memory s);reflexivity. }
destruct(returned_decl _ _ _ _ _ _ _ Cont)as(saved & q & Read & B & ->).
destruct(gas_cell m ev 32)as[len]eqn:Len.
assert(Em:active_child m ev)by(unfold active_child;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
change(eval m(frame_slot 32)=Some saved)in Read.
rewrite(frame_slot_read m ev 32 len Em (scalar_frame_access m ev 32 Mm Fr ltac:(lia) eq_refl) Len)in Read;injection Read as <-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(returning_sequence store _ _ _ _ eq_refl B)as(v & First & After)end.
pose proof(mapped_preserved _ entry v _ First Mm)as Mv.
destruct(single_quote_continuation _ _ _ _ _ _ _ Mv After)as(b & m2 & u2 & Mm2 & D2 & L2 & Rest & End2).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(returning_sequence store _ _ _ _ eq_refl Rest)as(fin & Second & Last)end.
destruct(store_keeps_bindings _ _ _ _ First)as(Lv & Gv).
assert(Em2:active_child m2 ev)by(unfold active_child;rewrite(f_equal snd D2:globals m2=globals v),Gv;exact Em).
assert(Saved:has_word m2(strlit "saved")len)by(unfold has_word;rewrite L2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(stored_word m2 fin _ (Var Local(strlit "saved")) _ len (gas_address_eval m2 _ ev 32 Em2) Saved Second)as(_ & Restored & _).
pose proof(mapped_preserved _ m2 fin _ Second Mm2)as Mf.
assert(Done:memory_globals u2=memory_globals fin)by(eapply(arithmetic_read_only_sound _ (arithmetic_reader_sound 0) _ _ fin u2 _ (proj1 Mf) Last);reflexivity).
change(memory q(ev+n2w 32)%w=memory s(ev+n2w 32)%w).
rewrite(f_equal fst End2:memory q=memory u2),(f_equal fst Done:memory u2=memory fin),Restored.
unfold gas_cell in Len;rewrite <-(f_equal fst Dm:memory m=memory s);symmetry;exact Len.
Unshelve. all:reflexivity.
Qed.
End Qdb6.

Module Qbye.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QdQ Qhm QQ Qhx Qq0 QtE Qd0 Qli.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import QkS QTr QaB.
Import Qgu QrA.

Import string.
Import mlstring.
Import QN QT Qjt.
Import Ast.

Import QsE Qa1 Qso Qlm Qm3 QR9 Qhm.
Import QaM Qut QgB.
Import QuR QaZ QaB.
Import QST QaT.
Import Qazc.
Import backend_common.
Import QaLa Qda Qat Qba.
Import QnU Qkd.
Import QnF QaA QaC QaI.
Import Qag Qbp Qaj Qc0 Qaq Qca QY Q7f QaJJ.
Local Opaque guest_table evaluate.
Import QcMA QaK Qbz QhG QZ Q4R QgK Qct Qbo Qac.
Import Qdb6 Qaf QJ.
Theorem combined_quote_data {F}(s t:state 64 F)ev rv:
mapped s ->frame_record ev ->active_child s ev ->evaluate(expansion_cost,s)=(Some(panSem.Return rv),t) ->
memory_globals t=memory_globals s.
Proof.
intros M Fr Ev E;unfold memory_globals;f_equal;[|exact(setup_helper_globals s t _ _ (or_introl eq_refl) (proj1 M) E)].
apply functional_extensionality;intro a;destruct(decide(a=(ev+n2w 32)%w))as[->|Away];[exact(quote_restores_length s t ev rv M Fr Ev E)|].
exact(run_memory_cell expansion_cost s a (proj1 M) (expansion_cost_separates_address s ev a (proj1 M) Ev Away) (expansion_cost,s) (reached_root _ _) eq_refl _ t E).
Qed.
End Qbye.

Module QcMB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaT Qaj Qat QgR Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX Qaq Qa6.
Import Qvw Qe5 QxR.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QFZ Qi3.
Import Qzn QqD.
Import QQ.
Import Qax Qae.
Import Parameters.
Lemma returned_frame_allocation_room {F}(s t:state 64 F) fp sp amount rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->
has_word s(strlit "n")amount ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->
w2n fp+w2n amount<=w2n sp.
Proof.
intros C Fp Sp Order Bytes Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & u & Read & First & _).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv)in Read;rewrite Fp in Read;injection Read as <-.
apply after_trap_guard in First;[|exact C];destruct First as(Test & _).
destruct(cmp_lower_false _ _ _ Test)as(avail & n & Diff & Narg & Enough).
destruct(subtract_inputs _ _ _ _ Diff)as(lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim))in High;rewrite Sp in High;injection High as <-.
cbn[eval set_var set_locals locals]in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg;rewrite Bytes in Narg;injection Narg as <-.
rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Order);lia.
Qed.
End QcMB.

Module Qbyf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaT Qaj Qat QgR Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX Qaq Qa6.
Import Qvw Qe5 QxR.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QFZ Qi3.
Import Qzn QqD.
Import QQ.
Import Qax Qae.
Import Parameters.
Import QcMB QOI Q4u Qrd Qag.
Lemma returned_frame_allocation_effect {F}(s t:state 64 F) fp rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->
memory t=memory s /\exists q,globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Fp Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(p & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some p)in P;rewrite Fp in P;injection P as <-.
apply after_trap_guard in First;[|exact C];destruct First as(Test & Next).
destruct(cmp_lower_false _ _ _ Test)as(avail & n & _ & Narg & _).
cbn[eval set_var set_locals locals]in Narg;rewrite FLOOKUP_UPDATE in Narg.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Narg.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(q & v & Q & Second & ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;cbn in Q;rewrite Narg in Q.
assert(E:q=ValWord(heap_next fp n))by(unfold heap_next;rewrite align_bitwise_and;injection Q as <-;reflexivity).
subst q;apply after_trap_guard in Second;[|exact C];destruct Second as(_ & Done).
apply(arena_pointer_finish _ _ _ fp (heap_next fp n) _)in Done;
try solve[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(_ & Mem & G);split;[exact Mem|exists(heap_next fp n);exact G].
Qed.

Definition reserve_frame e:prog 64:=panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[e].
Theorem reserve_frame_effect {F}(s t:state 64 F) e fp sp amount:
code s=guest_table ->guest_arenas s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->
eval s e=Some(ValWord amount) ->evaluate(reserve_frame e,s)=(None,t) ->
w2n fp+w2n amount<=w2n sp /\guest_arenas t /\locals t=locals s /\memory t=memory s /\
exists q,globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q).
Proof.
intros C Arenas Fp Sp Order Arg E.
assert(Fn:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[reserve_frame evaluate_body extra.OPT_MMAP]in E;rewrite Arg in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(function_body guestFn_frame_mem_alloc,entry))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as <-].
split;[exact(returned_frame_allocation_room entry u fp sp amount _ C Fp Sp Order eq_refl Run)|].
split;[exact(frame_allocation_ordered entry u _ C Arenas Run)|split;[reflexivity|exact(returned_frame_allocation_effect entry u fp _ C Fp Run)]].
Qed.
End Qbyf.

Module QciK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaT Qaj Qat QgR Qau Qbn Qda Qdj QhS Qcs QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qn4.
Import QlF QaM QcY.
Import QkH QaI QaC Qhz QoD Qfn QhX Qaq Qa6.
Import Qvw Qe5 QxR.
Import MessageFields QgP QZ QaB.
Import alignment.
Import QFZ Qi3.
Import Qzn QqD.
Import QQ.
Import Qax Qae.
Import Parameters.
Import QcMB QOI Q4u Qrd Qag.
Import Q8P Qbyf.
Theorem reserve_frame_end {F}(s t:state 64 F) e fp sp amount:
code s=guest_table ->w2n sp<=scratchEnd ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->
eval s e=Some(ValWord amount) ->evaluate(reserve_frame e,s)=(None,t) ->
globals t=globals s |+ (strlit "frame_mem_ptr",ValWord(heap_next fp amount)) /\w2n fp+w2n amount<=w2n(heap_next fp amount)<=w2n sp.
Proof.
intros C Roof Fp Sp Order Arg E.
assert(Fn:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in E;cbn[reserve_frame evaluate_body extra.OPT_MMAP]in E;rewrite Arg in E.
cbn[option.OPTION_BIND Basics.compose]in E;unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
destruct(evaluate(function_body guestFn_frame_mem_alloc,entry))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as <-].
destruct(frame_allocation_end entry u fp sp amount _ C Fp Sp Order Roof eq_refl Run)as(_ & _ & G & Fit);exact(conj G Fit).
Qed.
End QciK.

Module QbF1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4u Qlo Qrd QQ QaI Q2X QaC Qaj Qaq Qax QaF Qag QG Qbt QaA Qb5 Qxc.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbbJ QU QT QaT Qba QY Qbz Qc0 QhG QdT QiY QaLM Qic Qcu QN.
Local Opaque evaluate.
Import Qbyf QW9 QaZ Qlo Qf1 QZ Qali QIa.
Definition capacity_delta:=Op Sub [Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add [frame_slot 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(gas_addr(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(reserve_frame capacity_delta)(Seq(dynamic_clear slack_start capacity_delta)install_capacity).


Lemma eval_capacity_delta {F}(s:state 64 F) cap nc:has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.

Lemma reserve_and_clear_setup {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\locals t=locals s /\gas_cell t ev 24=Word base /\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)(proj1 Live) Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2 Live))))).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
pose proof(proj2(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:guest_arenas t).
{ destruct Au as(h & f & top & Ptr & Good);exists h,f,top;split;[unfold arena_pointers;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[|split;[congruence|split;[|lia]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(expanded_setup_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+ intros k I;rewrite Gt,Gv;apply Keys;exact I.
+ split;[intros a H;rewrite Wt by(apply scratch_frame_slot_disjoint;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold gas_cell;rewrite High;[exact Base|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa6.offset_equal ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End QbF1.

Module QbUT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4u Qlo Qrd QQ QaI Q2X QaC Qaj Qaq Qax QaF Qag QG Qbt QaA Qb5 Qxc.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbbJ QU QT QaT Qba QY Qbz Qc0 QhG QdT QiY QaLM Qic Qcu QN.
Local Opaque evaluate.
Import Qbyf QW9 QaZ Qlo Qf1 QZ Qali QIa.
Definition capacity_delta:=Op Sub [Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add [frame_slot 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(gas_addr(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(reserve_frame capacity_delta)(Seq(dynamic_clear slack_start capacity_delta)install_capacity).


Lemma eval_capacity_delta {F}(s:state 64 F) cap nc:has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.

Import QciK QbF1 Qae.
Definition reserved_capacity {F}(s:state 64 F)ev (base required:word 64):=
exists cap fp,gas_cell s ev 24=Word base /\gas_cell s ev 40=Word cap /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
scratchStart<=w2n base /\w2n required<=w2n cap /\w2n base+w2n cap<=w2n fp.
Lemma reserve_and_clear_capacity {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->reserved_capacity t ev base nc.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
pose proof(reserve_and_clear_setup s t ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run Live)as(_ & _ & Bt & _).
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)(proj1 Live) Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2 Live))))).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(reserve_frame_end s u _ fp sp (nc-cap)%w (proj1 M) SP Fp Sp Ord (eval_capacity_delta s cap nc Cap New) Alloc)as(Gp & FitQ).
exists nc,(heap_next fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.
End QbUT.

Module Qb8W.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4u Qlo Qrd QQ QaI Q2X QaC Qaj Qaq Qax QaF Qag QG Qbt QaA Qb5 Qxc.
Import string.
Import mlstring.
Open Scope N_scope.

Import QY QZ QbE QU Qbp QaK QbbJ QbUT Qct QgK Qa6.
Lemma expansion_tail_buffer {F}(s t:state 64 F)dst len addr size base newlen rv ev:
mapped s ->frame_record ev ->active_child s ev ->
eval s dst=Some(ValWord addr) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n addr ->w2n addr+size<=w2n ev ->has_word s(strlit "nlen")newlen ->
reserved_capacity s ev base newlen ->evaluate(expansion_tail dst len,s)=(Some(panSem.Return rv),t) ->placed_frame_buffer t ev.
Proof.
intros M Fr Ev D N Low High New (cap & fp & Base & Cap & Fp & Floor & Fit & EndCap) Run.
destruct(returning_sequence (dynamic_clear dst len) _ _ _ _ eq_refl Run)as(u & Clear & Rest).
destruct(returning_sequence (panLang.Store (gas_addr(strlit "ev")32) (Var Local(strlit "nlen"))) _ _ _ _ eq_refl Rest)as(v & Store & End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(dynamic_clear_range s u dst len addr size (proj1 M) D N ltac:(change(size+32<18446744073709551616);lia) ltac:(pose proof(w2n_lt ev);lia) Clear)as(Loc & Gl & W).
assert(A:eval u(gas_addr(strlit "ev")32)=Some(ValWord(ev+n2w 32)%w))by(apply gas_address_eval;now rewrite Gl).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(has_word u(strlit "nlen")newlen);unfold has_word in *;now rewrite Loc).
destruct(stored_word _ _ _ _ _ _ A V Store)as(_ & Length & Other).
assert(Gv:globals v=globals s)by exact(eq_trans(proj2(store_keeps_bindings _ _ _ _ Store))Gl).
assert(Data:memory_globals t=memory_globals v)by(exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 0) (panLang.Return(panLang.Const(n2w 0))) eq_refl v t _ (proj1(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Clear M))) End)).
apply(buffer_data_transfer v t ev Data);unfold placed_frame_buffer,load_table;exists fp;rewrite Gv.
assert(Keep:forall i,i=24 \/i=40 ->memory v(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;rewrite Other;[apply W;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);lia|intro E;apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;intuition lia]. }
unfold gas_cell in Base,Cap;rewrite (Keep 24 (or_introl eq_refl)),(Keep 40 (or_intror eq_refl)),Length,Base,Cap;cbn[theWord];auto.
Qed.
End Qb8W.

Module QbKE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4u Qlo Qrd QQ QaI Q2X QaC Qaj Qaq Qax QaF Qag QG Qbt QaA Qb5 Qxc.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbbJ QU QT QaT Qba QY Qbz Qc0 QhG QdT QiY QaLM Qic Qcu QN.
Local Opaque evaluate.
Import Qbyf QW9 QaZ Qlo Qf1 QZ Qali QIa.
Import QbF1 QaB.
Definition cap_name:=strlit "ncap".
Definition growth_choice:=match growth_arm with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition initial_capacity:=match growth_arm with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition proposed_capacity (c len:word 64):=if w2n c <? w2n len then (len+n2w 1024)%w else c.
Definition choice_state {F}(s:state 64 F)(c len:word 64):=
if w2n c <? w2n len then set_var cap_name(ValWord(len+n2w 1024)%w)s else s.
Lemma doubled_capacity {F}(s:state 64 F) cap:has_word s(strlit "cap")cap ->
eval s initial_capacity=Some(ValWord(cap*n2w 2)%w).
Proof. intro C;cbn[initial_capacity growth_arm expand_body function_body guestFn_extend_memory body eval extra.OPT_MMAP];rewrite C;reflexivity. Qed.
Lemma capacity_choice_run {F}(s t:state 64 F)c len:
has_word s cap_name c ->has_word s(strlit "nlen")len ->evaluate(growth_choice,s)=(None,t) ->
t=choice_state s c len.
Proof.
intros C L E.
change(evaluate(If(Cmp Lower (Var Local cap_name)(Var Local(strlit "nlen")))
(Assign Local cap_name(Op Add[Var Local(strlit "nlen");panLang.Const(n2w 1024)]))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,L in E.
cbn[ValWord]in E;change(word_cmp Lower c len)with(c <+ len)%w in E;rewrite word_lo_w2n in E;unfold choice_state.
destruct(w2n c <? w2n len);cbn[ValWord]in E.
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in E;cbn iota in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite L in E;cbn in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(n2w 1024+n2w 0:word 64)%w with(n2w 1024:word 64)in E;injection E as <-;reflexivity.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as <-;reflexivity.
Qed.
Lemma proposed_room c len:w2n len+1024<dimword 64 ->w2n len<=w2n(proposed_capacity c len).
Proof.
intros Fit;unfold proposed_capacity;destruct(w2n c <? w2n len)eqn:Small;[|apply N.ltb_ge in Small;exact Small].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1024:word 64))with 1024;rewrite N.mod_small by lia;lia.
Qed.

Theorem growth_arm_setup {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\gas_cell t ev 24=Word base /\w2n base+w2n newlen<=w2n ev /\
(forall k w,k<>cap_name ->has_word s k w ->has_word t k w).
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
pose proof(message_setup_same s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(reserve_and_clear_setup after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest Pa)as(Pu & Lu & Bu & Room).
split;[unfold P;apply(message_setup_same u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply leave_word;[congruence|unfold has_word;rewrite Lu;apply Keep;assumption].
Qed.
End QbKE.

Module Qb8X.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4u Qlo Qrd QQ QaI Q2X QaC Qaj Qaq Qax QaF Qag QG Qbt QaA Qb5 Qxc.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbbJ QU QT QaT Qba QY Qbz Qc0 QhG QdT QiY QaLM Qic Qcu QN.
Local Opaque evaluate.
Import Qbyf QW9 QaZ Qlo Qf1 QZ Qali QIa.
Import QbF1 QaB.
Import QbKE QbUT.
Theorem growth_arm_capacity {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->reserved_capacity t ev base newlen.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
pose proof(message_setup_same s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(reserve_and_clear_capacity after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest Pa)as(c & f & Bc & Cc & PtrFinal & Low & Le & Fits).
exists c,f;repeat split;try assumption;lia.
Qed.
End Qb8X.

Module QciL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4u Qlo Qrd QQ QaI Q2X QaC Qaj Qaq Qax QaF Qag QG Qbt QaA Qb5 Qxc.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbbJ QU QT QaT Qba QY Qbz Qc0 QhG QdT QiY QaLM Qic Qcu QN.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower (Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add [frame_slot 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match expand_body with Seq _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (If _ p _) _))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq (If expansion_cond growth_arm panLang.Skip)(expansion_tail clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(frame_slot 32)(Dec(strlit "cap")One(frame_slot 40)
(Dec(strlit "nlen")One(Op Add [Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:expand_body=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.

Import QbE QY QW9 Qb8W Qb8X QbUT Qct.
Theorem existing_capacity_buffer {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N) rv:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live Buf.
pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite seq_from_skip in B3 by(rewrite if_zero by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read entry ev 24 _ Ev (scalar_frame_access s ev 24 M Fr ltac:(lia) eq_refl) Base)as Slot.
remember(frame_slot 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Pe:P entry)by exact(message_setup_same s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
assert(R:reserved_capacity entry ev (n2w base) (n2w(len+size))).
{ destruct Buf as(f & Fp & _ & _ & EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold load_table in EndCap;unfold gas_cell in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap |- * by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(placed_frame_buffer u3 ev);exact(expansion_tail_buffer entry u3 clear_address expand_quantity (n2w(base+len)) size (n2w base)(n2w(len+size)) rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) New R B3).
Qed.
End QciL.

Module QciM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q4u Qlo Qrd QQ QaI Q2X QaC Qaj Qaq Qax QaF Qag QG Qbt QaA Qb5 Qxc.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import QbbJ QU QT QaT Qba QY Qbz Qc0 QhG QdT QiY QaLM Qic Qcu QN.
Local Opaque evaluate.
Import QW9 QbKE QaK.
Import Qb8W Qb8X QbUT Qct.
Theorem growth_preserves_buffer {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N)(fp sp:word 64) rv:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->placed_frame_buffer s ev ->placed_frame_buffer t ev.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live Buf.
pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
assert(Pe:P entry)by exact(message_setup_same s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(growth_arm_setup entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch Pe)as(Pm & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Branch (M:mapped entry)).
assert(Lm:has_word mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read mid ev 24 _ (proj1(proj1(proj2(proj2 Pm)))) (scalar_frame_access mid ev 24 Mm Fr ltac:(lia) eq_refl) Bm)as Slot.
unfold clear_address;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(growth_arm_capacity entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch Pe)as Reservation.
change(placed_frame_buffer u3 ev).
exact(expansion_tail_buffer mid u3 clear_address expand_quantity (n2w(base+len)) size (n2w base) (n2w(len+size)) rv ev Mm Fr (proj1(proj1(proj2(proj2 Pm)))) A (Keep (strlit "expand_by")(n2w size) ltac:(discriminate) Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep (strlit "nlen")(n2w(len+size)) ltac:(discriminate) New) Reservation Tail).
Qed.
End QciM.

Module Qcvf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwx QEC.
Import QJl QGX.
Import QIa Qic.
Import QW9.

Import QJp.
Import Qct.
Import QciL QciM.
Lemma placed_expansion_buffer_after {F} op(u v out:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first val:
(op=244 \/op=250) ->mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached(setup_prefix op)u expand_body v ->message_setup_state v ev rec root bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(expand_body,v)=(Some(panSem.Return val),out) ->
placed_frame_buffer v ev ->placed_frame_buffer out ev.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand Buf;pose proof Buf as(fp & Fp & Floor & Len & Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(handler_request_bound op u v Op (proj1 Mu) R)as(amount & Sz & Bound).
destruct(proj1(proj2 Pv))as(f & sp & Fp' & Sp & Ord & Below);rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite <-E;exact Sz').
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(existing_capacity_buffer v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount) val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia) Expand Pv Buf).
- exact(growth_preserves_buffer v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand Pv Buf).
Qed.
End Qcvf.

Module QanP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad Qca.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwx QEC.
Import QJl QGX.
Import QIa Qic.
Import QW9.

Import Qbq Qh8 Qay Qkd Qbc.
Import Qpa QaJJ QWM.
Import QJp Qbp.
Import QaK QQ Q4R QgK Qct QiH Qa6 QaI QaC Qcm.
Import Qak6 QRT Qaly Qbry Q3o QNF.
Import Qcve Qbye Q9u.
Import Qcvf Q8x.
Import QadX QamK.
Definition remaining_setup_call f:=post_price_allow f &&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)remaining_setup_call(setup_prefix op)=true /\
fallthrough_check buffer_setup_leaf remaining_setup_call(after_code_lookup op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;auto. Qed.
End QanP.

Module QTN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import SourceSemantics Parameters.


Import Qyy QGl Qaw QaY Qfq Qai QeB QZ QfV QfN QN QT.
Import QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh.
Import Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay Qbb Qbr Qfa.
Import QG Qbm QbN QeG Qau QQ Qao Qa1 Qag Qaj Qaa QbJ.
Import QaV Qcz Qew Qfc QcI QdX Qbq Qa0 Qa5 Qad Qae Qan.
Import QbR Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF.
Import Qbc Qcr Qdi QdP Qb9 QdA Qav QY Qat QdZ Qap Qdd.
Import QcN QeK QdV Qex Qfj Qc9 Qfl Qcp QdW QfR Qfo QfO.
Import QfD Qfh QfZ QeY Qf2 QfK Qf5 QfS QfM Qf6 QfT Qfv.
Import QfA Qd5 QeV Qgd Qge QaP Qf8 Qgg Qcg Qax Qgn Qgl.
Import Qgm Qfs QaA Qek Qgp Qgi Qc2 QfX QcT Qgq Qgj QfP.
Import QfI QfJ Qbu Qb7 Qdz Qgs Qb4 Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE QgI Qgw QdY QeQ Qb2 Qgr.
Import Qc4 QcV QdN Qac Qaz QeI Qet Qa2 Qar Qcd Qd3 QdC.
Import Qe2 QaE Qbj QaR Qcq QcO QaX Qey Qgx QbH Qam QbT.
Import Qbd QeM Qdq Qbe QbI Qfk Qb8 Qhj Qil Qe8 Qcx QcB.
Import QcX Qe3 Qfg Qcb Qb6 Qia Qfy Qx5 Qou Qhw QM3 QER.
Import Qul Qa7 QGg Qr2 QvR QsV QfB Qbx Qcn QIY QUL.
Import QTa Qe0 QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD.
Import QVo Qqf QaH Qbi QO5 QO6 Qy9 Qsf Qg6 QDC.
Import Qgo QMK QLD QKZ QLt QWO QhW QVp QWZ QXa QXC.
Import QaF QaO Qqj Qg0 QhG Qc0 Qbz QbD Qq2 QuC Qkd.
Import Qhf QaI QaC Qa6 QaZ QaM Qo2 Qrr QmZ QaT Qfn.
Import QrD Qll Qqe Qr1 Qcc QuJ Qk1 Qbs QeC Qcv Qem QlT.
Import Qth Qu7 Qvu QvH QbE QdT Qft Qg8 Qjn QbL QbS.
Import Qu8 Qtm QtZ Qw5 Qwc Qvr Qca QaW QcY Qqv.
Import Qko Qcu Qbg Qvl Qv6 Qeg Qi6 QvZ Qef Qb0 Qyo QgU.
Import Qt2 Qy4 Qhb Qzx QfC QmQ Qzp Qkr QrT.
Import Qur Qqp Qzq QmY Qjo Qp7 QmM Qb5 Qrd Qxc Qbt.
Import QbG Q7f Q4R Q2X Qbo Qxn Q9u Qbp Q3o Q8x Qcf Qwx.
Import QWM QRT QEC Qf1 Q2Y Q1G Qba Q7g Qacq QYt Qak6.
Import QuI Qami Qaly QNF Qct QgK Qal6 Qja Q14 QaeE.
Import QahA.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QadX.

Import Qth.
Import Qu8 Qtm.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qar QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QaL Qbu Qqp.
Import Qrd Qan Qbt.
Import QbG Q7f Q4R Qxc Q2X Qbo Qb5 Qaj.
Import Qxn Q9u Qbp QmM.
Import Q3o Q8x Qcf.

Import QRT QEC.
Import Qbx Qf1 Q2Y Q1G Qba Qa6.
Import Q7g Qacq.
Import Qwx QWM QJl Qadq.
Import QGX QanZ QahA QgK Qct.
Import Qkj QanP QamK.
Import Qbyd Q2f QbE Qaq.
Definition price_entry_state {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first /\lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\ordered_message_handles s bs msg.
Lemma price_entry_data {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
price_entry_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->price_entry_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B(P & I & H);split;[eapply message_setup_same;eassumption|split;[eapply lookup_indexes_data;eassumption|unfold ordered_message_handles in *;now rewrite(f_equal fst E:memory t=memory s)]].
Qed.
Theorem gas_price_entry {F}(u t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first f args body ls rt r:
mapped u ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
price_entry_state u ev rec root bs pl rows n bo arr tx log builder msg fence first ->
QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(r,t) ->
price_entry_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mu Fr Root Sep Kind (Live & Ix & Handles) Enter Run;pose proof Enter as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock u))in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=expansion_cost \/body=function_body guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look).
- left;assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb [One;One;One;One]);(strlit "n1",Comb [One;One;One;One]);(strlit "s2",Comb [One;One;One;One]);(strlit "n2",Comb [One;One;One;One])],(expansion_cost,Comb [One;One])))by(vm_compute;reflexivity).
exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
assert(W:forall addr,(forall i,List.In i [32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory u addr).
{ intros addr Away;assert(Safe:table_writes_separate body en addr).
{ destruct B as[->| ->].
- apply(expansion_cost_separates_address en ev addr (proj1 Mu) Ev);apply Away;cbn;auto.
- apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 Mu) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i [<-|[<-|[]]];apply Away;cbn;auto. }
exact(run_memory_cell body en addr (proj1 Mu) Safe (body,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 Mu) Enter) r t Run).
}
pose proof(setup_helper_globals en t body r B (proj1 Mu)Run)as G.
split;[exact(message_setup_slot_frame u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep G Dom End W Live)|].
pose proof Ix as((hp & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory u a).
{ intros a Hi;apply W;intros i In Eq;rewrite Eq in Hi;destruct Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Hi by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia. }
assert(Key:lookup_key u bs tx heap_limit).
{ left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]. }
split;[exact(proj1(lookup_heap_frame u t bs pl rows n bo arr tx log builder msg fence first hp heap_limit Ix Key H G Dom End Keep))|].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory u)msg j).
{ intros j Off;unfold load_table;f_equal;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End QTN.

Module QjJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhD QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcn Qbk QQ Qah ProtectedGlobal QbG Qad Qae Qaa.
Import QeO Qfd.
Import Qaj Qez Qim Qiw QiD Qei QY QZ.
Import Qf1 Qd8 Qel Qao Qbt Qan Qbg Qa7 Qa4 Qab QhH Qe5 Qaf.
Import QdU Qir Qee QbL QaU Qjf QaO QaF QbC Qag.
Import Qii QiR QdM Qhp.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qk4 Qj6.
Import Qeg QKh Qcu.
Import QmQ QgU.
Import Qjo QmY Qb7 Qbu QaL Qjp.
Import QiG Qqe Qez QID Qca QQ QRQ Qaga Qty Qaj QaC.
Import QbE Qja Qg6 Qbyd Q2f QTN.
Definition lookup_handles {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\ordered_message_handles s bs msg.
Lemma operand_binding_lookup_handles {F}(s t:state 64 F) key f args ev cost bs pl rows n bo arr tx log builder msg fence first:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
binding_reaches s t key f args ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Ev (vs & p & ls & sh & val & z & Args & Look & Run & ->) (Ix & Handles).
set(en:=set_locals ls(dec_clock s))in *.
assert(Transfer:lookup_handles z bs pl rows n bo arr tx log builder msg fence first ->lookup_handles(set_var key val(set_locals(locals s)z)) bs pl rows n bo arr tx log builder msg fence first).
{ intros(Iz & Hz);split;[exact(lookup_indexes_data z (set_var key val(set_locals(locals s)z)) bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)|exact Hz]. }
apply Transfer.
pose proof Ix as((hp & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _).
pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as High;change(w2n ev+280<=2965299200)in High.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=scratchStart)in Lim.
assert(Frame:globals z=globals s /\forall a,w2n a+8<=w2n hp ->memory z a=memory s a).
{ unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(active_frame_read en ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp val Ev Read Run)as(Gl & _ & Mem).
split;[exact Gl|intros a A;apply Mem;intro Eq;rewrite Eq,frame_slot_offset in A by lia;lia].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(to_address_masked_writes en z ev val (proj1 M) Ev ltac:(lia) Run)as(Gl & Mem).
split;[exact Gl|intros a A;apply Mem;left;lia]. }
destruct Frame as(G & Keep);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
assert(Key:lookup_key s bs tx heap_limit).
{ left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]. }
split;[exact(proj1(lookup_heap_frame s z bs pl rows n bo arr tx log builder msg fence first hp heap_limit Ix Key H G Dom End Keep))|].
assert(Slots:forall j,j+8<=176 ->load_table(memory z)msg j=load_table(memory s)msg j).
{ intros j Off;unfold load_table;f_equal;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End QjJ.

Module Qa1C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qj3 QIE Qs3 Qd1.
Import Qgo Qa3.
Import QDC.
Import Qhj Qkq Qa2 QbT.
Import QhW QO5.
Import QaH QjJ Qja Q2f QbE.
Lemma message_output_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop (blk:bool) spec item:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,List.In i [104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
assert(OffMsg:forall i,List.In i [104;112;120;168] ->w2n(msg+n2w i)%w=w2n msg+i).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply frame_slot_offset;pose proof(w2n_lt hp);lia. }
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| |]].
+ unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In;unfold base in *;destruct blk;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(_ & _ & Roof).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite OffMsg in Eq by exact In.
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Theorem message_output_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall i,List.In i [104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(message_output_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop false _ c G H Cin ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(message_output_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop false (Build_record_table 8 20 24 32) a G H (or_introl eq_refl) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(message_output_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop true _ b G H Bin ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qa1C.

Module Qcvg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qj3 QIE Qs3 Qd1.
Import Qgo Qa3.
Import QDC.
Import Qhj Qkq Qa2 QbT.
Import QhW QO5.
Import QaH QjJ Qja Q2f QbE.
Import Qa1C Qazt.
Lemma message_output_handles {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(forall i,List.In i [104;112;120;168] ->a<>(msg+n2w i)%w) ->memory t a=memory s a) ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first /\lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((R & C & Ix) & Handles) G H Pt Al Span Bg Tg D B K.
pose proof(message_output_fields_frame s t bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) hp stop (or_intror(conj eq_refl eq_refl)) G H Pt Al Span Bg Tg D B K)as Gt.
pose proof(message_output_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop R H Pt(proj1 Span) C Ix D B K)as CI.
split;[exact Gt|split;[exact(conj(seed_runtime_message t bs pl rows n bo arr tx log builder msg fence first Gt)CI)|]].
pose proof R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Top & End & _);unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Fit:forall j,j<=168 ->w2n(msg+n2w j)%w=w2n msg+j)by(intros j Off;apply frame_slot_offset;pose proof(w2n_lt hp);lia).
assert(Slots:forall j,j=152 \/j=160 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j J;unfold load_table;rewrite K;[reflexivity|rewrite Fit by lia;lia|].
intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Fit in Eq by lia;lia. }
unfold ordered_message_handles in *;rewrite (Slots 152 (or_introl eq_refl)),(Slots 160(or_intror eq_refl));exact Handles.
Qed.
End Qcvg.

Module Qdb7.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QvS.
Import QvT.
Import QbM QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH Qks QjF.
Import Qdm Qbz QQ QBL Qkc QbL QZ.
Import QDN Qvd QsN Qev Qee QaU Qag Qac QbS.
Import QpP QoA.
Local Opaque evaluate.
Import Qck Qoe QaS Qco Qau QeW Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbG Qbt Qan Qa4.
Import QeS QrK Qoe QbS Qck Qx7 QmT.
Import QoU Qbm QgG QEs QcY Qab.
Import QFs.
Import QOA QcD Q1x Qjx Q3j QeX Quk Qbp Qcc Q8a QbC Qaq QaC QaI QkW Qd2 Qca.
Import QhG QGQ Q2b Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4D.
Import asm.
Import panLang.
Import Qe0 QPf QKR.
Import Parameters.
Import Qlx.
Import QtR Qnh Qo8 Qaa.
Import QBM QBN.
Import QIy Qbv Qqt QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6J.
Import Qpf.
Import QCG QmH.
Import Qvn QF1 QGk Qn2.
Import QG5 QaaT QaG.
Import Qagx.
Import QaFp QaK QhP QhF QavS Qbz.
Import Qayc.

Import asm.
Import QEQ QbQ QaA.
Import panLang.
Import QNO QuI QQ5 Qhk.
Import QajS Qazt Qad Qcn Qae QaW Qab QGr Q0w Qaq.
Import Qalh Q4Q QabP Qjw Qai QQ Qat Q9E QhF QaY.
Import Qaqc.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start after_delegation_test s ->lower<=clock(snd(evaluate(after_delegation_test,s))) ->
w2n addr<scratchStart ->forall initial site args,calls_here site(strlit "compute_jumpdests")args ->
preserves_invocation after_delegation_test s (tracked_word addr initial) site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_return_time _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(initialized_bitmap_arenas start u site args lower M B U P Here Site ltac:(lia))as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mu)in Look.
exfalso;exact(evm_safe_callee_sound 6 _ bitmap_no_error _ _ _ _ Look (set_locals ls(dec_clock u)) t x (proj1 Mu) Run). }
destruct(bitmap_call_length u t args b ls rt v Mu Enter Run)as(len & -> & Len & Fit).
destruct(compute_jumpdest_footprint (set_locals ls(dec_clock u)) t len fp sp v (proj1 Mu) Len Fit Fp Sp Order Run)
as(bm & _ & Lo & _ & _ & Keep);unfold tracked_word in *;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)after_delegation_test)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaw Qcvg QjJ.
Theorem finished_dispatch_tables_indexed {F}(start en s t:state 64 F)lower child bs pl rows n bo arr tx log builder msg fence first rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_message_tables t bs pl rows n bo arr tx log builder msg fence first /\lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M B U P Root Ev Cells Fr Link At Ix G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 6) after_delegation_test Checks s t _ (path_code _ _ (proj1 Me) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_output_handles s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix G Ptr _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I).
Qed.
End Qdb7.

Module QcMC.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qqz QvA Qb5 QeP QrM.
Open Scope N_scope.
Import Qff Qpo QsY Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB1 Qqz Qbf Qec QeP.
Import QcY QpO Qc0.
Import Qa6 QbD QvS.
Import QvT.
Import QbM QzN QBj Qob Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBd QAE QhV.
Import Qfd QfH Qks QjF.
Import Qdm Qbz QQ QBL Qkc QbL QZ.
Import QDN Qvd QsN Qev Qee QaU Qag Qac QbS.
Import QpP QoA.
Local Opaque evaluate.
Import Qck Qoe QaS Qco Qau QeW Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbG Qbt Qan Qa4.
Import QeS QrK Qoe QbS Qck Qx7 QmT.
Import QoU Qbm QgG QEs QcY Qab.
Import QFs.
Import QOA QcD Q1x Qjx Q3j QeX Quk Qbp Qcc Q8a QbC Qaq QaC QaI QkW Qd2 Qca.
Import QhG QGQ Q2b Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4D.
Import asm.
Import panLang.
Import Qe0 QPf QKR.
Import Parameters.
Import Qlx.
Import QtR Qnh Qo8 Qaa.
Import QBM QBN.
Import QIy Qbv Qqt QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.
Import Q6J.
Import Qpf.
Import QCG QmH.
Import Qvn QF1 QGk Qn2.
Import QG5 QaaT QaG.
Import Qagx.
Import QaFp QaK QhP QhF QavS Qbz.
Import Qayc.

Import asm.
Import QEQ QbQ QaA.
Import panLang.
Import QNO QuI QQ5 Qhk.
Import QajS Qazt Qad Qcn Qae QaW Qab QGr Q0w Qaq.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->handler_frame_cells ev ->
gas_cell en ev 112=panSem.Word msg ->(forall i,List.In i [104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
preserves_phrase dispatch_body en (tracked_word addr initial) delegated_result_tail.
Proof.
intros M Ev Cells V Away Below.
refine(invariant_check_sound _ _ _ (tracked_word_frame addr initial) dispatch_final_leaf _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure s z o (path_code _ _ (proj1 M) _ _ Visit) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)delegated_result_tail)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaw Qcvg QjJ.
Theorem delegated_result_tables_indexed {F}(en s t:state 64 F)child bs pl rows n bo arr tx log builder msg fence first:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(delegated_result_tail,s)=(None,t) ->active_message_tables t bs pl rows n bo arr tx log builder msg fence first /\lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Cells Fr Link At Ix G Run;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 0) delegated_result_tail Checks s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(message_output_handles s t bs pl rows n bo arr tx log builder msg fence first hp hp Ix G Ptr _ Al (conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left)) Dom Byte _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr.
- intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a (memory s a) M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
End QcMC.

Module Qa6L.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 QGg Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn.
Import QIY Qyy QUL QTa Qe0.
Import QNA QhF Qaq Qf7 Qc6 QVn QV9 QqE QOE QTD QVo Qqf.
Theorem dispatch_ext_child_rows input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) child floor account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
child_access_rows ex floor child account storage ->child_message_links ex child msg ->frame_record child ->
w2n bs<=w2n(table_address account) ->w2n bs<=w2n(table_address storage) ->(forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
exists top,child_access_rows ef top child account storage /\child_message_links ef child msg.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query R Links Fr LA LB Ord Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(dispatch_ext_code_words input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys Active LocalSite U P Time G Order Floor Key Fit Query Run)as(Gef & We).
pose proof G as(h0 & o0 & f0 & w0 & _ & _ & _ & _ & _ & _ & MsgEnd & First & _).
assert(Lef:child_message_links ef child msg)by(exact(recipient_keeps_links ex ef dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia) Ord We Links)).
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
pose proof(child_access_rows_frame ex mark _ _ _ _ Entry R)as Rm;pose proof(child_message_links_frame ex mark _ _ (f_equal (@memory _ _)Entry)Links)as Lm.
destruct(owned_transaction_mark_rows mark after bs pl rows n bo arr tx log builder msg fence first owns child floor account storage row target "addr" Cover Mm Gm Fr Rm Lm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & La & ha & Ra).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Rpair:message_tables_owning result bs tx msg fence first owns /\child_message_links result child msg /\exists h,child_access_rows result h child account storage).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga|].
exact(conj(child_message_links_frame after result _ _ (f_equal (@memory _ _)Hit)La)(ex_intro _ ha(child_access_rows_frame after result _ _ _ _ Hit Ra))).
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_transaction_mark_rows m z bs pl rows n bo arr tx log builder msg fence first owns child ha account storage row target "addr" Cover M2 G2 Fr(child_access_rows_frame after m _ _ _ _ Fm Ra)(child_message_links_frame after m _ _ (f_equal (@memory _ _)Fm)La)(or_introl eq_refl) A Fit Query W)as(G3 & Lz & hz & Rz).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
pose proof(reached_trans _ _ _ _ _ _ LocalSite Where)as At.
destruct(dispatch_block_child_rows input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v child hz account storage D Sys Active At U P G3 Floor K3 Fit Query Rz Lz Fr LA LB Ord Read Time)as(hl & Rl & Ll).
pose proof(proj1(dispatch_block_lookup_words input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active At U P G3 Floor K3 Fit Query Read Time))as End.
split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End|].
exact(conj(child_message_links_frame last result _ _ (f_equal (@memory _ _)Final)Ll)(ex_intro _ hl(child_access_rows_frame last result _ _ _ _ Final Rl))). }
destruct Rpair as(Gr & Lr & hr & Rr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & _ & _ & _ & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdd.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(owned_runtime_message result bs pl rows n bo arr tx log builder msg fence first owns Gr Cover)as Rt.
destruct(rebase_child_rows result bs pl rows n bo arr tx log builder msg fence first child hr account storage Rt Rr(proj1 Lr)(proj2 Lr))as(h' & H' & _ & _ & R').
assert(Eq:hp=h')by(change(heap_ptr_at result hp)in H;unfold heap_ptr_at in H,H';rewrite H in H';now injection H');subst h'.
assert(High:forall addr,scratchStart<=w2n addr ->memory lookup addr=memory result addr)by(intros addr Above;exact(matched_account_return_mark input ctxt s0 k (function_body guestFn_ext_code_of) ex result lookup addr D (reached_trans _ _ _ _ _ _ Sys Site) Matched Above)).
pose proof(child_rows_heap_scratch_frame result lookup hp child account storage R' Fr Dom Byte Old High)as Rk.
assert(Lk:child_message_links lookup child msg).
{ refine(recipient_keeps_links result lookup dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord _ Lr).
intros addr [(Low & End)|(Above & _)];[apply Old;lia|exact(High addr Above)]. }
destruct(code_return_child_rows lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv hp child account storage (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order)Fr Rk Lk Code)as(top & Rc).
exists top;exact(conj(child_access_rows_frame codefin ef _ _ _ _ Exit Rc)Lef).
Qed.
End Qa6L.

Module Qbju.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qal5 QacO QeN QTs Qj3 Qs3 QaH Qh3 Qae Qbi QaX.
Import QcE QaD QcS.
Import Qof Qah2 QIE Qbff.
Import Qpg Qbhf.
Import Qbk QOS.
Import Qba QaA Qbjh QaA8 QlC Qa8 QcP Qbx Qaq.
Import Qbmc QNF Qct QgK.
Import Q2f QaN QbE.
Lemma handles_data {F}(s t:state 64 F)bs msg:memory_globals t=memory_globals s ->ordered_message_handles s bs msg ->ordered_message_handles t bs msg.
Proof. intros D;unfold ordered_message_handles;now rewrite(f_equal fst D:memory t=memory s). Qed.
Lemma allocated_copy_handles {F}(s t:state 64 F) name src rest bs msg ret:
mapped s ->allocated_through(w2n msg+176)(globals s) ->ordered_message_handles s bs msg ->
evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists u last,mapped u /\ordered_message_handles u bs msg /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M (hp & Ptr & ML & Ceiling) Buf Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 M) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at s p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(returning_sequence (copy_twenty name src) rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(K:has_word before name hp)by apply bind_same.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(mapped_preserved _ _ _ _ Copy Mb)|split;[|split;[exact Tail|now rewrite Exit]]].
assert(Keep:forall i,i+8<=176 ->load_table(memory u)msg i=load_table(memory s)msg i).
{ intros i Small;unfold load_table;f_equal;rewrite(Kept _);[exact(f_equal(fun m=>m _)Mem)|left].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Buf.
Qed.
End Qbju.

Module QGJ.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qj3 QIE Qs3 Qd1.
Import Qgo Qa3.
Import QDC.
Import Qhj Qkq Qa2 QbT.
Import Qja QjJ Qbju QLt QLD Q8c.
Lemma low_lookup_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->w2n key+20<=w2n bs ->lookup_key s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & _ & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I & O)E D B;exact(conj(lookup_indexes_data s t bs pl rows n bo arr tx log builder msg fence first I E D B)(handles_data s t bs msg E O)).
Qed.
End QGJ.

Module Qdb8.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 QGg Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn Qbl Qaxr QNO QajS QuI QgW Qat1 QapF.
Import Qahh QNA QIY Qe0.
Import Qqf Qc6 QhF Qar Qa6L Qf7 Qaq Qad QtR.
Import QbE QGJ Q14 Qja QjJ Q2f.
Theorem indexed_delegated_code_rows input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child floor account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->lookup_handles warmed bs pl rows n bo arr tx log builder msg fence first ->lookup_key warmed bs tx key ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->child_access_rows warmed floor child account storage ->child_message_links warmed child msg ->frame_record child ->
w2n bs<=w2n(table_address account) ->w2n bs<=w2n(table_address storage) ->(forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w) ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\message_tables_owning post bs tx msg fence first owns /\lookup_handles post bs pl rows n bo arr tx log builder msg fence first /\exists top,child_access_rows post top child account storage /\child_message_links post child msg.
Proof.
intros D start Sys Active At U P Time base owns G (Ix & Oh) Mode Order Floor K Al Gap Rows Links Fr Fa Fb Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(dispatch_ext_code_words input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) D Sys Active (reached_trans _ _ _ _ _ _ At Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as(End & Keep)end.
lazymatch type of Call with evaluate(_,?ex)=_=>destruct(dispatch_ext_child_rows input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) child floor account storage D Sys Active (reached_trans _ _ _ _ _ _ At Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) (child_access_rows_frame warmed ex _ _ _ _ eq_refl Rows) Links Fr Fa Fb Ord Call)as(top & R & L)end.
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(initialized_lookup_indexes input ctxt s0 k sys ex ef lower key val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active(reached_trans _ _ _ _ _ _ At Entry)) U P Time Floor (lookup_indexes_data warmed ex bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl) Order eq_refl (lookup_key_data warmed ex bs tx key Mode eq_refl eq_refl eq_refl) Call)as Ifin end.
assert(Ordfin:ordered_message_handles ef bs msg).
{ pose proof G as(h & _ & _ & _ & _ & _ & _ & _ & _ & _ & Top & Lim & _).
assert(Slots:forall i,i+8<=176 ->load_table(memory ef)msg i=load_table(memory warmed)msg i).
{ intros i Off;unfold load_table;rewrite Keep;[reflexivity|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Oh. }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|split;[eapply (lookup_handles_data ef);[exact(conj Ifin Ordfin)|reflexivity|reflexivity|reflexivity]|];exists top;split;[eapply (child_access_rows_frame ef);[reflexivity|exact R]|exact L]]]]].
Qed.
End Qdb8.

Module QcMD.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 QGg Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn Qbl Qaxr QNO QajS QuI QgW.
Import Qe0 QzF QZ Qbz QiI QWA Qaqc QaxN Qat1 Qahh Qca Qaq Qh0 QQ5.
Import QaE0 QNA QIY QYs QGq Qxk QEQ Q2I Qcm QtR Qayc QpB QhF.
Import Qa6L Qf7 Qc6 Qqf QbE.
Import QGJ QjJ Q2f.
Import Qaq7 Qb1i QaNT QapF QaH Qja QO5.
Lemma copied_guard_lookup {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
delegation_copy_observation s t hp stop ->aligned 3 hp ->w2n hp+24<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\lookup_key t bs tx hp.
Proof.
intros((G & C & A & B) & O) Gt (Ptr & Gl & Obs) Al Span Dom Byte.
assert(Pt:heap_ptr_at t stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof G as(h & _ & _ & _ & P & _ & _ & Bs & Tx & Fence & Msg & Hi & _);unfold heap_ptr_at in P;rewrite Ptr in P;injection P as <-.
assert(Keep:forall x,w2n x+8<=w2n hp ->memory t x=memory s x)by(intros x H;apply Obs;now left).
split;[split;[split;[exact(seed_runtime_message t bs pl rows n bo arr tx log builder msg fence first Gt)|split]|]|].
- exact(linked_cache_older_words s t hp stop tx _ C Ptr Pt ltac:(lia) ltac:(lia) Dom Byte Keep).
- exact(read_indexes_block_words s t bs pl rows n bo arr tx log builder msg fence first hp stop G (conj A B) Ptr Pt ltac:(lia) Dom Byte(fun x _=>Keep x)).
- assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j L;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact O.
- right;exact(copied_address_read_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop G A B Ptr Pt Al ltac:(lia) Dom Byte Keep).
Qed.
End QcMD.

Module Qb8Y.
Import Qyy QGl Qaw.
Import QaY.
Import Qfq.
Import Qai QeB QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qea Qeo Qch QcL QbA Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbJ QaV Qcz Qew Qfc QcI QdX Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF QZ Qbc QG Qcr.
Import Qdi QdP Qb9.
Local Opaque guestAst guest_table.
Import QdA.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdZ Qdd.
Import QcN QeK QaV Qbr QdV Qbm Qex Qfj Qc9 Qfl Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfZ QeY.
Import Qf2 QfK.
Import Qf5 QfS QfM Qf6 QfT Qfv QfA Qd5 QeV QfD Qap.
Import Qgd Qge.
Import QaP Qf8 Qgg Qcg.
Import Qgn Qgl Qgm Qfs QaA.
Import Qgp Qgi Qc2 QfX QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbJ Qek Qax Qah.
Import Qgs Qb4 QdW.
Import Qf9 Qfz QbF QgH Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeQ.
Import Qb2 Qgr Qc4 QcV QdN Qac.
Import Qaz QeI.
Import Qet Qa2 Qar Qcd Qd3 QdC Qe2 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbH Qam.
Import alignment.
Import QbT Qbd QeM Qdq.
Import Qbe QbI Qfk Qb8.
Import Qhj.
Import Qil Qe8 Qan Qcx QcB QcX Qcg Qe3 Qfg Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qx5 Qou Qhw.
Import QM3 QER Qul Qa7 QGg Qr2 QvR Qcd QsV QfB.
Import Qbx.
Import Qcn Qbl Qaxr QNO QajS QuI QgW.
Import Qe0 QzF QZ Qbz QiI QWA Qaqc QaxN Qat1 Qahh Qca Qaq Qh0 QQ5.
Import QaE0 QNA QIY QYs QGq Qxk QEQ Q2I Qcm QtR Qayc QpB QhF.
Import Qa6L Qf7 Qc6 Qqf QbE.
Import QGJ QjJ Q2f.
Import Qaq7 Qb1i QaNT QapF QaH Qja QO5.
Import QbBQ Qbyd.
Lemma fee_lookup_handles {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->lookup_key s bs tx key ->
evaluate(fee_for fee,s)=(None,t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\lookup_key t bs tx key.
Proof.
intros M Fr Ev (Ix & Order) Key Run;destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & G & Words).
pose proof Ix as((hp & _ & _ & _ & H & _ & Lim & Bs & Tx & Fence & Msg & First & _) & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fit;apply Words;intro Eq;rewrite Eq in Fit;rewrite frame_slot_offset in Fit by(destruct Fr as(_ & End & _);change(w2n child+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;pose proof(proj1 Fr);lia. }
destruct(lookup_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H G Dom Byte Keep)as(It & Kt).
split;[split;[exact It|]|exact Kt].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j L;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
End Qb8Y.

Module Qb1j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdq Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qej QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcF Qe7 Qfp Qe4 Qgf QhE Qt1 QcO.
Import QcS Qcf Qe9 Qcr QaC QmU QmE Qi2 QcE QeN.
Import lemmas.
Import Qbx QaA QeZ Qat Qp4 Qi2.
Import panLang.
Import QjZ Qej QbH Qah Qqk.
Import Parameters.
Import alignment.
Import Qfe Qa0 Qhk Qb6 Qs2 QcU QaR.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdP Qam Qe4.
Import Qba Qao QOL QEj Qbp Qag Qaf Qab QcP QqB Qcv Qbn Qfx.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFo Qi9 Qa8.
Import QW7 QIO.
Import Qxo Qqg.
Import QSP.
Import Qfy QfB QVQ QbI Qaz.
Import Qvx Qbd.
Import Qct QsG Q1Q.
Import Qg6 QaH QI7 QgW Qcf.
Import Qar Qbe Qup Qbi.
Import QaX Qpg Qb0 Qaw.
Import QQB QWN.
Import Qsf.
Import Qh3 QbK Qkq Qj3 QIE Qs3 Qd1 Qa2.
Import Qa3.
Import Q8c.
Import QLD QLt QDC.
Import Qgo.
Import QhW.
Import Q2f QbE.
Theorem warm_set_keeps_handle_order {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->ordered_message_handles s bs msg ->gas_cell s msg 152=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->ordered_message_handles t bs msg.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_ & Cell) & _);change(gas_cell s msg 152=Word(table_address r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold gas_cell.
apply(W base len _ L Le End (proj1(apart_as_segments _ _)Away base len Own));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Keep:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Off;unfold load_table;f_equal;apply(W fence (w2n first-w2n fence));pose proof(Bounds fence (w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(L & Len & End);try assumption.
- exact(proj1(apart_as_segments _ _)Away fence (w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Idx.
Qed.
End Qb1j.

Module Qdb9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QaF QaO QT QN Qqj Qg0 Qaj Qa1.
Open Scope N_scope.
Import QU QQ QY QhG Qc0 Qaq QbD Qq2 QuC.
Import Qkd Qhf QaI QaC Qa6 QaZ QaM.
Import Qo2 Qrr QmZ QaT Qau QJ Qfn QrD.
Import Qll Qqe Qr1 QaL Qbu Qb7 Qag Qcc QuJ Qk1 Qbz Qa5 Qbs Qat QeC Qcv Qem QlT Qao.
Import Qth.
Import alignment.
Import Qu7 Qvu QvH Qaf Qab Qaa Qax QbE QdT Qft Qak QZ Qg8 Qjn QbL Qqe QG QbS QJ.
Import SourceSemantics Parameters.
Import Qu8 Qtm.
Import QtZ Qw5 Qwc Qvr Qad.
Import QaW QcY Qqv Qko Qcu Qbi Qbg QqE Qvl Qv6 Qeg Qf7 Qc6 Qi6 QvZ Qah ProtectedGlobal QaX Qef Qb0.
Import Qyo QgU Qt2 Qy4 Qhb.
Import Qzx QfC.
Import QmQ Qzp Qkr.
Import QrT.
Import Qac Qag.
Import Qzq QmY Qjo.
Import Qur Qp7 QmM QaL Qbu Qqp.
Import Qxn Qb5 Qrd Qxc Qan Qbt.
Import Qwo QIQ QI7 QgW Qd1 Qaw QaJ Qcf Qar Qam Qbl Qca QaK.
Import Qbx QaA Qfx QhI QaD Qaj.
Import QaqL QOD.
Import Q1G Qaqv Qal5.
Import Q3o Qct QgK.
Import QLD QLt Qg6.
Import Qaz Q14 Qaoh QamZ Qsf QhW Qar1.
Import QaH Qja QGJ QjJ Qb1j Qbju Qqf.
Theorem warming_lookup_handles {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->lookup_key s bs tx addr ->has_word s(strlit "addr")addr ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\lookup_key t bs tx addr.
Proof.
intros M Ev (D & Slot) Field0 ((Rs & Cache & Idx) & Order) Mode Addr Rt Run.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tables:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by(exact(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:gas_cell en msg 152=Word tab)by exact Field0.
unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
pose proof(runtime_account_set_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first (block_key_address bs) warm_fields (Build_record_table 152 20 24 4) tab addr (n2w 1) rv Tables (linked_cache_frame s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl) eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(warm_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first tab addr (n2w 1) rv Tables(read_indexes_state_frame s en _ _ eq_refl Idx) Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
pose proof(warm_set_keeps_handle_order en fin bs pl rows n bo arr tx log builder msg fence first tab addr (n2w 1) rv Tables Order Field M eq_refl eq_refl eq_refl SetCall)as Ofin.
split;[split;[exact(conj Rt(conj(linked_cache_frame fin t _ _ Cf(f_equal (@globals 64 F)FrT)(f_equal (@memaddrs 64 F)FrT)(f_equal (@be 64 F)FrT)(f_equal (@memory 64 F)FrT))(read_indexes_state_frame fin t _ _ FrT Ifin)))|exact(handles_data fin t bs msg(f_equal (@memory_globals _)FrT) Ofin)]|].
destruct Mode as[High|(Acc & Block)];[now left|right].
destruct(warm_set_keeps_heap_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr (n2w 1) rv Tables (heap_account_read_frame true s en _ _ eq_refl Acc) (heap_block_read_frame s en _ _ eq_refl Block) Field M eq_refl eq_refl eq_refl SetCall)as(Af & Bf).
exact(conj(heap_account_read_frame true fin t _ _ FrT Af)(heap_block_read_frame fin t _ _ FrT Bf)).
Qed.
End Qdb9.
