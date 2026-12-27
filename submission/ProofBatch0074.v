From Candidate Require Import ProofBatch0047 ProofBatch0069 ProofBatch0053 ProofBatch0009 ProofBatch0035 ProofBatch0054 ProofBatch0067 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0068 ProofBatch0043 ProofBatch0052 ProofBatch0013 ProofBatch0000 ProofBatch0055 ProofBatch0015 ProofBatch0014 ProofBatch0030 ProofBatch0004 ProofBatch0063 ProofBatch0023 ProofBatch0005 ProofBatch0073 ProofBatch0046 ProofBatch0012 ProofBatch0056 ProofBatch0026 ProofBatch0036 ProofBatch0059 ProofBatch0022 ProofBatch0008 ProofBatch0016 ProofBatch0011 ProofBatch0039 ProofBatch0018 ProofBatch0070 ProofBatch0064 ProofBatch0006 ProofBatch0037 ProofBatch0038 ProofBatch0071 ProofBatch0024 ProofBatch0020 ProofBatch0042 ProofBatch0058 ProofBatch0001 ProofBatch0007 ProofBatch0049 ProofBatch0061 ProofBatch0034 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0019 ProofBatch0041 ProofBatch0003 ProofBatch0066 ProofBatch0028 ProofBatch0045 ProofBatch0027 ProofBatch0072 ProofBatch0010 ProofBatch0033 ProofBatch0025 ProofBatch0031 ProofBatch0017 ProofBatch0032 ProofBatch0065 ProofBatch0060 ProofBatch0062.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require pan_commonProps panSem panProps.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaxT.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbJ Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd2 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QEU QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdi QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Import QkL QiP Qio.
Import QuW QF9 QfF Qtc.
Import QdI Qn9 QHL Qdi Qjd.
Import QTc QcP QPt QfB Qa7 Qbb QarI.
Definition transaction_row_observation {F}(s t:state 64 F)tx (row:record_table):=
gas_cell t tx(record_offset row)=gas_cell s tx(record_offset row) /\forall tab,gas_cell s tx(record_offset row)=Word tab ->
forall off,List.In off [0;8;32;40;48;80] ->gas_cell t tab off=gas_cell s tab off.

Lemma transaction_row_same_frame {F}(s t:state 64 F)tx spec:state_frame t=state_frame s ->transaction_row_observation s t tx spec.
Proof. intros E;split;[exact(f_equal(fun z=>gas_cell z tx(record_offset spec))E)|intros tab _ i _;exact(f_equal(fun z=>gas_cell z tab i)E)]. Qed.
Lemma transaction_row_trans {F}(s u t:state 64 F)tx spec:
transaction_row_observation s u tx spec ->transaction_row_observation u t tx spec ->transaction_row_observation s t tx spec.
Proof. intros (A & B)(C & D);split;[exact(eq_trans C A)|intros tab T i I;exact(eq_trans(D tab(eq_trans A T)i I)(B tab T i I))]. Qed.
Lemma tx_row_offset_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof. unfold tx_rows;intros I;repeat destruct I as[<-|I];cbn;try lia;contradiction. Qed.
Lemma transaction_row_scratch_frame {F}(s t:state 64 F)bs tx msg fence first owns p len spec:
List.In spec tx_rows ->
runtime_tables_owning s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
transaction_row_observation s t tx spec.
Proof.
intros Ms;pose proof(tx_row_offset_fit spec Ms)as Fit;intros(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & _ & _ & _ & Rows & _ & Group & _) Own Size Low Write.
split;[unfold gas_cell;apply Write;right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I.
destruct(row_binding_member s tx _ _ spec Rows Ms)as(xs & q & ys & Eq & (_ & Field) & Width & Str).
change(gas_cell s tx(record_offset spec)=Word(table_address q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base & W & Wide & Live) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;auto).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Seg)as(_ & _ & End).
unfold gas_cell;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End QaxT.

Module QbPK.
Import Base.
Import words.
Import panSem.
Import QaJ Qar Qbe QaD QbJ Qam QaX QZ QY Qad QaxT QaR Qac Qaf.
Open Scope N_scope.

Definition peer_header_view {F}(ref s:state 64 F) tx spec p:=
gas_cell s tx(record_offset spec)=Word p /\
forall a,contained_word p 88 a ->memory s a=memory ref a.

Lemma peer_header_view_frame {F}(ref s t:state 64 F)tx spec p:
state_frame t=state_frame s ->peer_header_view ref s tx spec p ->peer_header_view ref t tx spec p.
Proof.
intros Same;change(peer_header_view ref (state_frame s) tx spec p ->peer_header_view ref (state_frame t) tx spec p);now rewrite Same.
Qed.

Lemma peer_header_view_kept {F}(ref s t:state 64 F)tx spec p:
List.In spec tx_rows ->w2n tx+72<=dimword 64 ->
(forall a,contained_word tx 72 a \/contained_word p 88 a ->memory t a=memory s a) ->
peer_header_view ref s tx spec p ->peer_header_view ref t tx spec p.
Proof.
intros Mem Bound Keep (Slot & Seen);split.
- unfold gas_cell in *;rewrite Keep;[exact Slot|left;unfold contained_word].
pose proof(tx_row_offset_fit _ Mem);rewrite frame_slot_offset by lia;lia.
- intros a C;rewrite(Keep a (or_intror C));exact(Seen a C).
Qed.

Lemma active_peer_header_bounds {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp spec p:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word p ->
w2n tx+72<=w2n hp /\w2n p+88<=w2n hp.
Proof.
intros(h & os & fs & Ptr & _ & _ & _ & TxFit & _ & _ & Bl & Tr & _ & Gr & _) H Mem Slot.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split;[exact TxFit|].
destruct(row_binding_member s tx _ _ spec Tr Mem)as(xs & q & ys & Eq & (_ & Q) & _).
rewrite Slot in Q;injection Q as ->.
assert(Member:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Gr q Member))as(L & _ & Wide & Live).
exact(proj2(proj2(table_contents_segments s hp _ _ _ _ Live L Wide (table_address q)88 (or_introl(conj eq_refl eq_refl))))).
Qed.
End QbPK.

Module QZ8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qcf Qpj QaE QY QaD QaJ QaR QbJ QbPK QZ Qad.
Import ListNotations.
Open Scope N_scope.

Definition empty_rollback_fields {F}(s:state 64 F)tx log address:=
w2n tx+72<=w2n address /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell s tx 32=Word address /\leaf_table_slot s address 24(n2w 0) /\
forall off,List.In off [16;24;48;64] ->exists p,gas_cell s tx off=Word p /\root_known_empty s p.

Theorem empty_rollback_fields_older_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp address:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
empty_rollback_fields s tx log address ->empty_rollback_fields t tx log address.
Proof.
intros Group Heap Dom Keep Keys (Addr & Before & Zero & Journal & Cap & Slot & Num & Owners).
set(outer:=Build_record_table 32 20 24 8).
assert(Outer:List.In outer tx_rows)by(apply(List.nth_error_In _ 3%nat);reflexivity).
destruct(active_peer_header_bounds s bs pl rows n bo arr tx log builder hp outer address Group Heap Outer Slot)as(Tx & Out).
assert(Cell:forall b off,w2n b+off+8<=w2n hp ->gas_cell t b off=gas_cell s b off).
{ intros b off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Addr(conj Before(conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
- rewrite Keys by(cbn;tauto);exact Zero.
- rewrite Keys by(cbn;tauto);exact Journal.
- rewrite Keys by(cbn;tauto);exact Cap.
- rewrite Cell by lia;exact Slot.
- split;[rewrite Dom;exact(proj1 Num)|rewrite Cell by lia;exact(proj2 Num)].
- intros off Member;destruct(Owners off Member)as(p & P & Root).
assert(Binding:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct Member as[<-|[<-|[<-|[<-|[]]]]];
[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 24 52 56 32)|
exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;cbn;tauto. }
destruct Binding as(spec & InR & E).
assert(Head:w2n p+88<=w2n hp).
{ apply(proj2(active_peer_header_bounds s bs pl rows n bo arr tx log builder hp spec p Group Heap InR ltac:(now rewrite E))). }
assert(Fit:off+8<=72)by(destruct Member as[<-|[<-|[<-|[<-|[]]]]];lia).
exists p;split;[rewrite Cell by lia;exact P|unfold root_known_empty in *;rewrite Cell by lia;exact Root].
Qed.
End QZ8.

Module Qdeg.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbh QzO Qqd Qkk Qh1 Qc8 Qk7 Qpd QuD QRK QhT Qfe QaZ QaL QaA Qer Qao Qbs Qad Qbk Qby Qjn QaY QaS Qcs QIt QY QHM QU Qab QZ Qax Qae QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qauo Qpj Qah.
Local Example wrapper_result_rollback_globals:
forallb(fun k=>forallb(Qah.entry_ok k in_alloc)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_wrapper_rollback_result_path {F}(s t:state 64 F) msg ptr packet:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached message_wrapper s frame_results post /\state_frame post=state_frame mid /\
has_word post(strlit "out")packet /\evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),last) /\
state_frame t=state_frame last /\has_word en(strlit "msg")msg /\w2n msg+176<=w2n packet /\
table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)
as(route & last & Path & Visit & Slots & E).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route)in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(returns_local_sound (strlit "out") route_site ltac:(vm_compute;reflexivity) route last _ out Out E). }
injection Ret as <-.
destruct(ordinary_route_result_path route last packet msg (path_code _ _ C _ _ Visit) Out Arg
(system_guard_on_return route last msg ptr _ Arg Read Low E) E)
as(en & mid & frame & post & Enter & Body & EnFrame & Message & At & Frame & Bind & Results).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(message_buffer_allocated s t (ValWord packet) C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold heap_ptr_at in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(output_prefix_heap s route route_site packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:heap_ptr_at en stop)
by(change(heap_ptr_at(state_frame en) stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)
by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_result_rollback_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(state_frame en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(prefix_keeps_key key(Reflected key In) s route route_site packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(reached_domain _ _ _ _ Full).
- exact(QHM.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(state_frame en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qdeg.

Module Q6v.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qauo QamR Qfe QaZ QaS Qbh Qh1 Qas Qbk Qcm Qbl Q8f Qaw Qn6 Qpw Qxy Qby QY QU Qac Qab QZ QQ QG Qaf QJ.
Import QZ8 Qdeg Qpj.
Open Scope N_scope.

Theorem ordinary_wrapper_rollback_packet_reservation {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
empty_rollback_fields s tx log address ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
empty_rollback_fields en tx log address /\
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\table_heap_frame s en packet stop /\
message_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(message_tables_owning mid bs tx msg fence first(add_interval owns packet stop) ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning t bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(ordinary_wrapper_rollback_result_path s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(active_catalog_older_frame_before s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Catalog Heap Top Align Span Dom Byte (fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(empty_rollback_fields_older_frame s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) packet address Group Heap Dom Keep (fun key In=>Keys key ltac:(cbn in In|-*;tauto)) Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:message_tables_owning post bs tx msg fence first(add_interval owns packet stop)).
{ change(message_tables_owning(state_frame post)bs tx msg fence first(add_interval owns packet stop));rewrite Post;exact Mt. }
pose proof(withdrawal_catalog_before_same_frame mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(wrapper_results_keep_catalog post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) packet (w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _) ltac:(lia)
(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first(add_interval owns packet stop));rewrite Final;exact Lt.
- exact(withdrawal_catalog_before_same_frame last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Q6v.

Module Qb9y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdb QdO Qpj Qah QG QQ QN QT QJ.
Import ListNotations.
Local Fixpoint expand_callees (rounds:nat)(names:list funname):list funname:=
match rounds with
| O=>names
| S n=>expand_callees n (List.fold_left (fun seen f=>List.fold_left
(fun acc g=>if existsb(fun h=>bool_decide(h=g)) acc then acc else g::acc)
(callees(ep_bodyof f)) seen) names names)
end.
Local Definition lookup_functions:=Eval vm_compute in expand_callees 12 [strlit "ext_code_of"].
Local Definition in_lookup f:=existsb(fun h=>bool_decide(h=f)) lookup_functions.
Local Lemma journal_global_checks:
List.Forall (fun k=>forallb(entry_ok k in_lookup)(functions guestAst)=true /\
keeps_key k in_lookup(function_body guestFn_ext_code_of)=true)
[journal_key;strlit "journal";strlit "journal_cap"].
Proof. repeat constructor;vm_compute;reflexivity. Qed.

Theorem ext_code_keeps_rollback_globals {F}(s t:state 64 F) res key:
code s=guest_table ->evaluate(function_body guestFn_ext_code_of,s)=(res,t) ->
List.In key [journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C E InK;destruct(proj1(List.Forall_forall _ _)journal_global_checks key InK)as(Entries & Body).
exact(run_keeps_key _ _ Entries (_,s) C Body _ _ E).
Qed.

Theorem ext_code_keeps_journal_count {F}(s t:state 64 F) res:
code s=guest_table ->evaluate(function_body guestFn_ext_code_of,s)=(res,t) ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof. intros C E;exact(ext_code_keeps_rollback_globals s t res journal_key C E (or_introl eq_refl)). Qed.
End Qb9y.

Module QaN0.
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
Import QQ Qaj QaD Qcf QQB Qaf QaT Qat QZ Qag Qbp Qgt QT QN QCn Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa QsB QcR Qbt Qac QaM Qau QaY.
Import Qaum Qbx Qcs QER QaL Qcz Qao QaA QaT QaZ.
Import Qod QaE QaG QZ Qae QaI.
Import Quw QBA Qos.
Import QaDd Qar QoH Qbj Qa2.

Import QbX Qan Qck.

Import QiL Qao5 ProtectedGlobal Qah QnX QaV Qay.
Definition writes_count(p:prog 64):=negb(compound_cmd p)&&negb(keeps_key journal_key(fun _=>true)p).
Definition count_reset:prog 64:=Assign Global journal_key(Const(n2w 0)).
Definition count_increment:prog 64:=Assign Global journal_key(Op asm.Add[Var Global journal_key;Const(n2w 1)]).
Definition count_decrement:prog 64:=Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]).
Lemma guest_count_writes:forall p,List.In p(guest_sites writes_count QG.entry_call) ->
p=count_reset \/p=count_increment \/p=count_decrement.
Proof.
change(forall p,List.In p ltac:(let xs:=eval vm_compute in (guest_sites writes_count QG.entry_call) in exact xs) -> p=count_reset \/p=count_increment \/p=count_decrement).
intros p I;repeat destruct I as[<-|I];try contradiction;first[left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Definition count_range(g:fmap mlstring(panSem.v 64)):=exists n,FLOOKUP g journal_key=Some(ValWord n) /\w2n n<=journal_capacity.
Theorem reached_count_range {F}(start:state 64 F):
code start=guest_table ->count_range(globals start) ->
(forall s,reached QG.entry_call start count_increment s -> count_range(globals s) ->
exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<journal_capacity) ->
(forall s,reached QG.entry_call start count_decrement s -> count_range(globals s) ->
exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\0<w2n n) ->
forall p s,reached QG.entry_call start p s ->count_range(globals s).
Proof.
intros C Init Inc Dec;apply(global_at_sites [journal_key] count_range).
- intros g h H (n & N & Le);exists n;rewrite(H _ (or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key journal_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:writes_count p=true)by(unfold writes_count;rewrite Simple,Keeps;reflexivity).
destruct(guest_count_writes p(reached_selected writes_count _ _ _ _ C R M))as[->|[->| ->]];intros r t E Good Low Inv.
+ rewrite evaluate_eqn in E;cbn[count_reset evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;try contradiction.
exists(n2w 0);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
+ destruct(Inc s R Inv)as(n & N & Fit);rewrite evaluate_eqn in E;cbn[count_increment evaluate_body]in E.
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;try contradiction.
exists(n+n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;change(journal_capacity)with 524288 in *;change(dimword 64)with 18446744073709551616;lia.
+ destruct(Dec s R Inv)as(n & N & Pos);rewrite evaluate_eqn in E;cbn[count_decrement evaluate_body]in E.
assert(V:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;try contradiction.
exists(n-n2w 1)%w;split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);destruct Inv as(m & Q & Fit);rewrite N in Q;injection Q as <-;change(w2n n-1<=journal_capacity);lia.
- exact Init.
Qed.
End QaN0.

Module QaOW.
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
Import QQ Qaj QaD Qcf QQB Qaf QaT Qat QZ Qag Qbp Qgt QT QN QCn Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa QsB QcR Qbt Qac QaM Qau QaY.
Import Qaum Qbx Qcs QER QaL Qcz Qao QaA QaT QaZ.
Import Qod QaE QaG QZ Qae QaI.
Import Quw QBA Qos.
Import QaDd Qar QoH Qbj Qa2.

Import QbX Qan Qck.

Import QiL Qao5 ProtectedGlobal Qah QnX QaV Qay.

Import QhN QaN0.
Definition cap_key:=strlit "journal_cap".
Definition writes_capacity(p:prog 64):=negb(compound_cmd p)&&negb(keeps_key cap_key(fun _=>true)p).
Definition set_capacity:prog 64:=Assign Global cap_key(Const(n2w journal_capacity)).
Example capacity_writer:guest_sites writes_capacity QG.entry_call=[set_capacity].
Proof. vm_compute;reflexivity. Qed.
Definition cap_range(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\w2n w<=journal_capacity.
Lemma reached_capacity_bound {F}(start:state 64 F):
code start=guest_table ->cap_range(globals start) ->
forall p s,reached QG.entry_call start p s ->cap_range(globals s).
Proof.
intros C Seed;apply(global_at_sites [cap_key] cap_range).
- intros g h H (n & N & Le);exists n;rewrite(H _ (or_introl eq_refl));auto.
- exact C.
- intros p s R Simple;destruct(keeps_key cap_key(fun _=>true)p)eqn:Keeps.
{ left;intros x[<-|[]];exact Keeps. }
right;assert(M:writes_capacity p=true)by(unfold writes_capacity;rewrite Simple,Keeps;reflexivity).
pose proof(reached_selected writes_capacity _ _ _ _ C R M)as Site;rewrite capacity_writer in Site;destruct Site as[<-|[]].
intros r t E Good Low Inv;rewrite evaluate_eqn in E;cbn[set_capacity evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;try contradiction.
exists(n2w journal_capacity);split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity|apply N.le_refl].
- exact Seed.
Qed.
Theorem journal_counter_seeds {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->
count_range(globals t) /\cap_range(globals t).
Proof.
intro D;split;exists(n2w 0);split;try solve[vm_compute;discriminate].
all:eapply(declared_literal_sound _ _ guestAst s t false);[discriminate|exact D|vm_compute;reflexivity].
Qed.
End QaOW.

Module Qb1J.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab QaX Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY Qai3 QaQ.

Import Qwp QaR QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Parameters.
Import Qv2 QbKW QcC QaOW Qcs QG Qat QaA Qa0 Qbx.
Definition resets_count_on_return {F}(p:prog 64):=forall(s t:state 64 F)rv,
evaluate(p,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Lemma reset_count_sequence {F} p q:falls_through p=true ->@resets_count_on_return F q ->@resets_count_on_return F(Seq p q).
Proof. intros Fall IH s t rv E;destruct(returning_sequence p q s t rv Fall E)as(u & _ & Run);exact(IH u t rv Run). Qed.
Lemma reset_count_binding {F} x sh f es q:@resets_count_on_return F q ->@resets_count_on_return F(DecCall x sh f es q).
Proof.
intros IH s t rv E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & u & Args & Look & Call & Rest & ->);exact(IH _ u rv Rest).
Qed.
Lemma fresh_return_resets_count {F}:@resets_count_on_return F(function_body guestFn_state_fresh_tx).
Proof.
unfold function_body;cbn[guestFn_state_fresh_tx body].
assert(End:@resets_count_on_return F(Seq(Assign Global journal_key(Const(n2w 0)))(panLang.Return(Const(n2w 0))))).
{ intros st fin rv E;destruct(returning_sequence (Assign Global journal_key(Const(n2w 0))) _ st fin rv eq_refl E)as(u & A & B).
rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
rewrite evaluate_eqn in B;cbn[evaluate_body eval]in B;injection B as _ <-;cbn[empty_locals set_locals set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity. }
repeat first[exact End|apply reset_count_binding|apply reset_count_sequence;[reflexivity|]].
Qed.

Lemma fresh_discard_resets_count {F}(s t:state 64 F):code s=guest_table ->
evaluate(fresh_tx_call,s)=(None,t) ->FLOOKUP(globals t)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & rv & fin & En & E & Frame & Loc).
destruct En as(vs & Args & L & Tick).
assert(Fn:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(function_body guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
rewrite(f_equal (@globals 64 F)Frame:globals t=globals fin);exact(fresh_return_resets_count _ fin rv E).
Qed.
End Qb1J.

Module Qdeh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qx1 QdH QnU QnO Qds Qdf Qcw Qas QbJ QgA Qd7 Qaz Qtv Qdp Qv0 Qhw Qb6 QaY Qac Qbx Qfx Qa1 Qpx QbF Qak Qap Qcb Qvc Qlp Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa.
Import QvB.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Theorem active_catalog_optional_account_writer_observe {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,state_frame y=state_frame x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->observe x ->observe y) ->
mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t /\observe t.
Proof.
intros Frames ObserveMark M W Seen Lo Hi A Witness Run.
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->active_catalog y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(catalog_address_read_mark_and_words x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(ObserveMark x y block Map (conj Tables Catalog) Addr Mark SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (AtFrame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.

Theorem output_active_catalog_optional_writer_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out opt s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall x y,state_frame y=state_frame x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Frames ObserveMark Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(active_catalog_optional_account_writer_observe s t addr rv observe Frames ObserveMark
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Seen Lo Hi A);[|exact Run].
intros en last v Here (Group & Catalog) SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here (conj Group Catalog) Ct' End SeenEn)].
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qdeh.

Module Qcwh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QvB Qn6 Qmw Qeu QwG Qav QbQ Qx1 QdH QnU QnO Qbk Qds Qdf Qcw Qas QbJ QgA Qd7 Qaz Qtv Qdp Qv0 Qb6 QaY Qac Qbx Qfx Qpx QbF Qak Qap Qcb Qvc Qlp Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa.
Import Qdeh Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).

Theorem output_active_catalog_account_writer_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall x y,state_frame y=state_frame x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->observe x ->observe y) ->
(forall x y hp,active_catalog x ->heap_ptr_at x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Frames ObserveMark ObserveHeap Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(output_active_catalog_optional_writer_observe bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere (AtFrame s en eq_refl W) CatalogFloor Front Lo Hi eq_refl U P
Frames ObserveMark (Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At)) Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(declaration_base _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(returning_empty_account_catalog start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
exact(ObserveHeap b mid hp B Ptr Keep SeenB).
Qed.
End ActiveAccountLookup.
End Qcwh.

Module QcN5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QzR QxU Qqx Qdu QfF Qcd Qbb Qbr Qbv Qah Qoj Qn5 QtI Qky QaV QvB Qn6 Qmw Qeu QwG Qav Qx1 QdH QnU QnO Qds Qdf Qcw Qas QbJ QgA Qd7 Qaz Qtv Qdp Qv0 Qb6 QaY Qac Qbx Qfx Qpx QbF Qak Qap Qcb Qvc Qlp Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa.
Import Qcwh Qk9 Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem output_active_catalog_ext_code_writer_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall x y,state_frame y=state_frame x ->observe x ->observe y) ->
(forall x y block,mapped x ->active_catalog x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->observe x ->observe y) ->
(forall x y hp,active_catalog x ->heap_ptr_at x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->observe x ->observe y) ->
(forall x y v,reached output_init out code_body x ->active_catalog x ->evaluate(code_body,x)=(Some(panSem.Return v),y) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->active_catalog en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Frames ObserveMark ObserveHeap ObserveCode Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(output_active_catalog_account_writer_observe bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P Frames ObserveMark ObserveHeap (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(output_active_catalog_get_code_and_words bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out
(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun)as(Done & Words).
pose proof(ObserveCode code_entry post v (reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun (Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ExternalCode.
End QcN5.

Module Qb9z.
Import Qas.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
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
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qrd.
Import Qhj.
Theorem active_record_set_with_peer_headers {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall peer p a,List.In peer tx_rows ->gas_cell s tx(record_offset peer)=Word p ->p<>tab ->
contained_word p 88 a ->memory t a=memory s a) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros owns G Member Slot M T K V Fit Query Run.
pose proof(proj1(active_record_set s t bs pl rows n bo arr tx log builder in_block row tab key value ret G Member Slot M T K V Fit Query Run))as Done.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds).
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split.
2:{ split;[|exact W]. intros peer p x Mem Cell Diff InWord.
destruct(row_binding_member s tx _ _ peer Tx Mem)as(xs & q & ys & Eq & (_ & Sl) & _).
change(gas_cell s tx(record_offset peer)=Word(table_address q))in Sl.
rewrite Sl in Cell;injection Cell as <-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite <-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep (table_address q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto]. }
exact Done.
Qed.
End Qb9z.

Module Qdei.
Import Qas.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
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
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import QfB Qaz.
Import alignment.
Import Qb9z.
Lemma mark_active_code_key_with_peer_headers {F}(s t:state 64 F) bs pl rows n bo arr tx log builder:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall peer p target a,List.In peer tx_rows ->gas_cell s tx(record_offset peer)=Word p ->gas_cell s tx 40=Word target ->p<>target ->contained_word p 88 a ->memory t a=memory s a) /\
forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(active_record_set_with_peer_headers en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia) Covered Body)as(Done & Peers & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split.
- intros peer p tar a Ip At Tar Diff C.
pose proof(proj2 Slot)as Field;change(gas_cell s tx 40=Word(table_address item))in Field.
rewrite Field in Tar;injection Tar as <-.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(Peers peer p a Ip);[change(gas_cell(state_frame en)tx(record_offset peer)=Word p);now rewrite Entry|exact Diff|exact C].
- intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qdei.

Module QbKX.
Import Base.
Import words.
Import panSem pan_commonProps.
Import QbJ Q4Y QaR Qa3 Qbd Qbw QaD QY Qad.
Import QaJ Qar.
Open Scope N_scope.

Theorem active_distinct_transaction_slots {F}(s:state 64 F)bs pl rows n bo arr tx log builder i j a b p q:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.nth_error tx_rows i=Some a ->List.nth_error tx_rows j=Some b ->i<>j ->
gas_cell s tx(record_offset a)=Word p ->gas_cell s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h & os & fs & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Unique & _) A B Diff Slot Cell.
destruct(bound_row_nth _ _ _ i a Tr A)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ j b Tr B)as(v & V & (_ & Sv) & _).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in Unique;apply NoDup_app_remove_l in Unique.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.

Theorem active_block_transaction_slots_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder a b p q:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In a(block_rows++[account_index_table]) ->List.In b tx_rows ->
gas_cell s bs(record_offset a)=Word p ->gas_cell s tx(record_offset b)=Word q ->p<>q.
Proof.
intros(h & os & fs & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Unique & _) A B Slot Cell.
destruct(List.In_nth_error _ _ A)as(i & I);destruct(List.In_nth_error _ _ B)as(j & J).
destruct(bound_row_nth _ _ _ i a Bl I)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ j b Tr J)as(v & V & (_ & Sv) & _).
rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
pose proof(List.nth_error_In _ _ U)as Ou;pose proof(List.nth_error_In _ _ V)as Fv.
apply List.in_split in Ou as(xs & ys & Eq);rewrite Eq,<-app_assoc,map_app in Unique;cbn[map]in Unique.
intro Same;apply(List.NoDup_remove_2 (map table_address xs)(map table_address(ys++fs))(table_address u)Unique).
rewrite <-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;exact Fv.
Qed.
End QbKX.

Module QcN6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QZ7 QfB Qdei QbJ Qab QQ QN QT QJ Qaf Qad QY QZ Qbw QaR Qko Qam Qa8 Qaz.
Import QaJ Qar QbKX QaxT Q4Y Qbe.
Open Scope N_scope.

Theorem get_code_preserves_transaction_peer_header {F}(s t:state 64 F)bs pl rows n bo arr tx log builder i peer p rv:
let buf:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
List.nth_error tx_rows i=Some peer ->i<>4%nat ->
gas_cell s tx(record_offset peer)=Word p ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
forall a,contained_word tx 72 a \/ contained_word p 88 a ->memory t a=memory s a.
Proof.
intros buf M G Sk Before End Ix Diff Slot Run a C.
pose proof(List.nth_error_In _ _ Ix)as Member;pose proof(tx_row_offset_fit _ Member)as Off.
destruct(get_code_storage_key_transition s t buf rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & _)|(u & mid & At & Key & Gl & Dom & Byte & Around & Write & Final & _)].
- now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(active_storage_key_frame s u bs pl rows n bo arr tx log builder G Before End Gl Dom Byte Around)as Gu.
pose proof G as(h & old & fresh & _ & _ & _ & _ & TxFit & _ & _ & _ & Tx & _ & Gr & _).
set(codeSpec:=Build_record_table 40 52 56 8).
destruct(bound_row_nth _ _ _ 4%nat codeSpec Tx eq_refl)as(row & AtCode & (_ & Mark) & _).
change(gas_cell s tx 40=Word(table_address row))in Mark.
pose proof(active_distinct_transaction_slots s bs pl rows n bo arr tx log builder i 4%nat peer codeSpec p _ G Ix eq_refl Diff Slot Mark)as Ne.
destruct(bound_row_nth _ _ _ i peer Tx Ix)as(q & AtPeer & (_ & Pq) & _).
rewrite Slot in Pq;injection Pq as Pq.
assert(Seg:instance_segments q p 88)by(rewrite Pq;left;auto).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;eapply List.nth_error_In;exact AtPeer).
pose proof(proj2(proj1 Gr q InQ) buf 64 p 88 (active_key_region bs pl rows n bo arr tx log builder) Seg)as Apart.
assert(Bound:w2n tx+72<=dimword 64)by(pose proof(w2n_lt h);lia).
assert(Cell:forall off,off+8<=72 ->gas_cell u tx off=gas_cell s tx off).
{ intros off H;unfold gas_cell;apply Around;right;rewrite frame_slot_offset by lia;lia. }
pose proof(mark_active_code_key_with_peer_headers u mid bs pl rows n bo arr tx log builder Mu Gu
ltac:(fold buf;pose proof(w2n_lt tx);lia) Key Write)as(_ & Peers & Records).
rewrite(f_equal fst Final:memory t=memory mid).
destruct C as[Rec|C].
+ rewrite(Records tx 72 a (or_intror(conj eq_refl eq_refl)) Rec);apply Around;right;unfold contained_word in Rec;lia.
+ rewrite(Peers peer p (table_address row) a Member (eq_trans(Cell _ Off) Slot) (eq_trans(Cell 40 ltac:(lia)) Mark) Ne C).
apply Around;unfold contained_word in C;unfold segment_apart in Apart;lia.
Qed.
End QcN6.

Module QcN7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdH Qws Qtv Qdp QbJ Qhj QaR Qa3 QaJ Qbd Qas Qaz Qa2 Qac Qau QQ QG QN QT QJ Qaf QY Qar Qbe QbT QaD QU QbG Qam.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qx1 Qb9z QbKX.
Theorem catalog_read_mark_preserves_transaction_peer_header {F}(s t:state 64 F)bs pl rows n bo arr tx log buf
(block:bool) addr i peer p:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.nth_error tx_rows i=Some peer ->i<>0%nat ->gas_cell s tx(record_offset peer)=Word p ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall a,contained_word p 88 a ->memory t a=memory s a) /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder M Group Ix Diff Peer Lo Near Addr Run.
set(row:=if block then account_index_table else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[account_index_table] else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,leaf_table_slot s base(record_offset row)(table_address r)).
{ destruct block;cbn[base specs]in *.
- destruct(row_binding_member s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(row_binding_member s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address r))).
{ destruct block;cbn[kind base row]in *.
- exact(withdrawal_field_value s "bs" bs 72 (table_address r) Bs Slot).
- exact(withdrawal_field_value s "ts" tx 8 (table_address r) Ts Slot). }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Same:state_frame en=state_frame s)by(reflexivity).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(exact Group).
assert(De:gas_cell en base(record_offset row)=Word(table_address r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a In;rewrite Width in In.
refine(preblock_query_covered bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia) a In). }
assert(Tab:has_word en(strlit "t")(table_address r))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(active_record_set_with_peer_headers en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Headers & Keep).
split;[exact Tables|split;[|exact Keep]].
intros a Within.
pose proof(List.nth_error_In _ _ Ix)as InP.
assert(Ne:p<>table_address r).
{ destruct block.
- intros E;apply(active_block_transaction_slots_apart s bs pl rows n bo arr tx log builder row peer (table_address r) p Group Member InP (proj2 Slot) Peer);symmetry;exact E.
- exact(active_distinct_transaction_slots s bs pl rows n bo arr tx log builder i 0%nat peer row p (table_address r) Group Ix eq_refl Diff Peer (proj2 Slot)). }
exact(Headers peer p a InP Peer Ne Within).
Qed.
End QcN7.

Module Qdej.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QzR QxU Qqx Qdu QfF Qcd Qbb Qbr Qbv Qah Qoj Qn5 QtI Qky QaV QvB Qn6 Qmw Qeu QwG Qav Qx1 QdH QnU QnO Qds Qdf Qcw Qas QbJ QgA Qd7 Qaz Qtv Qdp Qv0 Qb6 QaY Qac Qbx Qfx Qpx QbF Qak Qap Qcb Qvc Qlp Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa.
Import Qcwh Qk9 Qad.
Import QcN5 QbPK QcN6 QcN7 QaJ Qar QaR QY Qam QaX Qff Qe3 Qae QZ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem external_code_preserves_rollback_peer input ctxt s0 k out s t addr lower rv i spec p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
w2n bs<=w2n tx ->w2n bs<=w2n p ->gas_cell s tx(record_offset spec)=Word p ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
peer_header_view s t tx spec p.
Proof.
intros D start Out Site Catalog Bound Front Lo Near Addr U P Ix Nr Nc TxAfter PeerAfter Slot Run Time.
pose proof(List.nth_error_In _ _ Ix)as Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
refine(proj2(output_active_catalog_ext_code_writer_observe bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv (fun x=>peer_header_view s x tx spec p)
D Out Site Catalog Bound Front Lo Near Addr U P _ _ _ _ _ _ Run Time)).
- intros x y Same;exact(peer_header_view_frame s x y tx spec p Same).
- intros x y block Map (G & _) A E Seen.
destruct(catalog_read_mark_preserves_transaction_peer_header x y bs pl rows count bo arr tx log buf block addr i spec p
Map G Ix Nr (proj1 Seen) Lo Near A E)as(_ & Head & Record).
pose proof G as(h & os & fs & _ & _ & _ & _ & TxFit & _).
apply(peer_header_view_kept s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a [C|C];[exact(Record tx 72 a (or_intror(conj eq_refl eq_refl)) C)|exact(Head a C)].
- intros x y hp (G & _) H Keep Seen.
destruct(active_peer_header_bounds x bs pl rows count bo arr tx log builder hp spec p G H Member (proj1 Seen))as(Tr & Head).
apply(peer_header_view_kept s x y tx spec p Member ltac:(pose proof(w2n_lt hp);lia));[|exact Seen].
intros a [C|C];apply Keep;unfold contained_word in C;lia.
- intros x y val Here (G & _) E Seen.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Here))as Map.
destruct(output_storage_key_binding input ctxt s0 k out _ x D Out Here)as(owner & Bs & Sk).
pose proof G as(h & os & fs & _ & _ & _ & _ & TxFit & B & _);rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ x _ _ D Out Here B Sk)as Low.
apply(peer_header_view_kept s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
exact(get_code_preserves_transaction_peer_header x y bs pl rows count bo arr tx log builder i spec p val Map G Sk ltac:(lia) ltac:(lia) Ix Nc (proj1 Seen) E).
- split;[exact Slot|intros;reflexivity].
- intros x y val Here (G & _) Ct E Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Out Visit)as Root.
destruct(output_nibble_order input ctxt s0 k out _ x D Out Visit)as(owner & nib & B & Nib & Nlo).
pose proof G as(h & os & fs & H & _ & High & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
destruct(active_peer_header_bounds x bs pl rows count bo arr tx log builder h spec p G H Member (proj1 Seen))as(Tr & Head).
apply(peer_header_view_kept s x y tx spec p Member ltac:(pose proof(w2n_lt h);lia));[|exact Seen].
intros a C;apply(witness_word_kept x y a val (path_code _ _ (proj1 M) _ _ Root));[|exact E].
assert(Loc:w2n bs<=w2n a /\w2n a+8<=w2n h)by(destruct C as[C|C];unfold contained_word in C;lia).
exact(initialized_witness_word input ctxt s0 k x y h nib a lower val D Root H High ltac:(lia) Nib ltac:(lia) ltac:(lia) U P E Ct).
Qed.
End ExternalCode.
End Qdej.

Module Qb9A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QzR QxU Qqx Qdu QfF Qcd Qbb Qbr Qbv Qah Qoj Qn5 QtI Qky QaV QvB Qn6 Qmw Qeu QwG Qav Qx1 QdH QnU QnO Qds Qdf Qcw Qas QbJ QgA Qd7 Qaz Qtv Qdp Qv0 Qb6 QaY Qac Qbx Qfx Qpx QbF Qak Qap Qcb Qvc Qlp Qai QaA QN QT Qaf QJ QU QQ QG Qab Qaa.
Import Qcwh Qk9 Qad.
Import QcN5 QbPK QcN6 QcN7 QaJ Qar QaR QY Qam QaX Qff Qe3 Qae QZ.
Import Qdej Qdh Qdl Qb9 Qcf QaD QcE Qbj Qa2 Qbw QbT.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).

Theorem external_code_fresh_rollback_fields input ctxt s0 k out s t addr lower rv lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bs<=w2n tx ->w2n tx+72<=w2n lo ->records_in_order s tx lo hi tx_rows ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\gas_cell t tx(record_offset spec)=Word p /\root_known_empty t p /\leaf_table_slot t p 24(n2w 0).
Proof.
intros D start Out Site Cat Bound Front Lo Near Addr U P TxAfter First Fresh Run Time i spec Ix Nr Nc.
destruct(ordered_row_member s tx lo hi tx_rows spec (List.nth_error_In _ _ Ix) Fresh)
as(p & stop & After & (Slot & Fit & keys & nodes & ord & half & Lay & _ & Empty & _) & End).
destruct(external_code_preserves_rollback_peer bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out s t addr lower rv i spec p D Out Site Cat Bound Front Lo Near Addr U P
Ix Nr Nc TxAfter ltac:(lia) (proj2 Slot) Run Time)as(Found & Words).
assert(Word:forall off,off+8<=88 ->gas_cell t p off=gas_cell s p off).
{ intros off H;unfold gas_cell;apply Words;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt stop);lia);lia. }
exists p;split;[lia|split;[exact Found|split]].
- unfold root_known_empty in *;rewrite Word by lia;exact Empty.
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (Dom & Zero) & _).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|rewrite Word by lia;exact Zero].
Qed.
End ExternalCode.
End Qb9A.

Module Qb9B.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qme Qk9 QvB QbZ QdH QbJ Qas Q4K QC0 Qhk QcC QqO Qeu Qa5C Qa5D Qa1 Qap QbF QG QN QT QJ Qaf QQ Qab Qaa QaA Qai QU Qaz Qac Qak Qav Qn5 Qa7 Qbb Qb6.
Import QoG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qpj Qb9y Qb1J.
Import Qah Qbb QY Qb9A QbKW Qri Qdh Qb8 Qdl QaR QaE QfL Qbr Qcf QaD QaJ QeG.
Theorem returning_system_catalog_after_ext_code_with_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
w2n log+journal_bytes<=w2n tx /\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
(forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\gas_cell ready tx(record_offset spec)=Word p /\ root_known_empty ready p /\leaf_table_slot ready p 24(n2w 0)) /\
FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0)) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock ready /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_transaction_catalog_after_fresh_with_journal start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & JournalName & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(ext_site,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys ext_site mid)in Mid.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv (proj1 Mm) Rest)as(target & Target).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:has_word ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start QcC.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S))) Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(output_active_catalog_ext_code_observe bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia)) Seen) FreshWord _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish hp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime) Seen). }
destruct Observed as(Done & SeenPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(ext_code_keeps_journal_count ent post _ (proj1 Mm) Call).
exact(fresh_discard_resets_count sys mid (path_code _ _ (proj1 M) _ _ At) Fresh). }
assert(FreshSite:reached QG.entry_call start QcC.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(transaction_with_catalog true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap & groupOld & groupFresh & _ & _ & _ & GroupOrder & _ & _ & TxName & _).
destruct(fresh_record_geometry start sys mid M Base FreshSite Fresh)as(tx0 & stop & _ & Begin & Tname & _ & _ & _ & Rows0).
rewrite TxName in Tname;injection Tname as <-.
destruct(initialized_transaction_storage_directory start sys mid M Base FreshSite Fresh)
as(key0 & tx0 & endp & log0 & outer0 & _ & _ & _ & _ & LogOrder & _ & _ & (Tname & _ & _ & _ & _ & _ & J0 & Cap0 & _) & _).
rewrite TxName in Tname;injection Tname as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(run_keeps_key _ _ Fixed (_,sys)(path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key(strlit "journal") after_init_name QcC.fresh_tx_call=true) _ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as <-.
exists ready,last,tx,log,buf,directory,floor;split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(ext_code_keeps_rollback_globals ent post _ (strlit "journal") (proj1 Mm) Call ltac:(cbn;tauto)).
change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(run_keeps_key _ _ Fixed (_,sys)(path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key(strlit "journal") after_init_name QcC.fresh_tx_call=true) _ _ Fresh);exact JournalName. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity))).
rewrite(ext_code_keeps_rollback_globals ent post _ (strlit "journal_cap") (proj1 Mm) Call ltac:(cbn;tauto));exact Cap0. }
split.
{ exact(external_code_fresh_rollback_fields bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out (reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P ltac:(lia) ltac:(rewrite Begin;lia)
(records_ignore_locals mid ent tx _ stop tx_rows eq_refl Rows0) Call PostTime). }
split;[exact Zero|];split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n sponge_frontier<=w2n bs)by lia.
assert(Order:storage_key_order bs tx)by(unfold storage_key_order;lia).
destruct(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables & Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End Qb9B.

Module Qact.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6Q Qk9 QbZ QdH Qn6 QbJ Qas Qaw Qxc Qby Qa7 Qn5 QbF Qbb QLt QGs QJV QKY QbI Qhk QcU QaZ Qbs QHM QG QN QT QJ Qaf QQ Qab Qaa Qak QaA Qai QU Qaz Qac Qad Qav Qap Qpw QaD QY QadW Qc4 Qbq QaPL.
Import QoG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Q4w Qb9B QbPK QaE Qpj Qcf QaR QaJ QaxT QZ Qam.
Local Example system_constructor_rollback_globals:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_catalog_at_wrapper_with_empty_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
(exists address,w2n tx+72<=w2n address /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell wrapper tx 32=Word address /\leaf_table_slot wrapper address 24(n2w 0) /\
forall off,List.In off [16;24;48;64] ->exists p,gas_cell wrapper tx off=Word p /\root_known_empty wrapper p) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_before wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_system_catalog_after_ext_code_with_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & LogOrder & Journal & Cap & Headers & Zero & JournalName & Ready & Ext & Exit & Cl & _ &
Front & KeyOrder & Floor & ArrBuf & Align & BufFit & Group & Catalog & Builder & target & Origin & TargetLow & TargetNear & TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(reached_domain _ _ _ _ From).
pose proof(QHM.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Reflected key In)Route). }
pose proof(withdrawal_catalog_before_seed ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog Ptr (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Mr Group Before Ptr Hn Aln ltac:(lia) Dom Byte (fun a _ H=>Keep a H) Keys)as(WGroup & WCatalog).
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg hp first ak next
Group Ptr LowMsg Dom Byte Keep (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(recover_relative_route _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M) At W)as(parent & Self & Path).
pose proof(system_body_same_entry sys parent (proj1 Ms) Self)as <-.
assert(Target:has_word wrapper(strlit "target")target).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Origin. }
pose proof(system_message_target_binding start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key [journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\gas_cell wrapper tx(record_offset spec)=Word p /\root_known_empty wrapper p /\leaf_table_slot wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p & Pos & Slot & Root & Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(active_peer_header_bounds ready bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp spec p Group Ptr Mem Slot)as(_ & Limit).
assert(KeepField:forall off,off+8<=88 ->gas_cell wrapper p off=gas_cell ready p off).
{ intros off H;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold gas_cell in *;rewrite Keep;[exact Slot|pose proof(tx_row_offset_fit spec Mem);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold root_known_empty in *;rewrite KeepField by lia;exact Root|split].
+ rewrite Dom;exact(proj1 Count).
+ rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat (Build_record_table 32 20 24 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(address & Pos & Slot & _ & Count).
exists address;refine(conj Pos(conj LogOrder(conj _ (conj _ (conj _ (conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off [<-|[<-|[<-|[<-|[]]]]].
+ destruct(Empty 1%nat (Build_record_table 16 20 24 32) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 2%nat (Build_record_table 24 52 56 32) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 5%nat (Build_record_table 48 32 32 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 7%nat (Build_record_table 64 52 56 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1). }
split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qact.

Module QadZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7A Qcm Qbl Q4w QRK QbZ QdH Qaw QbJ Qas QmE QFk Qk3 Qxk Qa7 Qr6 Qbz QcU Qbh QaS Qh1 Qd9 Qcv Qeu Qba Qap QbF Qai QaA Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qak Qav QY Qbk QZ Qbn QaY Qpw QaD.
Import QoG.
Import QZ8 Q6v Qact.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem returning_system_catalog_at_reserved_process_with_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,empty_rollback_fields process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_with_empty_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & Fields) & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_rollback_packet_reservation wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) Fields R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
assert(ExitFrame:state_frame fin=state_frame last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(bind_same _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
End QadZ.

Module QadJ.
Import Qbk.
Import Qad.
Import QH7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgZ Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSw QnC QaM.
Import QSF Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwJ QbL Qcs.
Import Qbn Qaq.
Import Qcv Qyr QcL QhT Qaf Qeq Qc7 Qaa Qak Qai QbN QaS QeQ Qih QeC Qac.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qk3 QoP Qqd QkN QaZ QcI QY.
Import QbJ Qfy QGs QaW Qab.
Import QawK QZ8 Qpj.
Local Definition rollback_open_names:=opening_catalog_names++[journal_key;strlit "journal";strlit "journal_cap"].
Local Example rollback_open_names_kept:forallb opening_group_key rollback_open_names=true.
Proof. vm_compute;reflexivity. Qed.
Import QbE Q8x QiI QaeF Qaw QdT.
Import Qav Qj8 Qkq Qax Qv5 Qjn Qeu QaUw Qa1I.
Lemma active_process_open_rollback_fields input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
empty_rollback_fields s tx log address ->evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,empty_rollback_fields after tx log address /\table_heap_frame s after hp hp /\(forall key,List.In key rollback_open_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Old Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(post2 & Same2 & Frame2);rewrite Run in Same2;injection Same2 as <-.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
assert(Fb:empty_message b msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct(opened_system_environment_heap input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg te Bm Fb)as(Link & Env & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(opening_uses_clock e mid _ Body)as Spent.
pose proof(opening_entry_arenas start e (lower+1) M (declaration_base _ _ _ D) Prior Saved AtOpen ltac:(unfold after in Tm;cbn [set_var set_locals clock]in Tm;lia))as Arena.
destruct(open_preserves_arenas e mid _ (path_mapped _ _ _ _ M AtOpen) Arena Body Logic.I)as(h & fp & sp & (_ & _ & S) & _ & _ & Lo & Bound & Hi & _).
pose proof(proj1(frame_open_record_order e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key rollback_open_names ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof rollback_open_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
pose proof G as(hp & old & fresh & H & Al & Hi & _).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply (f_equal (fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|exists hp;split;[|split;[exact Fr|split;[exact Keys|]]]].
{ apply(empty_rollback_fields_older_frame s after bs pl rows n bo arr tx log builder hp address G H (table_memory_domain _ _ _ _ Fr) (table_older_words _ _ _ _ Fr));[|exact Old].
intros key I;apply Keys;apply in_or_app;right;exact I. }
intros fence first Warm;set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(message_access_handles s bs tx msg fence first owns Warm)as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_warm_handle input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab (proj1 Fb) Bm Slot Tabs).
Qed.
End QadJ.

Module QZV.
Import Qbk.
Import Qad.
Import QH7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgZ Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSw QnC QaM.
Import QSF Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwJ QbL Qcs.
Import Qbn Qaq.
Import Qcv Qyr QcL QhT Qaf Qeq Qc7 Qaa Qak Qai QbN QaS QeQ Qih QeC Qac.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qk3 QoP Qqd QkN QaZ QcI QY.
Import QbJ Qfy QGs QaW Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QbE Q8x QiI QaeF Qaw QdT.
Import Qjn Qeu.
Import QaA Qad Qco QgN Qb7 Qbk QaUw Qa1I QaL Qqa Qbs.
Import QvG QmB.
Definition packet_read_layout {F}(s:state 64 F)bs bo out tab:=builder_read_layout s bs bo out tab /\packet_apart_at s bs bo out tab.
End QZV.

Module QcjD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QiH Qaw Qcm Qbk QQ Qah ProtectedGlobal QbH Qad Qae Qaa.
Import Qbp Qag Qcc QeY Qbt Qyn QbC Qa4 Qbg Qa7 Qan Qab Qaf.
Import Qel Qbs.
Definition checked_writes leaf allow:=invariant_check (fun q=>(arithmetic_read_only(arithmetic_reader 5)q ||leaf q)%bool)(writes_or_reads allow).
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Variable leaf:prog 64->bool.
Hypothesis sites:forall q,leaf q=true ->preserves_phrase root start P q.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma checked_writes_sound p:checked_writes leaf allow p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(invariant_check_sound root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Pure|Write].
+ apply(Same x t);[exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Pure x t r (path_code _ _ (proj1 mapped_start) _ _ At) E)|exact L].
+ assert(Px:P x)by(apply Get;[exact(reached_domain _ _ _ _ At)|exact(reached_byte_order _ _ _ _ At)|exact L]).
destruct(Run q x r t At E)as(D & B);exists t;split;[exact(sites q Write x r t At Px E Flow)|auto].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look (set_locals ls(dec_clock x)) t r (proj1 Mx) E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QcjD.

Module Qcwi.
Import Qbk.
Import Qad.
Import QH7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaT QfG Qci QgZ Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkk Qih.
Import Qgb QSw QnC QaM.
Import QSF Qao Qag Qcc.
Import Qbh QuB Qem Qaa QaL QQ QaS QJ Qer.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwJ QbL Qcs.
Import Qbn Qaq.
Import Qcv Qyr QcL QhT Qaf Qeq Qc7 Qaa Qak Qai QbN QaS QeQ Qih QeC Qac.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qk3 QoP Qqd QkN QaZ QcI QY.
Import QbJ Qfy QGs QaW Qab.
Definition opening_group_key(k:mlstring):=
tail_key_check k 4 [seq_second;seq_second;declaration_tail;declaration_tail] process_body &&
call_global_check k(preserves_key k 10)frame_open_body.
Example opening_group_keys:forallb opening_group_key(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QbE Q8x QiI QaeF Qaw QdT.
Import Qjn Qeu.
Import QaA Qad Qco QgN Qb7 Qbk QaUw Qa1I QaL Qqa Qbs.
Import QvG QmB.
Import QZV Qd3 QgC Qbu QaF QbH QaO.
End Qcwi.

Module Qb9C.
Import Qbd Q1z Qaw Qam.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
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
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcm.
Import Qbi QaH.
Import Q1R Qb0 Qh3 Qaxt.
Import QaDe QaeH Qal9 QRI Qhw QawJ Qph.
Import QFZ Qbyl QaGc Qrn Qby.
Import QaAi Qd4.
Import Qbmo.
Import Qh2 QdK QbY Qdg QaY QfE QkD.
Import QaUw QajX Qcr Qe8 Qd1 Qko Qch QjC Qdx Qdc.
Import Qa2 QboS.
Import Q2h Qpd Qab Qax QGs Qbh Qqd Qfe Qk7 Qqa Qbs.
Import Qjn.
Import Qad9 Qkk.
Import Qa1I QzO Qcs Qer Qh1 QaS.
Import Qbk QbK.
Import Qazh Qaim Qavy Qaq Qazg QZV QaW QaK.
Import QaC QaI.
Import QcjD Qcn Qcwi QtR Qe2 QKS QGR Qjk QbA QbC Qbt ProtectedGlobal Qaw Qah.
Definition direct_dispatch_store (q:prog 64):=match q with Store a e=>dispatch_direct a e|_=>false end.




Local Opaque dispatch_body evaluate guest_table.
End Qb9C.

Module Qaam.
Import Qbd Q1z Qaw Qam.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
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
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qan Qcx QcB QcX Qcg Qe3 Qff Qcb Qb6 Qia.
Import alignment.
Import Qfy.
Import Qcm.
Import Qbi QaH.
Import Q1R Qb0 Qh3 Qaxt.
Import QaDe QaeH Qal9 QRI Qhw QawJ Qph.
Import QFZ Qbyl QaGc Qrn Qby.
Import QaAi Qd4.
Import Qbmo.
Import Qh2 QdK QbY Qdg QaY QfE QkD.
Import QaUw QajX Qcr Qe8 Qd1 Qko Qch QjC Qdx Qdc.
Import Qa2 QboS.
Import Q2h Qpd Qab Qax QGs Qbh Qqd Qfe Qk7 Qqa Qbs.
Import Qjn.
Import Qad9 Qkk.
Import Qa1I QzO Qcs Qer Qh1 QaS.
Import QbK.
Import Qazh Qaim Qavy Qaq Qazg QZV QaK.
Import QaC QaI.
Import QcjD Qcn QtR QKS QGR Qjk QbA QbC Qbt Qaw.
Import Qbo QIP Q51 Qb5 QaW ProtectedGlobal Qah Qbk.
Import Qe2 QbP QpB Qp8 QacL QJ Qbp Qcc Qcwi Qb9C.
Import QhD QabQ Q9F Qeq Qd3 QPJ QaU QeC.
Lemma preparation_is_reached {F}(s:state 64 F):reached process_child_tail s preparation s.
Proof.
assert(Site:reached process_child_tail s (Seq preparation prepared)s).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
eapply reached_child;[exact Site|apply seq_left_run].
Qed.
End Qaam.

Module QGv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb QiL Qw7 QkW QuH Qa9 QaB QzJ QcR QCi QB8 QCq Qht Qab QAN Qri QoH.
Import QxI Qac.
Import Qdi Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh Qfw QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import QaR Qa2 QaD Qd1 Qh3 Qos.
Import Qyh QvM Qoa QCN Qh4 QaG.
Import QC6 QxA QzS QlK QlH.
Import QiX Qlw.
Import QGT.
Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QFN QBW.
Import QG8 QAC Qtd QzY Qwp Qv2.
Import QHb QF5 QHk.
Import QHo QzL QGL Qjq.
Import QFf.
Local Opaque guest_table guestAst evaluate.
 
Theorem owner_reloc {F}(s t:state 64 F) r hp key value ret:
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r',heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row t stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(resident_query_truncate_result s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _)))))));
[exact(widen_truncate_row t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));
intros X AX BX;exact(apart_relocated t X r hp stop ns ord AX BX Grown).
Qed.
Import QGM QHl QBA Qos Qag.
 
Theorem jset_hist_gen {F}(Q:state 64 F->Prop)(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(exists top z fin,evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\
(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n nj)hp outer ->retained_journal_keys z log(w2n nj+1)top outer) /\
journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\
code z=guest_table /\has_word z(strlit "t")tab /\has_word z(strlit "key")key /\has_word z(strlit "value")value) ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After(top & z & fin & Ev & Frame & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & Cz & Tz & Kz & Vz) QEq SetStep.
pose proof Rs as(hq & _ & _ & _ & Hq & Al & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
{ refine(runtime_tables_across_journal s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);
rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold publish_journal in Ev.
destruct(returning_sequence(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1 & A1 & Rest).
destruct(assign_jn z z1 nj Nz A1)as(Fz1 & Lz1 & Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m & Em & Er).
destruct(ordinary_call_exit _ _ z1 m None Em Logic.I)as(vs & p & ls & rt & v & u & Args & Lk & Run2 & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold has_word in Tz,Kz,Vz;rewrite Tz,Kz,Vz in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite Cz1,Cz,hset_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "t",One);(strlit "key",One);(strlit "value",One)],[ValWord tab;ValWord key;ValWord value]))(dec_clock z1))in *.
assert(FrEn:state_frame en=state_frame(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+journal_bytes<=w2n tx)by exact After.
assert(OHen:owner_hist en tx log).
{ refine(owner_hist_at_entry s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(state_frame en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals];
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:has_word en(strlit "t")tab)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:has_word en(strlit "key")key)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Vn:has_word en(strlit "value")value)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(set_keeps_jn en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:journal_older_frame s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,heap_ptr_at en top0 /\aligned 3 top0 /\w2n hp<=w2n top0<=w2n heap_limit).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(state_frame en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(SetStep en u v OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Vn Run2 Cu)as Qu.
destruct(ret_const _ _ _ _ Er)as(Mu & Gu & Du & Bu & _).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem jset_hist_actual_gen {F}(Q:state 64 F->Prop) root(start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret:
mapped start ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->heap_ptr_at s hp ->aligned 3 hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K V At Run Before After QEq SetStep.
pose proof Rs as(hq & _ & _ & _ & Hq & _ & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(jset_records_with_arguments root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)
as(top & z & fin & Site & Ev & Frame & _ & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & PA).
apply(jset_hist_gen Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key value ret Rs OH Ms Hs Cn Fit Before After);[|exact QEq|exact SetStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold has_word in *;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)),(PA(strlit "value")ltac:(cbn;tauto)).
exact(conj T(conj K V)).
Qed.
End QGv.

Module Qa6R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qab QAN Qri.
Import QxI Qac.
Import Qar Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3.
Import QF0.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import Qfw QlH.
Import QGM QHl QBA Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa.
Import QIv Qv2 Qw7 Qwp QkW QuH QFN QiL.
Import QIB Qr1 QFf QAC Qht QyI Qam6 QzS Qam Qos QZ Qbk Qdi Qbi.
Local Opaque guest_table guestAst evaluate.
 
Definition live_footprint {F}(s:state 64 F)(bs tx msg log a:word 64):=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a \/
exists hp r b len,heap_ptr_at s hp /\reusable_instance_ready s hp r /\instance_segments r b len /\contained_word b len a.
Section Foot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,live_footprint s bs tx msg log a ->memory t a=memory s a.










 


End Foot.
End Qa6R.

Module QG5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qab QAN Qri.
Import QxI Qac.
Import Qar Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3.
Import QF0.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import Qfw QlH.
Import QGM QHl QBA Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa.
Import QIv Qv2 Qw7 Qwp QkW QuH QFN QiL.
Import Qa6R QIB Qr1 QFf QAC Qht QyI Qam6 QzS Qam Qos QZ Qbk Qdi Qbi.
Local Opaque guest_table guestAst evaluate.
 
Definition live_row {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first kbuf:word 64)(r:table_instance):=
(exists hp old fresh warm L,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
inner_extended s bs pl rows n bo arr tx log builder msg fence first L /\List.In r(L++(old++fresh)++warm)) \/
(exists hp off,heap_ptr_at s hp /\List.In off[16;48;64] /\gas_cell s tx off=Word(table_address r) /\truncate_row s hp r) \/
(exists hp outer rws,transaction_storage_directory s tx hp log kbuf outer rws /\(r=outer \/List.In r rws)).
 
Definition wit_footprint {F}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:Qas.builder_region)(msg fence first kbuf a:word 64):=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a \/
exists r b len,live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r /\instance_segments r b len /\contained_word b len a.
Section WFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a.
Lemma row_keep r b len a:live_row s bs pl rows n bo arr tx log builder msg fence first kbuf r ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof. intros R Sg C;apply Keep;right;right;right;right;exists r,b,len;auto. Qed.
Theorem wfootprint_tables L:
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros Gbs Gts(hq & old & fresh & warm & Lay) Ext.
pose proof Lay as(Hq & _).
pose proof(heap_fold s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Al Span Gbs Gts Dom Byt).
intros a[La|[La|[La|(r & b & len & I & Sg & C)]]];[apply Keep;left;exact La|apply Keep;right;left;exact La|apply Keep;right;right;left;exact La|].
apply(row_keep r b len a);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;right;exact I]]|exact Sg|exact C]. }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply(row_keep r b len x);[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|exact I]]|exact Seg|exact Cell]. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.






 


End WFoot.
End QG5.

Module Q7B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qab QAN Qri.
Import QxI Qac.
Import Qar Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3.
Import QF0.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import Qfw QlH.
Import QGM QHl QBA Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa.
Import QIv Qv2 Qw7 Qwp QkW QuH QFN QiL.
Import QG5 Qa6R QIB Qr1 QFf QAC Qht QyI Qam6 QzS Qam Qos QZ Qbk Qdi Qbi.
Local Opaque guest_table guestAst evaluate.
 
Definition other_row {F}(s:state 64 F)(tx log kbuf:word 64)(r:table_instance):=
(exists hp off,heap_ptr_at s hp /\List.In off[16;48;64] /\gas_cell s tx off=Word(table_address r) /\truncate_row s hp r) \/
(exists hp outer rws,transaction_storage_directory s tx hp log kbuf outer rws /\(r=outer \/List.In r rws)).
Section AFoot.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a ->memory t a=memory s a.
Hypothesis KeepRow:forall r b len a,other_row s tx log kbuf r ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a.








 




End AFoot.
End Q7B.

Module Q88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qht Qab QAN Qri.
Import QxI Qac.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.

Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import QGO QvM QaH.
Local Opaque guest_table guestAst evaluate.
 
Theorem rt_member_replace {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->table_address q<>table_address m) ->
List.In r items ->
heap_ptr_at fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,instance_segments r c k ->segment_apart b len c k) ->
contained_word b len x ->memory fin x=memory en x) ->
table_address r'=table_address r ->table_bytes r'=table_bytes r ->table_stride r'=table_stride r ->reusable_instance_ready fin stop r' ->
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r') ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\
inner_extended fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Uq:forall q,List.In q items ->table_address q=table_address r ->q=r).
{ intros q I E;exact(reusable_address_unique en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(table_address q=table_address r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\table_address q<>table_address r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I & Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,instance_segments q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:reusable_instance_group fin stop owns others).
{ apply(runtime_group_data_frame en fin hp stop owns others(group_sub en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1 & L2 & L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:reusable_instance_group fin stop owns(r'::others)).
{ apply(group_cons fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(instance_segments q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len /\contained_word b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold contained_word in *;lia]. }
destruct Ow as(b & len & O & Cell);destruct(Bnd b len O)as(L1 & L2 & L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(represents_block_row fin bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(represents_block_row fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(represents_block_row fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=rep_inst r r').
assert(UqO:forall q,List.In q old ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q & <- & Iq).
unfold rp,rep_inst;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,rep_inst;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(layout_rebuild2 en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(map_rep_rep fin bs r r' _ old Bo UqO Ea Eb Es)(map_rep_rep fin tx r r' _ fresh To UqF Ea Eb Es)(map_rep_rep fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>table_address(rp x))table_address(fun q=>rep_addr r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl' & Tl' & Wl' & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(heap_fold fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->reusable_instance_ready fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(rows_unique fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(rows_unique fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(rows_unique fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0 & <- & Im0).
unfold rp;rewrite(rep_addr r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
Import Qr1 Q7B QG5 Qam Qar Qad Qdi Qbi Qri Qtd QnM QiL QaE.
 







 



 
Theorem rt_member_replace3 {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->table_address q<>table_address m) ->
List.In r items ->
heap_ptr_at fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(inners++items) /\table_address q<>table_address r /\instance_segments q b len) ->
contained_word b len x ->memory fin x=memory en x) ->
table_address r'=table_address r ->table_bytes r'=table_bytes r ->table_stride r'=table_stride r ->reusable_instance_ready fin stop r' ->
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r') ->
runtime_message_tables fin bs pl rows n bo arr tx log builder msg fence first /\
inner_extended fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Uq:forall q,List.In q items ->table_address q=table_address r ->q=r).
{ intros q I E;exact(reusable_address_unique en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(table_address q=table_address r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\table_address q<>table_address r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I & Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,instance_segments q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(reusable_table_contents_segments en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:reusable_instance_group fin stop owns others).
{ apply(runtime_group_data_frame en fin hp stop owns others(group_sub en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I'(conj Nq Seg))))))Cell). }
assert(Gnew:reusable_instance_group fin stop owns(r'::others)).
{ apply(group_cons fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(instance_segments q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word in *;lia. }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(represents_block_row fin bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(represents_block_row fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(represents_block_row fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=rep_inst r r').
assert(UqO:forall q,List.In q old ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->table_address q=table_address r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q & <- & Iq).
unfold rp,rep_inst;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,rep_inst;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(layout_rebuild2 en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(map_rep_rep fin bs r r' _ old Bo UqO Ea Eb Es)(map_rep_rep fin tx r r' _ fresh To UqF Ea Eb Es)(map_rep_rep fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>table_address(rp x))table_address(fun q=>rep_addr r r' q Ea));exact ND. }
split;[exists stop,(List.map rp old),(List.map rp fresh),(List.map rp warm);exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl' & Tl' & Wl' & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(heap_fold fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->reusable_instance_ready fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(rows_unique fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(rows_unique fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(rows_unique fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(group_sub fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0 & <- & Im0).
unfold rp;rewrite(rep_addr r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End Q88.

Module QbVk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qab QAN Qri.
Import QxI Qac.
Import Qar Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3.
Import QF0.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import Qfw QlH.
Import QGM QHl QBA Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa.
Import QIv Qv2 Qw7 Qwp QkW QuH QFN QiL.
Import QG5 Qa6R QIB Qr1 QFf QAC Qht QyI Qam6 QzS Qam Qos QZ Qbk Qdi Qbi.
Import Q7B.
Local Opaque guest_table guestAst evaluate.
 
Section AFoot3.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,registered_storage_table rws ptr <->registered_storage_table prior ptr) ->
table_address outer=address ->transaction_storage_directory s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.






 


End AFoot3.
End QbVk.

Module Qa6S.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Lemma all_known_targets_before_heap {F}(s:state 64 F)bs tx hp log buf outer rows msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
forall tab key,known_journal_table s tx(table_address outer)rows tab key ->w2n tab+88<=w2n hp.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)
(_ & _ & _ & _ & H & _ & _ & _ & (R & _ & Inner & _) & _)tab key Cases;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Cases as[(off & I & Slot)|[->|(src & I & <- & _)]].
- assert(Entry:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];split;[cbn;tauto|reflexivity|cbn;tauto|reflexivity|cbn;tauto|reflexivity]. }
destruct Entry as(spec & Isp & <-);destruct(catalog_member_address s tx _ _ spec tab Tr Isp Slot)as(r & Ir & <-).
assert(Member:List.In r((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1(proj1 Group r Member))as(Base & Width & Wide & Contents).
exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide _ _ (or_introl(conj eq_refl eq_refl))))).
- exact(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
- exact(row_segments_below s hp src _ _ (proj1(Inner src I))(or_introl(conj eq_refl eq_refl))).
Qed.
End Qa6S.

Module Qa4f.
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
Import QQ Qaj QaD Qcf QQB Qaf QaT Qat QZ Qag Qbp Qgt QT QN QCn Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa QsB QcR Qbt Qac QaM Qau QaY.
Import Qaum Qbx Qcs QER QaL Qcz Qao QaA QaT QaZ.
Import Qod QaE QaG QZ Qae QaI.
Import Quw Qos.
Import QaDd Qar QoH Qbj Qa2.

Import QbX Qan Qck.

Import QiL Qao5 ProtectedGlobal Qah QnX QaV Qay.

Import QhN QaN0.
Import QaOW Qar0 Qbae QBA Qfw Qeu Qjg Qbp QbKV QbbV Qag Qab.
Definition cap_value(g:fmap mlstring(panSem.v 64)):=exists w,FLOOKUP g cap_key=Some(ValWord w) /\(w=n2w 0 \/w=n2w journal_capacity).




Definition journal_append_ready {F}(s:state 64 F):=
FLOOKUP(globals s)cap_key=Some(ValWord(n2w journal_capacity)) /\exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<journal_capacity.
Lemma tested_append_ready {F}(s u:state 64 F)(deleting:bool):code s=guest_table ->cap_value(globals s) ->
evaluate((if deleting then delete_guard else Qos.journal_guard),s)=(None,u) ->journal_append_ready s.
Proof.
intros C(cap & Cap & Values)Run;assert(Live:exists n,FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<w2n cap).
{ destruct deleting;[exact(proj2(deletion_guard_has_room s u cap C Cap Run))|exact(proj2(guard_has_room s u cap C Cap Run))]. }
destruct Live as(n & N & Lt);destruct Values as[->| ->];[change(w2n n<0)in Lt;lia|].
split;[exact Cap|exists n;exact(conj N Lt)].
Qed.
Lemma returning_set_append_ready {F}(s t:state 64 F)rv: mapped s ->cap_value(globals s) ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return rv),t) ->journal_append_ready s.
Proof.
intros M Cap Run;pose proof(reached_root (function_body guestFn_jset)s)as At;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence Qos.journal_guard journal_after_guard b last rv eq_refl Body)as(u & Guard & Tail).

assert(G:globals b=globals s)by(exact Gl).
unfold journal_append_ready;rewrite <-G;exact(tested_append_ready b u false(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.

Lemma returning_delete_append_ready {F}(s t:state 64 F)rv: mapped s ->cap_value(globals s) ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return rv),t) ->memory_globals t=memory_globals s \/journal_append_ready s.
Proof.
intros M Cap Run;pose proof(reached_root (function_body guestFn_jdel)s)as At;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).

destruct(early_delete_exit_state _ _ b last rv Next Body)as[Same|(Visit & Work)].
- left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Same;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity.
- right;destruct(returning_sequence delete_guard delete_after_guard b last rv eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
unfold journal_append_ready;rewrite <-G;exact(tested_append_ready b u true(proj1 Mb)ltac:(rewrite G;exact Cap)Guard).
Qed.
End Qa4f.

Module Qa5F.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QyA QCh QiS Qah.
Lemma constructor_count_checked:
forallb(entry_ok (strlit "journal_n") field_constructors)(functions guestAst) &&
keeps_key (strlit "journal_n") field_constructors (named_inner_constructor(strlit "inner"))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reached_named_jset_run {F}(s t:state 64 F)r value key target query val:
mapped s ->has_word s target(table_address r) ->has_word s query key ->has_word s val value ->
evaluate(named_jset target query val,s)=(None,t) ->
exists en fin rv,reached (named_jset target query val)s(function_body guestFn_jset)en /\state_frame en=state_frame s /\state_frame t=state_frame fin /\
has_word en(strlit "t")(table_address r) /\has_word en(strlit "key")key /\has_word en(strlit "value") value /\
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin).
Proof.
intros M T K V Run.
destruct(returning_local_call s t None _ _ Run)as(body & ls & rt & rv & fin & Entry & Body & Frame & _).
pose proof Entry as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T,K,V;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exists en,fin,rv;split;[eapply reached_child;[constructor|eapply called_run;exact Entry]|];exact(conj eq_refl(conj Frame(conj eq_refl(conj eq_refl(conj eq_refl Body))))).
Qed.
End Qa5F.

Module Qa8q.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Theorem publish_new_storage_row_keys {F}(s en fin:state 64 F)bs tx hp log buf outer rows msg fence first owns n fresh alloc next ret:
runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->table_address fresh=hp ->
(forall i,w2n i<w2n n ->forall off,off=0 \/off=8 \/off=24 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off) ->
mapped en ->heap_ptr_at en alloc ->w2n alloc<=w2n heap_limit ->w2n log+journal_bytes<=w2n alloc ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) ->has_word en(strlit "t")(table_address outer) ->
88<=w2n log ->ordered_journal_updates(function_body guestFn_jset)en log ->
evaluate(function_body guestFn_jset,en)=(Some(panSem.Return ret),fin) ->
retained_journal_keys fin log(w2n n+1)next fresh.
Proof.
intros Group Dir Hist Id Keep M H Fit Bound J Cap Count T Low Updates Run.
set(A:=fun (tab key:word 64)=>tab<>hp).
assert(Good:A(table_address outer)alloc).
{ pose proof(all_known_targets_before_heap s bs tx hp log buf outer rows msg fence first owns Group Dir (table_address outer) alloc (or_intror(or_introl eq_refl))).
unfold A;intro E;rewrite E in *;lia. }
assert(Past:journal_targets en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key & Saved & Allowed).
exists a,k,v;split;[rewrite Keep by tauto;exact Tab|];split;[rewrite Keep by tauto;exact Key|];split;[rewrite Keep by tauto;exact Saved|].
pose proof(all_known_targets_before_heap s bs tx hp log buf outer rows msg fence first owns Group Dir a k Allowed).
unfold A;intro E;subst a;lia. }
destruct(returning_jset_journal_catalog en fin alloc log n (table_address outer) ret A M H Fit Bound J Cap Count T Good Past Low Updates Run)as(top & z & Site & Hp & Grow & Al & After).
intros i Lt E;destruct(After i Lt)as(a & k & v & Tab & _ & _ & Distinct);rewrite E in Tab;injection Tab as <-;exact(False_rect _ (Distinct Id)).
Qed.
End Qa8q.

Module Qa5G.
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
Import QQ Qaj QaD Qcf QQB Qaf QaT Qat QZ Qag Qbp Qgt QT QN QCn Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa QsB QcR Qbt Qac QaM Qau QaY.
Import Qaum Qbx Qcs QER QaL Qcz Qao QaA QaT QaZ.
Import Qod QaE QaG QZ QaI.
Import Quw Qos.
Import QaDd Qar QoH Qbj Qa2.

Import QbX Qan Qck.

Import QiL Qao5 ProtectedGlobal Qah QnX QaV Qay.

Import QhN QaN0.
Import QaOW Qar0 Qbae QBA Qfw Qeu Qjg Qbp QbKV QbbV Qag Qab.

Import Qad Qae Qa4f QaF QaO.




Definition append_tail(deleting:bool):prog 64:=match (if deleting then publish_delete else publish_journal) with Seq _ tail=>tail|_=>Skip end.
Lemma append_count_exact {F}(s t:state 64 F)(deleting:bool)rv n:
code s=guest_table ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
evaluate((if deleting then publish_delete else publish_journal),s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w).
Proof.
intros C N E.
assert(Shape:(if deleting then publish_delete else publish_journal)=Seq count_increment(append_tail deleting))by(destruct deleting;reflexivity).
rewrite Shape in E.
destruct(returning_sequence count_increment(append_tail deleting)s t rv eq_refl E)as(u & Inc & Tail).
assert(V:eval s(Op asm.Add[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite evaluate_eqn in Inc;cbn[count_increment evaluate_body]in Inc;rewrite V in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as <-|discriminate Inc].
assert(Q:globals_check journal_key(routine_keeps_global journal_key 16)(append_tail deleting)=true)by(destruct deleting;vm_compute;reflexivity).
rewrite(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ Q (set_global journal_key (ValWord(n+n2w 1)%w)s) t _ C Tail).
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa5G.

Module Qbag.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Theorem storage_miss_journal_publication {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
exists en fin top rv,
mapped en /\reached storage_write_miss s(function_body guestFn_jset)en /\evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\
heap_ptr_at en top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\
has_word en(strlit "t")(table_address outer) /\has_word en(strlit "key")addr /\has_word en(strlit "value")hp /\
ordered_journal_updates(function_body guestFn_jset)en log /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x+8<=w2n hp ->memory en x=memory s x).
Proof.
intros M Dir Count Low T K (Sets & Dels) Run.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(He:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
exists en,fin,top,rv;refine(conj Me(conj At(conj Body(conj Exit(conj He(conj Align(conj Grow(conj _ (conj C(conj N(conj Room(conj Target(conj Key(conj Value(conj U _))))))))))))))).
- rewrite Ge,G by(cbn;tauto);exact J.
- change(memaddrs(state_frame en)=memaddrs s /\be(state_frame en)=be s /\forall x,w2n x+8<=w2n hp ->memory(state_frame en)x=memory s x);rewrite Entry;exact(conj Dom(conj Byte Old)).
Qed.
End Qbag.

Module Qdek.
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
Import QU Qba QaE QaE1 QaDJ Qos Quw QaL QQ QJ Qac QN QaT Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qbp QaA QT Q0z QU QaE Qfw Qos QQ Qbn QJ Qac Qeu QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbad Qam6 QaDd Quw Qj1 QoH Qar Qht Qb0 Qaf Qfx QqN QY.
Import QyI.

Import Qar0 QbrJ.
Lemma typed_increment_frame {F} root(start s t:state 64 F)hp log n outer x y ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")(table_address outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start journal_after_guard s ->evaluate(journal_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=table_address outer) in *.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(journal_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
assert(Bsize:w2n bytes=table_bytes outer)by exact(journal_lookup_key_width s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite <-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma typed_jset_publication {F} root(start s t:state 64 F)hp log outer ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->reached root start (function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin n,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\journal_write_frame s z hp next log /\
forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
set(tab:=table_address outer) in *.
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0 & _ & B0 & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem D0 B0 Row)).
destruct(typed_increment_frame root start b last hp log n outer (Word x)(Word y) ret Rb Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb Old V Tail)
as(z & fin & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdek.

Module QbB3.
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
Import QQ Qaj QaD Qcf QQB Qaf QaT Qat QZ Qag Qbp Qgt QT QN QCn Qba QU QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJ QG Qaa QsB QcR Qbt Qac QaM Qau QaY.
Import Qaum Qbx Qcs QER QaL Qao QaA QaT QaZ.
Import Qod QaE QaG QZ Qae QaI.
Import Qjg Quw.
Import Qos QaB.
Import Qeu Qfj QlC QaoC Qad Qha QcP Qa8 QaDJ.

Import Qfw Q0z Qbn.
Import Qar0 Qcz.
Import alignment.
Import Qhq Qb0 Qae Qdek QoH Qar Qht.
Theorem typed_jset_writer_frame {F} root(start s t:state 64 F)hp log outer key val ret:
truncate_row s hp outer ->let tab:=table_address outer in
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reached root start (function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv n,let next:=heap_next hp(n2w(table_bytes outer))in reached root start(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros Row tab M H Fit Bound J Cap T K V At Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_publication root start s t hp log outer ret Row M H Fit Bound J Cap T At Run)
as(z & last & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
destruct(returning_sequence journal_increment (Seq journal_set_call(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w) z)in *.
assert(AtCall:reached root start journal_set_call u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(returning_sequence journal_set_call _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _ (or_introl eq_refl)),(L _ (or_intror(or_introl eq_refl))),(L _ (or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,n;fold next;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End QbB3.

Module QcjE.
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
Import Qbp QaA QT Q0z QU QaE Qfw Qos QQ Qbn QJ Qac Qeu QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qar0 Qbad Qam6 QaDd Quw Qj1 QoH Qar Qht Qb0 Qaf Qfx QqN QY.
Import QyI QbrJ.
Import Qb9w QazT QbB2.
Theorem jset_returns_typed_keys {F} root(start s t:state 64 F)hp log n ret outer:
let tab:=table_address outer in
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->88<=w2n log ->ordered_journal_updates root start log ->mapped start ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
retained_journal_keys t log(w2n n+1)(heap_next hp(n2w(table_bytes outer)))outer.
Proof.
intros tab M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(Bsize:w2n bytes=table_bytes outer)by exact(journal_lookup_key_width b hp outer bytes Rb Tb Read).
rewrite <-Bsize,n2w_w2n.
exact(published_keys_at_return root start z fin t publish_journal log(w2n n+1)(heap_next hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End QcjE.

Module Qdel.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QbB3 QcjE QazT QaQQ QyI QzS.
Theorem publish_registered_journal_keys {F}(s t:state 64 F)hp log outer src prior key n ret:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")(table_address src) ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
retained_journal_keys s log(w2n n)hp outer ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\retained_journal_keys t log(w2n n+1)top row.
Proof.
intros a bits Row H Fit Bound J Cap Away Query M T K V W Values Al Low Space Count Past Updates Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_writer_frame _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct(publish_registered_table en fin next outer src prior key rv (raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
P A(proj2 Grow) Q Me Te Ke Ve W (owned_terminal_segments s en hp outer _ _ Row Dom Old Values)SetRun)
as(stop & r & Choice & Ready & Own & Index).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
fold next in A,Grow,Names,Mem.
pose proof Choice as Form.
assert(Order:w2n stop<=w2n top /\table_address r=table_address outer).
{ destruct Choice as[(-> & ->)|(ns & ord & -> & Ps & _)];[auto|unfold heap_ptr_at in Ps;rewrite Pt in Ps;injection Ps as <-;split;[lia|reflexivity]]. }
exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|split;[exact Aq|split;[lia|split;[exact(proj2 Order)|]]]].
split;[apply(truncate_row_frame fin t top r Frame);exact(raise_row_bound fin stop top r Ready(proj1 Order))|].
split;[change(owned_terminal_table(state_frame t)(table_address r)bits(registered_storage_table(src::prior)));rewrite Frame;exact Own|].
split;[change(indexed_inner_values(state_frame t)r(src::prior));rewrite Frame;exact Index|].
pose proof(jset_returns_typed_keys _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.
assert(Line:retained_inner_layout next outer top r).
{ destruct Form as[(-> & _)|(ns & ord & -> & _)].
- unfold retained_inner_layout;repeat split;intros;auto;lia.
- apply(relocated_inner_layout fin next outer top ns ord (raise_row_bound fin stop top _ Ready(proj1 Order)));lia. }
apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top outer r (N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(retained_inner_key next outer top r k Line)|exact Keys].
Qed.
End Qdel.

Module Qbmt.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import Qdel QaRH QAy QzS.
Theorem storage_miss_keeps_outer_keys {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(array_capacity(table_arrays_at outer))(table_stride outer)addr(table_bytes outer)) ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
retained_journal_keys s log(w2n n)hp outer ->
forall next row fresh,heap_ptr_at t next ->truncate_row t next row ->table_address row=table_address outer ->table_address fresh=hp ->table_bytes fresh=32 ->
retained_journal_keys t log(w2n n+1)next row.
Proof.
intros M Dir Count Low T K Query U Run Past next row fresh Nt Rt Id FId FW.
destruct(storage_miss_journal_publication s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Re:truncate_row en top outer)by(exact(raise_row_bound en hp top outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))).
assert(Pre:retained_journal_keys en log(w2n n)top outer).
{ apply(retained_keys_transport s en log(w2n n)(w2n n)hp top outer outer(N.le_refl _)eq_refl);[|intros k Reg;apply(journal_key_region_grow hp outer k top Reg);lia|exact Past].
intros i off Lt Off;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Off;lia);destruct Off;lia. }
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)top(array_keys(table_arrays_at outer))(array_nodes(table_arrays_at outer))(array_order(table_arrays_at outer))(array_capacity(table_arrays_at outer))(table_stride outer)addr(table_bytes outer)).
{ destruct Query as[Z|Q];[left|right].
- unfold root_known_empty,gas_cell in *;rewrite(Seg(table_address outer)88);[exact Z|left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- destruct Q as(Allocated & Fit' & Away);split;[intros b I;destruct(Allocated b I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(publish_registered_journal_keys en fin top log outer fresh rows addr n rv Re H ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) J Cap
(journal_before_linked_row s hp log outer R L)Q Me Tab Key ltac:(rewrite FId;exact V) FW
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned)A Low ltac:(lia) N Pre Updates Ev)
as(q & target & Ptr & _ & _ & Id2 & Shape & _ & _ & Keys).
assert(E:heap_ptr_at fin next)by(change(heap_ptr_at(state_frame fin)next);rewrite <-Exit;exact Nt).
unfold heap_ptr_at in Ptr,E;rewrite E in Ptr;injection Ptr as <-.
assert(Ident:target=row)by(exact(ready_instance_unique t next next target row(proj1(truncate_row_frame fin t next target Exit Shape))(proj1 Rt)ltac:(congruence))).
subst target;change(retained_journal_keys(state_frame t)log(w2n n+1)next row);rewrite Exit;exact Keys.
Qed.
End Qbmt.

Module Qdem.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Theorem storage_miss_initializes_keys {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
forall fresh next,table_address fresh=hp ->retained_journal_keys t log(w2n n+1)next fresh.
Proof.
intros M Group Dir Hist Count Low T K (Sets & Dels) Run fresh next Id.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
change(retained_journal_keys(state_frame t) log(w2n n+1)next fresh);rewrite Exit.
apply(publish_new_storage_row_keys s en fin bs tx hp log buf outer rows msg fence first owns n fresh top next rv Group Dir Hist Id).
- intros i Lt off Off;unfold gas_cell;change(memory(state_frame en)(journal_slot log i+n2w off)%w=memory s(journal_slot log i+n2w off)%w);rewrite Entry;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite frame_slot_offset by(destruct Off as[->|[->| ->]];pose proof(w2n_lt hp);lia);destruct Off as[->|[->| ->]];lia.
- exact Me.
- change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr.
- lia.
- lia.
- rewrite Ge,G by(cbn;tauto);exact J.
- exact C.
- exact N.
- exact Target.
- exact Low.
- exact U.
- exact Body.
Qed.
End Qdem.

Module QbjF.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qdem.
Theorem storage_miss_extends_inner_history {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
inner_key_history s tx log(w2n n)hp rows ->forall fresh next,table_address fresh=hp ->w2n hp<=w2n next ->inner_key_history t tx log(w2n n+1)next(fresh::rows).
Proof.
intros M Group Dir Hist Count Low T K Updates Run Prev fresh next Id GrowTo r [<-|I].
- split.
+ destruct Group as(h & _ & _ & _ & P & _ & _ & _ & Tx & Fence & Msg & Bound & _);pose proof Dir as(_ & _ & _ & _ & Hp & _);unfold heap_ptr_at in Hp,P;rewrite Hp in P;injection P as <-;rewrite Id;lia.
+ exact(storage_miss_initializes_keys s t bs tx hp log buf outer rows msg fence first owns n addr M Group Dir Hist Count Low T K Updates Run fresh next Id).
- destruct(Prev r I)as(Order & Keys);split;[exact Order|];destruct Updates as(Sets & Dels).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Inner & _) & _).
destruct(Inner r I)as(_ & _ & _ & Apart).
assert(Dist:table_address outer<>table_address r).
{ intro E;destruct(Apart _ _ _ _ (or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as[L|L];rewrite E in L;lia. }
set(A:=fun (tab k:word 64)=>tab=table_address r ->journal_key_region next r k).
assert(Past:journal_targets en log(w2n n)A).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key' & Saved & Allowed).
assert(Keep:forall off,off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;unfold gas_cell;change(memory(state_frame en)(journal_slot log i+n2w off)%w=memory s(journal_slot log i+n2w off)%w);rewrite Entry;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _) by lia;refine(conj Tab(conj Key'(conj Saved _))).
intro E;rewrite E in Tab;destruct(Keys i Lt Tab)as(kk & Eq & Region);rewrite Key' in Eq;injection Eq as <-.
destruct Region as(z & B & C' & W & Z & Protect);exists z;refine(conj B(conj C'(conj W(conj _ Protect))));lia. }
assert(He:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr).
destruct(returning_jset_journal_catalog en fin top log n(table_address outer)rv A Me He ltac:(lia)ltac:(lia)
ltac:(rewrite Ge,G by(cbn;tauto);exact J) C N Target ltac:(intro E;contradiction)Past Low U Body)as(_ & _ & _ & _ & _ & _ & After).
change(retained_journal_keys(state_frame t)log(w2n n+1)next r);rewrite Exit;intros i Lt Target'.
destruct(After i Lt)as(a & k & v & Tab & Key' & _ & Region).
change(gas_cell fin(journal_slot log i)0=Word(table_address r))in Target';rewrite Target' in Tab;injection Tab as <-;exists k;exact(conj Key'(Region eq_refl)).
Qed.
End QbjF.

Module QbjG.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Theorem storage_miss_catalog_and_count {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
journal_targets t log(w2n n+1)(known_journal_table s tx(table_address outer)rows).
Proof.
intros M Group Dir Hist Count Low T K (Sets & Dels) Run.
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (Row & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as OuterEnd.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Ptr & Align & Grow & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
destruct(reached_named_jset_run mid t outer hp addr (strlit "outer")(strlit "addr")(strlit "inner") Mm
ltac:(unfold has_word;rewrite Loc by discriminate;exact T)ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Site & Entry & Exit & Target & Key & Value & Body).
assert(At:reached storage_write_miss s(function_body guestFn_jset)en).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Alloc]|exact Site]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log).
{ split;intros st R;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
assert(Ge:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mm).
pose proof constructor_count_checked as Ck;apply andb_true_iff in Ck as[Closed Checked].
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n)).
{ rewrite Ge,<-Count;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Alloc). }
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Ge,G by(cbn;tauto);exact Cap).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Body)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(He:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Entry;exact Ptr).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Ge,G by(cbn;tauto);exact J).
split.
- destruct(jset_before_publication_frame _ _ en fin top log (table_address outer) rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) Je C Target (reached_root _ _) Body)
as(z & last & next & len & R & E & Fr & _ & _ & _ & _ & _ & Names & _).
change(FLOOKUP(globals(state_frame t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(state_frame fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(append_count_exact z last false rv n(path_code _ _ (proj1 Me) _ _ R));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|].
assert(Past:journal_targets en log(w2n n)(known_journal_table s tx(table_address outer)rows)).
{ intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab & Key' & Saved & Allowed).
assert(Keep:forall off,off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;unfold gas_cell;change(memory(state_frame en)(journal_slot log i+n2w off)%w=memory s(journal_slot log i+n2w off)%w);rewrite Entry;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(L & R).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists a,k,v;rewrite !(Keep _) by lia;auto. }
destruct(returning_jset_journal_catalog en fin top log n(table_address outer)rv (known_journal_table s tx(table_address outer)rows) Me He ltac:(lia)ltac:(lia) Je C N Target (or_intror(or_introl eq_refl)) Past Low U Body)as(_ & _ & _ & _ & _ & _ & Out).
change(journal_targets(state_frame t)log(w2n n+1)(known_journal_table s tx(table_address outer)rows));rewrite Exit;exact Out.
Qed.
End QbjG.

Module QbjH.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Theorem storage_miss_keeps_rollback_pointers {F}(s t:state 64 F)tx hp log buf outer rows n addr:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
retained_journal_pointers s log(w2n n)outer rows ->
forall row fresh,table_address row=table_address outer ->
retained_journal_pointers t log(w2n n+1)row(fresh::rows).
Proof.
intros M Dir Count Low T K U Run Past row fresh Id.
destruct(storage_miss_journal_publication s t tx hp log buf outer rows n addr M Dir Count Low T K U Run)
as(en & fin & top & rv & Me & Site & Ev & Exit & H & A & Grow & J & Cap & N & Room & Tab & Key & V & Updates & Dom & Byte & Old).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & Owned).
assert(Header:=row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl))).
assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Pre:retained_journal_pointers en log(w2n n)outer rows).
{ intros i Lt;assert(Keep:forall off,off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;unfold gas_cell;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite !(Keep _) by lia;exact(Past i Lt). }
pose proof(returning_jset_rollback_history en fin top log n(table_address outer)addr rv outer rows Me H ltac:(lia)ltac:(lia)J Cap N Tab Key
(raise_row_bound en hp top outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned) Pre Low Updates Ev)as Done.
change(retained_journal_pointers(state_frame t)log(w2n n+1)row(fresh::rows));rewrite Exit;apply(retained_journal_rebase fin log(w2n n+1)outer rows row(fresh::rows) Done Id).
intros ptr(r & I & E & W);exists r;split;[right;exact I|auto].
Qed.
End QbjH.

Module Qden.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QbPI QyA.
Import QbGp QaRH.
Import QbVi Qb9u.
Theorem registered_publication_frames_all {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(registered_publication_frames_peer s t hp log outer src prior key Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run)
as(top & row & P & A & Size & Id & R & O & I & Width & Src & Z & Out & Pair).
destruct(journal_linked_table_peers en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Shape & Peers).
assert(Frame:state_frame fin=state_frame t)by exact(eq_sym Exit).
assert(Top:heap_ptr_at t stop)by(change(heap_ptr_at(state_frame t)stop);rewrite Exit;exact Hp).
unfold heap_ptr_at in Top,P;rewrite P in Top;injection Top as <-.
assert(Eq:target=row)by exact(ready_instance_unique t top top target row(proj1(truncate_row_frame fin t top target Exit Shape))(proj1 R)ltac:(congruence));subst target.
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj R(conj O(conj I(conj Width(conj Src(conj Z(conj Out(conj Pair _)))))))))))).
intros peer Before Away Disj.
destruct(Peers peer(truncate_row_frame s en hp peer Entry Before)Away Disj)as(Done & Sep).
exact(conj(truncate_row_frame fin t top peer Exit Done)Sep).
Qed.
End Qden.

Module QbjI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QbPI QyA.
Import QCh.
Import QaFE QFc QbVi QfL Qah Qbb.
Import Qden.
Theorem register_storage_miss_peers {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,table_address src=hp /\table_bytes src=32 /\heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(fun b n=>b=log /\n=journal_bytes)src /\apart_from(instance_segments row)src /\
has_word t(strlit "inner")(table_address src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->truncate_row t top peer /\apart_from(instance_segments peer)row /\apart_from(instance_segments peer)src).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer b n Row Seg);unfold contained_word in Cell;lia. }
assert(Q:root_known_empty mid(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:apart_from(fun b n=>b=log /\n=journal_bytes)src).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid next src Ready Z)as(Src & Empty & _).
assert(Apart:apart_from(instance_segments src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(registered_publication_frames_all mid t next log outer src prior key
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(owned_terminal_segments s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair & Remain).
destruct(returning_local_call mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold has_word;rewrite Locals,Addr;exact Name|].
split;[intros k Ne;rewrite Locals;apply Loc;exact Ne|].
intros peer Before LogApart TableApart.
assert(Peer:truncate_row mid next peer).
{ apply(raise_row_bound mid hp next peer);[|lia];apply(truncate_row_segments s mid hp peer Before Dom Byte).
intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp peer b n Before Seg);unfold contained_word in Cell;lia. }
destruct(Remain peer Peer LogApart TableApart)as(End & SeparateRow).
refine(conj End(conj SeparateRow _));intros b n c k Bs Cs.
pose proof(row_segments_below s hp peer b n Before Bs).
pose proof(instance_span mid next src c k Ready Cs)as Range;rewrite Addr in Range;left;lia.
Qed.
End QbjI.

Module Qdeo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QbPI QyA.
Import QbGp QaRH.
Import QbVi Qb9u.
Import QaAL.
Theorem storage_pointer_keeps_older_region {F}(s t:state 64 F)hp log outer ptr key b n:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun c len=>c=log /\len=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")ptr ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_outer_publication,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Low Len Older LogApart Run.
destruct(named_jset_run s t outer ptr key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(journal_linked_table_frame en fin hp log outer key ptr rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(earlier_region_apart s hp outer b n Row Older)Cell).
- change(memory(state_frame en)x=memory s x);rewrite Entry;reflexivity.
Qed.
End Qdeo.

Module Qbmu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QbPI QyA.
Import QCh.
Import QaFE QFc QbVi QfL Qah Qbb.
Import Qdeo.
Theorem storage_miss_keeps_older_region {F}(s t:state 64 F)hp log outer key owns peers b n:
let a:=table_arrays_at outer in sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address outer) ->segment_apart b n log journal_bytes ->
evaluate(storage_write_miss,s)=(None,t) ->forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros a Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Low Len Older LogApart Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros base len x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer base len Row Seg);unfold contained_word in Cell;lia. }
assert(Q:root_known_empty mid(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros base len c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;transitivity(memory mid x).
- exact(storage_pointer_keeps_older_region mid t next log outer hp key b n
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)Name Low Len Older LogApart Run x Cell).
- apply Keep;unfold contained_word in Cell;lia.
Qed.
End Qbmu.

Module QpZ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QbZ Qb2 QdY QY Qap.
Open Scope N_scope.

Import alignment.
Import QdH QbJ Qd7 QgA QbW QbK Qar Qbj Qa2 QjV Qho Qbd QaR Qdu QiB QdC QbT Qlg QiM Qam Qd2 Qad.
Import QaH QrN Qaw.
Import QaJ Qh4 Quo QiX QEU QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhU Qdf Qbi QaQ QaE Qfw Qcw Qa3 Qbe Qb8 Qcq QjX Qds.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb2 QZ QaE Qfw Qdi QQ Qab Qbd Qg6 Qac QJ Qhq QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbi Qa2 Qa3 Qbe Qb8 Qcq QaR QaX QaQ.
Theorem reserved_tables_across_older_frame {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
{ intros a [B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia.
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
}
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem older_frame_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg [L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
apply Write;lia. }
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(catalog_read_piece_floor s hp dir parts records zones floor Cat Floor b len Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b len Piece)as(_ & _ & End);apply Write;lia. }
assert(Ix:instance_ready t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];destruct(instance_span s hp index b len (conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a [L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(runtime_group_data_frame s t hp top reg _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(catalog_reads_before_frame s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QpZ.

Module Qdep.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Theorem storage_miss_rollback_directory {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->storage_query_at s hp outer addr ->
ordered_journal_updates storage_write_miss s log ->evaluate(storage_write_miss,s)=(None,t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\has_word t(strlit "inner")hp /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & _);pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(journal_before_linked_row s hp log outer Row L)as Away;set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 Row)Away)|intros r q [<-|[]][<-|[]];congruence]. }
assert(Bd:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(register_storage_miss_peers s t hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Owned Run)
as(top & row & src & Addr & Width & Pt & A & Grow & Id & R & O & I & W & Linked & Empty & Out & Inside & Sep & Name & Locals & Rest).
assert(Keep:forall x,contained_word tx 72 x ->memory t x=memory s x).
{ exact(storage_miss_keeps_older_region s t hp log outer addr P [] tx 72 Base Al G ltac:(intros c len [-> ->];lia)
Row H Fit Bd J Cap (conj eq_refl eq_refl) Query M T K Tlow ltac:(lia)Older Apart Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold gas_cell;rewrite Keep;[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Jf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Cf) (storage_write_miss,s)(proj1 M)eq_refl _ _ Run)]. }
assert(Dt:transaction_storage_directory t tx top log buf row(src::rows)).
{ refine(conj _(conj _(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
- rewrite Stable by(cbn;tauto);exact Ts.
- rewrite Id;exact(Slots 32 _ ltac:(lia)Slot).
- lia.
- lia.
- rewrite Stable by(cbn;tauto);exact J.
- rewrite Stable by(cbn;tauto);exact Cap.
- exact(storage_directory_miss s t hp top log buf outer rows row src SD Lbuf Addr Width Id R Linked Sep Rest).
- rewrite W;exact O. }
destruct(storage_miss_catalog_and_count s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run)as(Nt & Room & Ct).
exists src;refine(conj Addr(conj Width(conj _(conj Nt(conj Room(conj _ _)))))).
- rewrite <-Addr;exact Name.
- exists top,row,(src::rows);refine(conj _(conj _(conj Id(conj Dt(conj _(conj _ _))))));[tauto|lia| | |].
+ exact(storage_miss_keeps_rollback_pointers s t tx hp log buf outer rows n addr M Dir Count Low T K Updates Run Ptr row src Id).
+ exact(storage_miss_keeps_outer_keys s t tx hp log buf outer rows n addr M Dir Count Low T K Query Updates Run Keys top row src Pt R Id Addr Width).
+ exact(storage_miss_extends_inner_history s t bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Count Low T K Updates Run Inner src top Addr ltac:(lia)).
- intros i Lt;destruct(Ct i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix & Sl)|[E|(r & Ir & Eq & Size)]].
+ left;exists off;split;[exact Ix|apply(Slots off a);[destruct Ix as[<-|[<-|[<-|[]]]];lia|exact Sl]].
+ right;left;exact E.
+ right;right;exists r;split;[right;exact Ir|auto].
Qed.
End Qdep.

Module Qb9D.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import Qajv Qbja QyA QcD QaI QaA Qat.
Import QAH Qa5F.
Lemma reached_value_publication_prefix {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached value_publication_tail s value_publication en /\mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(value_publication,en)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros M H Fit Run;unfold value_publication_tail in Run.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & [= <-] & Look & _ & Call & Continuation & Body & ->).
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(heap_alloc_return entry z (n2w 32) val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(heap_ptr_at s p)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(returning_sequence value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(returning_sequence value_publication _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(V:has_word b(strlit "v")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(mapped_preserved _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(store_above b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp (w2n hp)Mb V (N.le_refl _) Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|auto].
Qed.
Theorem value_write_jset_frame {F}(s t:state 64 F)hp row key ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "inner")(table_address row) ->has_word s(strlit "key")key ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin rv,reached value_publication_tail s(function_body guestFn_jset)en /\evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin /\mapped en /\has_word en(strlit "t")(table_address row) /\has_word en(strlit "key")key /\has_word en(strlit "value")hp /\
globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
memaddrs en=memaddrs s /\be en=be s /\forall x,w2n x<w2n hp ->memory en x=memory s x.
Proof.
intros M H Fit T K Run;destruct(reached_value_publication_prefix s t hp ret M H Fit Run)as(u & last & Site & Mu & Loc & G & Span & Dom & Byte & Old & Write & End).
destruct(reached_named_jset_run u last row hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Deep & Entry & Exit & Te & Ke & Ve & Body).
exists en,fin,rv;refine(conj(Qaa.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _ (conj _ _))))))))))).
- change(mapped(state_frame en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal (@globals 64 F)Entry)G).
- exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
- intros x B;change(memory(state_frame en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End Qb9D.

Module QcN8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QxA QbB3 QcjE QazT QaQQ QyI QzS.
Theorem journal_set_updates_key_regions {F}(s t:state 64 F)hp log outer key value n ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
retained_journal_keys s log(w2n n)hp outer ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n(heap_next hp(n2w(table_bytes outer)))<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\retained_journal_keys t log(w2n n+1)top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Al Low Space Count Past Updates Run.
set(next:=heap_next hp(n2w(table_bytes outer))).
destruct(typed_jset_writer_frame _ s s t hp log outer key _ ret Row M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & m & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
fold next in A,Grow,Names,Mem.
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:truncate_row en next outer)by exact(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,retained_inner_layout next outer top r /\truncate_row fin top r).
{ assert(Same:retained_inner_layout next outer top outer)by(unfold retained_inner_layout;repeat split;intros;auto;lia).
destruct Q as[Z|Res].
- exists outer;split;[exact Same|apply(raise_row_bound fin next top outer);[exact(proj2(empty_linked_set en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia]].
- destruct(resident_query_truncate_result en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Keep|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj Same(raise_row_bound fin next top outer Keep More)).
+ unfold heap_ptr_at in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);exact(conj(relocated_inner_layout fin next outer top ns ord Moved More)Moved). }
destruct After as(r & Line & Ready).
exists top,r;refine(conj _(conj Aq(conj _(conj(proj1 Line)(conj _ _)))));[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|fold next;lia|exact(truncate_row_frame fin t top r Frame Ready)|].
pose proof(jset_returns_typed_keys _ s s t hp log n ret outer M H Fit Space J Cap Count T Row Al Past Low Updates M(reached_root _ _)Run)as Keys;fold next in Keys.

apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top outer r (N.le_refl _) (proj1 Line));[reflexivity|intros k;exact(retained_inner_key next outer top r k Line)|exact Keys].
Qed.
End QcN8.

Module QcjF.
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
Import Qbp QaA QT Q0z QU QaE Qfw Qos QQ Qbn QJ Qac Qeu QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qar0 Qbad Qam6 QaDd Quw Qj1 QoH Qar Qht Qb0 Qaf Qfx QqN QY.
Import QyI QbrJ.
Import Qb9w QazT QbB2.
Theorem jset_returns_peer_keys {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=table_address target in
truncate_row s hp target ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->88<=w2n log ->ordered_journal_updates root start log ->mapped start ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
retained_journal_keys t log(w2n n+1)(heap_next hp(n2w(table_bytes target)))outer.
Proof.
intros tab TargetRow M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(TargetB:truncate_row b hp target)by exact(truncate_row_data s b hp target Mem Dom Byte TargetRow).
assert(Bsize:w2n bytes=table_bytes target)by exact(journal_lookup_key_width b hp target bytes TargetB Tb Read).
rewrite <-Bsize,n2w_w2n.
exact(published_keys_at_return root start z fin t publish_journal log(w2n n+1)(heap_next hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Next' Pub(eq_trans End Fz)Safe).
Qed.
End QcjF.

Module Qdeq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QxA QbB3 QcjE QazT QaQQ QyI QzS.
Import QcN8 QcjF Qv2 Qtd QaRH.
Theorem inner_jset_updates_all_keys {F}(s t:state 64 F)hp log outer key value n ret tx rows:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
aligned 3 hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
List.In outer rows ->(forall r,List.In r rows ->truncate_row s hp r) ->inner_key_history s tx log(w2n n)hp rows ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall top row,heap_ptr_at t top ->truncate_row t top row ->table_address row=table_address outer ->
inner_key_history t tx log(w2n n+1)top(row::keep_other_storage_rows row rows).
Proof.
intros a Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count I Ready Hist Updates Run top row Pt Rt Id.
destruct(Hist outer I)as(Order & Keys).
destruct(journal_set_updates_key_regions s t hp log outer key value n ret Row H Fit Bound J Cap Outside Query M T K V Al Low Space Count Keys Updates Run)
as(stop & target & P & A & Grow & Target & R & Done).
unfold heap_ptr_at in Pt,P;rewrite Pt in P;injection P as <-.
assert(Eq:target=row)by(exact(ready_instance_unique t top top target row(proj1 R)(proj1 Rt)ltac:(congruence)));subst target.
intros q [<-|Other];[split;[rewrite Id;exact Order|exact Done]|].
apply other_storage_rows in Other as(In & Diff);destruct(Hist q In)as(OldOrder & OldKeys);split;[exact OldOrder|].
pose proof(jset_returns_peer_keys _ s s t hp log n ret outer q Row M H Fit Space J Cap Count T (Ready q In) Al OldKeys Low Updates M(reached_root _ _)Run)as Peer.
apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)(heap_next hp(n2w(table_bytes outer)))top q q(N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(journal_key_region_grow _ q k top Reg);lia|exact Peer].
Qed.
End Qdeq.

Module QcN9.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QAH Qb9D Qdeq QcN8 QcjF QaRH.
Theorem value_write_updates_rollback_keys {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->88<=w2n log ->
has_word s(strlit "inner")(table_address src) ->has_word s(strlit "key")addr ->storage_query_at s hp src addr ->
ordered_journal_updates value_publication_tail s log ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
forall top row,heap_ptr_at t top ->truncate_row t top row ->table_address row=table_address src ->
retained_journal_keys t log(w2n n+1)top outer /\inner_key_history t tx log(w2n n+1)top(row::keep_other_storage_rows row rows).
Proof.
intros M Dir Ix Count Room Low T K Q (Sets & Dels) Run Outer Prior top row Pt Rt Id.
destruct Dir as(_ & _ & _ & _ & H & Fit & J & Cap & (R & L & Rows & _) & _).
destruct(value_write_jset_frame s t hp src addr ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *;pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Ready:forall r,truncate_row s hp r ->truncate_row en h r).
{ intros r Row;apply(raise_row_bound en hp h r);[apply(truncate_row_segments s en hp r Row Dom Byte)|lia].
intros b len x Seg Cell;apply Old;pose proof(row_segments_below s hp r b len Row Seg);unfold contained_word in Cell;lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Size;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall r,retained_journal_keys s log(w2n n)hp r ->retained_journal_keys en log(w2n n)h r).
{ intros r Past;apply(retained_keys_transport s en log(w2n n)(w2n n)hp h r r (N.le_refl _)eq_refl);[intros i off Lt Off;apply Record;[exact Lt|destruct Off;lia]|intros k Reg;apply(journal_key_region_grow hp r k h Reg);lia|exact Past]. }
assert(U:ordered_journal_updates(function_body guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(Rows src Ix)as(Src & _ & Log & _);assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(Qe:storage_query_at en h src addr).
{ destruct Q as[Z|(Alloc & F' & Sep)];[left|right].
- unfold root_known_empty,gas_cell in *;rewrite Old;[exact Z|].
pose proof(row_segments_below s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Sep]]. }
assert(P:heap_ptr_at fin top)by(change(heap_ptr_at(state_frame fin)top);rewrite <-Exit;exact Pt).
assert(Rf:truncate_row fin top row)by(exact(truncate_row_frame t fin top row(eq_sym Exit)Rt)).
assert(A:aligned 3 h)by(unfold h,heap_next;apply aligned_align).
destruct(Prior src Ix)as(_ & OldSrc).
destruct(journal_set_updates_key_regions en fin h log src addr hp n rv(Ready src Src) He ltac:(lia) ltac:(pose proof(w2n_lt hp);lia) Je C
(journal_before_linked_row s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia) N(Move src OldSrc)U Ev)as(stop & updated & Hs & _ & More & _).
unfold heap_ptr_at in Hs;rewrite P in Hs;injection Hs as <-.
change(retained_journal_keys(state_frame t)log(w2n n+1)top outer /\inner_key_history(state_frame t)tx log(w2n n+1)top(row::keep_other_storage_rows row rows));rewrite Exit;split.
- pose proof(jset_returns_peer_keys _ en en fin h log n rv src outer(Ready src Src)Me He ltac:(lia)ltac:(lia) Je C N Tab(Ready outer R) A(Move outer Outer)Low U Me(reached_root _ _)Ev)as Other.
apply(retained_keys_transport fin fin log(w2n n+1)(w2n n+1)(heap_next h(n2w(table_bytes src)))top outer outer (N.le_refl _)eq_refl);[reflexivity|intros k Reg;apply(journal_key_region_grow _ outer k top Reg);lia|exact Other].
- refine(inner_jset_updates_all_keys en fin h log src addr hp n rv tx rows(Ready src Src) He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) Je C
(journal_before_linked_row s hp log src Src Log)Qe Me Tab Key Val A Low ltac:(lia) N Ix _ _ U Ev top row P Rf Id).
Unshelve.
+ intros q I;exact(Ready q(proj1(Rows q I))).
+ intros q I;destruct(Prior q I)as(OldOrder & Keys);exact(conj OldOrder(Move q Keys)).
Qed.
End QcN9.

Module QcOa.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QAH Qb9D QauB.
Theorem value_write_journal_history {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->table_bytes src=32 ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->
has_word s(strlit "inner")(table_address src) ->has_word s(strlit "key")addr ->
ordered_journal_updates value_publication_tail s log ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers s log(w2n n)outer rows ->journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
retained_journal_pointers t log(w2n n+1)outer rows /\journal_targets t log(w2n n+1)(known_journal_table s tx(table_address outer)rows).
Proof.
intros M Dir Ix Width Count Low T K (Sets & Dels) Run Past Hist.
destruct Dir as(_ & _ & _ & _ & H & Fit & J & Cap & (R & L & _) & Owned).
destruct(value_write_jset_frame s t hp src addr ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *;pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n))by(rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(U:ordered_journal_updates(function_body guestFn_jset)en log)by(split;intros st At;[apply Sets|apply Dels];eapply reached_trans;eassumption).
destruct(returning_set_append_ready en fin rv Me ltac:(exists(n2w journal_capacity);split;[exact C|right;reflexivity])Ev)as(_ & m & Nm & Room).
change(FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord m))in Nm;rewrite N in Nm;injection Nm as <-.
assert(Keep:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell en(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Size;unfold gas_cell;apply Old;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- destruct(jset_before_publication_frame _ _ en fin h log (table_address src) rv Me He ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) Je C Tab (reached_root _ _) Ev)
as(z & last & next & len & Rz & E & Fr & _ & _ & _ & _ & _ & Names & _).
change(FLOOKUP(globals(state_frame t))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Exit;change(FLOOKUP(globals(state_frame fin))journal_key=Some(ValWord(n+n2w 1)%w));rewrite Fr.
apply(append_count_exact z last false rv n(path_code _ _ (proj1 Me) _ _ Rz));[rewrite Names,FLOOKUP_UPDATE;exact N|exact E].
- split;[exact Room|];split.
+ assert(Seg:forall b len a,instance_segments outer b len ->contained_word b len a ->memory en a=memory s a).
{ intros b len a S Cell;apply Old;pose proof(row_segments_below s hp outer _ _ R S);unfold contained_word in Cell;lia. }
assert(Pre:retained_journal_pointers en log(w2n n)outer rows)by(intros i Lt;rewrite !(Keep _) by lia;exact(Past i Lt)).
change(retained_journal_pointers(state_frame t)log(w2n n+1)outer rows);rewrite Exit.
exact(returning_jset_rollback_history en fin h log n(table_address src)addr rv outer rows Me He ltac:(lia)ltac:(lia)Je C N Tab Key
(raise_row_bound en hp h outer(truncate_row_segments s en hp outer R Dom Byte Seg)ltac:(lia))
(owned_terminal_segments s en hp outer _ _ R Dom Seg Owned) Pre Low U Ev).
+ set(A:=known_journal_table s tx(table_address outer)rows).
assert(Pre:journal_targets en log(w2n n)A)by(intros i Lt;destruct(Hist i Lt)as(a & k & v & Tab' & Key' & Saved & Allowed);exists a,k,v;rewrite !(Keep _) by lia;auto).
assert(Good:A(table_address src)h)by(right;right;exists src;auto).
destruct(returning_jset_journal_catalog en fin h log n (table_address src) rv A Me He ltac:(lia)ltac:(lia) Je C N Tab Good Pre Low U Ev)as(_ & _ & _ & _ & _ & _ & Done).
change(journal_targets(state_frame t)log(w2n n+1)A);rewrite Exit;exact Done.
Qed.
End QcOa.

Module QcOb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QsA Qjd.
Import QAH QyA QaNi.
Import QcNZ.
Import Qb9u QaRH.
Theorem value_write_updates_separated_registry {F}(s t:state 64 F)hp log outer inner pre post key ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->truncate_row s hp inner ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->apart_from(fun b n=>b=log /\n=journal_bytes)inner ->
apart_from(instance_segments outer)inner ->mapped s ->has_word s(strlit "inner")(table_address inner) ->has_word s(strlit "key")key ->
(root_known_empty s(table_address inner) \/resident_table_query(table_address inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)) ->
owned_terminal_table s(table_address outer)bits(registered_storage_table(List.app pre(inner::post))) ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists top updated,heap_ptr_at t top /\aligned 3 top /\w2n hp+32<=w2n top<=w2n heap_limit /\truncate_row t top outer /\
table_address updated=table_address inner /\table_bytes updated=table_bytes inner /\truncate_row t top updated /\
owned_terminal_table t(table_address outer)bits(registered_storage_table(List.app pre(updated::post))) /\indexed_inner_values t outer(List.app pre(updated::post)) /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)inner ->truncate_row t top peer /\apart_from(instance_segments peer)updated).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K Q Owned Run.
destruct(value_publication_prefix s t hp ret M H Fit Run)as(u & last & Mu & Loc & Gl & Span & Dom & Byte & Old & Write & End).
set(next:=heap_next hp(n2w 32))in *.
destruct(named_jset_run u last inner hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Words:forall r,reusable_instance_ready s hp r ->forall b len x,instance_segments r b len ->contained_word b len x ->memory en x=memory s x).
{ intros r(Base & W & Wide & Rep)b len x S Cell.
change(memory(state_frame en)x=memory s x);rewrite Entry;apply Old;pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S);unfold contained_word in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
assert(Names:globals en=globals s |+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal (@globals 64 F)Entry)Gl).
assert(Ri:truncate_row en next inner)by exact(raise_row_bound en hp next inner(truncate_row_segments s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:root_known_empty en(table_address inner) \/resident_table_query(table_address inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)).
{ destruct Q as[Z|Res].
- left;unfold root_known_empty,gas_cell in *;rewrite(Words inner(proj1 Inner)(table_address inner)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp inner (table_address inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc & Fit' & Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
pose proof(Words outer(proj1 Row))as Keep.
destruct(journal_updates_storage_registry en fin next log outer inner pre post key hp rv
(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row De Be Keep)ltac:(lia))Ri
ltac:(unfold heap_ptr_at;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Outside Inside Apart
ltac:(change(mapped(state_frame en));rewrite Entry;exact Mu) Te Ke Ve Qe(owned_terminal_segments s en hp outer _ _ Row De Keep Owned)Body)
as(top & updated & Pt & A & Grow & R & Id & Width & Done & O & I).
destruct(journal_linked_table_peers en fin next log inner key hp rv Ri
ltac:(unfold heap_ptr_at;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe
ltac:(change(mapped(state_frame en));rewrite Entry;exact Mu)Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & _ & Linked & Peers).
unfold heap_ptr_at in Hp,Pt;rewrite Pt in Hp;injection Hp as <-.
assert(Eq:target=updated)by exact(ready_instance_unique fin top top target updated(proj1 Linked)(proj1 Done)ltac:(congruence));subst target.
pose proof(eq_trans End Exit)as Frame.
exists top,updated;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|].
assert(Range:w2n hp+32<=w2n top<=w2n heap_limit)by lia;refine(conj A(conj Range(conj(truncate_row_frame fin t top outer Frame R)(conj Id(conj Width(conj(truncate_row_frame fin t top updated Frame Done)_)))))).
split;[change(owned_terminal_table(state_frame t)(table_address outer)bits(registered_storage_table(List.app pre(updated::post))));rewrite Frame;exact O|].
split;[change(indexed_inner_values(state_frame t)outer(List.app pre(updated::post)));rewrite Frame;exact I|].
intros peer Peer LogAway InnerAway.
destruct(Peers peer(raise_row_bound en hp next peer(truncate_row_segments s en hp peer Peer De Be(Words peer(proj1 Peer)))ltac:(lia))LogAway InnerAway)as(Preserved & ApartUpdated).
exact(conj(truncate_row_frame fin t top peer Frame Preserved)ApartUpdated).
Qed.
End QcOb.

Module Qcwj.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QcN9 QcOa QAH QcOb.
Theorem storage_value_rollback_directory {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->segment_apart tx 72 log journal_bytes ->
has_word s(strlit "inner")(table_address src) ->has_word s(strlit "key")addr ->storage_query_at s hp src addr ->
ordered_journal_updates value_publication_tail s log ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)rows(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Query Updates Run.
pose proof Dir as(Ts & Slot & Base & Al & H & Fit & J & Cap & SD & Owned).
pose proof SD as(Row & L & Rs & _);destruct(Rs src Ix)as(Src & (Width & _) & Log & Sep).
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
pose proof(row_segments_below s hp src _ _ Src(or_introl(conj eq_refl eq_refl)))as SH.
assert(Bd:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(journal_before_linked_row s hp log src Src Log)as Away.
destruct(value_write_journal_history s t tx hp log buf outer rows n src addr ret M Dir Ix Width Count Low T K Updates Run Ptr Targets)as(Nt & Room & Ptr' & Hist').
destruct(List.in_split _ _ Ix)as(pre & post & Split).
destruct(value_write_updates_separated_registry s t hp log outer src pre post addr ret Row Src H Fit Bd J Cap (journal_before_linked_row s hp log outer Row L)
Away Sep M T K Query ltac:(rewrite <-Split;exact Owned)Run)as(top & row & Pt & A & Grow & R & Id & W & Linked & Own & Index & Rest).
assert(Registry:=updated_inner_registry rows src row Ix Id ltac:(congruence)Width).
destruct(value_write_updates_rollback_keys s t tx hp log buf outer rows n src addr ret M Dir Ix Count Room Low T K Query Updates Run Keys Inner top row Pt Linked Id)as(EndOuter & EndInner).
pose proof(proj1(Inner src Ix))as Older.
pose proof(storage_value_keeps_older_region s t hp log src addr ret tx 72 Src H Fit Bd J Cap Away M T K Query Tlow ltac:(lia)Older Apart Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Slots:forall off tab,off+8<=72 ->leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab).
{ intros off tab Range(Access & Cell);split;[rewrite Dom;exact Access|].
unfold gas_cell;rewrite Keep;[exact Cell|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Stable:forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k [<-|[<-|[<-|[]]]];destruct journal_globals_fixed as[Jf Cf];[exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (value_publication_tail,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Jf) (value_publication_tail,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 Cf) (value_publication_tail,s)(proj1 M)eq_refl _ _ Run)]. }
refine(conj Nt(conj Room(conj _ _))).
- exists top,outer,(row::keep_other_storage_rows row rows);refine(conj Registry(conj _(conj eq_refl(conj _(conj _(conj EndOuter EndInner))))));[lia| |].
+ refine(conj _(conj (Slots 32 _ ltac:(lia)Slot)(conj _(conj A(conj Pt(conj _(conj _(conj _(conj _ _))))))))).
* rewrite Stable by(cbn;tauto);exact Ts.
* lia.
* lia.
* rewrite Stable by(cbn;tauto);exact J.
* rewrite Stable by(cbn;tauto);exact Cap.
* exact(storage_directory_hit s t hp top log buf outer rows src row SD Ix Id ltac:(congruence) R Linked Rest).
* rewrite Split;eapply owned_terminal_mono;[intros v Prev;exact(registered_storage_rebase pre src post row v ltac:(congruence)Prev)|exact Own].
+ eapply retained_journal_rebase;[exact Ptr'|reflexivity|intros v Prev;exact(proj2(Registry v)Prev)].
- intros i Lt;destruct(Hist' i Lt)as(a & k & v & Tab & Key & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key(conj Saved _))).
destruct Cases as[(off & Ix' & Sl)|[E|Rest']];[left|right;left;exact E|right;right;exact Rest'].
exists off;split;[exact Ix'|apply(Slots off a);[destruct Ix' as[<-|[<-|[<-|[]]]];lia|exact Sl]].
Qed.
End Qcwj.

Module Qbyt.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import Qdep Qcwj Qxh QAH.
Theorem storage_selection_miss_history {F}(s t:state 64 F)bs tx hp log buf outer rows msg fence first owns n addr key ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->transaction_storage_directory s tx hp log buf outer rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->segment_apart tx 72 log journal_bytes ->w2n buf+128<=w2n hp ->
has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")addr ->storage_query_at s hp outer addr ->
has_word s(strlit "key")key ->eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
ordered_journal_updates storage_selection_and_write s log ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord((n+n2w 1)+n2w 1)%w) /\w2n n+2<=journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)(fresh::rows)(w2n n+2) /\
journal_targets t log(w2n n+2)(known_journal_table t tx(table_address outer)(fresh::rows)).
Proof.
intros M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query Value Guard Updates Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Rsel:reached storage_selection_and_write s storage_selection s)by(eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Rtail:reached storage_selection_and_write s value_publication_tail u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(Rmiss:reached storage_selection_and_write s storage_write_miss s).
{ pose proof(branch_run storage_selection_guard storage_write_miss (Assign Local(strlit "inner")(RField 1(Var Local(strlit "m")))) s (n2w 1) Guard)as Step.
exact(reached_child _ _ _ _ _ _ Rsel Step). }
assert(Sub:forall q st,reached storage_selection_and_write s q st ->ordered_journal_updates q st log).
{ destruct Updates as(Sets & Dels);intros q st Site;split;intros x At;[apply Sets|apply Dels];eapply reached_trans;eassumption. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(storage_miss_rollback_directory s u bs tx hp log buf outer rows msg fence first owns n addr M RunTables Dir Targets Ptr Keys Inner Count Low Tlow Older Apart Lbuf T K Query (Sub _ _ Rmiss) Sel)
as(fresh & FId & Width & Name & Nu & Room & (mid & row & srcs & Reg & Grow & Id & Du & Pu & Ku & Iu) & Hu).
assert(Fresh:registered_storage_table srcs hp)by(apply(Reg hp);exists fresh;split;[left;reflexivity|auto]).
destruct Fresh as(src & Ix & Addr & Size).
pose proof Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[outer]).
{ split;[intros r [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log outer R L))|intros r q [<-|[]][<-|[]];congruence]. }
destruct(register_storage_miss_peers s u hp log outer rows addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(_ & _ & created & Created & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _ & _ & _ & _ & Loc & _).
assert(Next:w2n(n+n2w 1)%w=w2n n+1).
{ unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;apply N.mod_small;change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Actual:journal_targets u log(w2n n+1)(known_journal_table u tx(table_address row)srcs)).
{ intros i Lt;destruct(Hu i Lt)as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj2(Reg a)C)]. }
rewrite <-Next in Actual,Pu,Ku,Iu.
destruct(storage_value_rollback_directory u t tx mid log buf row srcs (n+n2w 1)%w src key ret (mapped_preserved _ _ _ _ Sel M)Du Ix Actual Pu Ku Iu Nu Low Tlow Apart
ltac:(rewrite Addr;exact Name)ltac:(unfold has_word;rewrite Loc by discriminate;exact Value)ltac:(left;rewrite Addr,<-Created;exact Empty) (Sub _ _ Rtail)Tail)
as(Nt & Room2 & (stop & out & last & Reg' & More & Id' & D' & P' & K' & I') & Hist).
exists fresh;refine(conj FId(conj Width(conj Nt(conj _(conj _ _)))));[lia| |].
- exists stop,out,last;refine(conj _(conj _(conj (eq_trans Id' Id)(conj D'(conj _ (conj _ _))))));[intros a;specialize(Reg a);specialize(Reg' a);tauto|lia| | |];replace(w2n n+2)with(w2n(n+n2w 1)%w+1)by lia;assumption.
- intros i Lt;destruct(Hist i ltac:(lia))as(a & k & v & Tab & Key' & Saved & Cases);exists a,k,v;refine(conj Tab(conj Key'(conj Saved _))).
rewrite <-Id;destruct Cases as[C|[C|C]];[left;exact C|right;left;exact C|right;right;exact(proj1(Reg a)C)].
Qed.
End Qbyt.

Module Qbhw.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QcN9 QcOa QAH QcOb.
Import QbQ Qcwj Qxh.
Theorem storage_selection_hit_history {F}(s t:state 64 F)tx hp log buf outer rows n src addr ret:
mapped s ->transaction_storage_directory s tx hp log buf outer rows ->List.In src rows ->
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log(w2n n)outer rows ->retained_journal_keys s log(w2n n)hp outer ->inner_key_history s tx log(w2n n)hp rows ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->88<=w2n log ->88<=w2n tx ->segment_apart tx 72 log journal_bytes ->
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address src)]) ->has_word s(strlit "key")addr ->storage_query_at s hp src addr ->
ordered_journal_updates storage_selection_and_write s log ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\
full_journal_directory t tx hp log buf(table_address outer)rows(w2n n+1) /\
journal_targets t log(w2n n+1)(known_journal_table t tx(table_address outer)rows).
Proof.
intros M Dir Ix Targets Ptr Keys Inner Count Low Tlow Apart Pair Key Q (Sets & Dels) Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(At:reached storage_selection_and_write s value_publication_tail u)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Sel]).
assert(U:ordered_journal_updates value_publication_tail u log)by(split;intros x R;[apply Sets|apply Dels];eapply reached_trans;eassumption).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address src))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address src))s)in *.
assert(T:has_word u(strlit "inner")(table_address src))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:has_word u(strlit "key")addr)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
exact(storage_value_rollback_directory u t tx hp log buf outer rows n src addr ret M (transaction_directory_same_frame s u _ _ _ _ _ _ eq_refl Dir) Ix Targets Ptr Keys Inner Count Low Tlow Apart T K Q U Tail).
Qed.
End Qbhw.

Module QE2.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QpZ Qbyt Qbhw Qxh Qays QaFD QaPP.
Lemma runtime_tables_frame {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Frame Runtime;pose proof Runtime as(h & _ & _ & _ & H & A & Fit & _).
assert(G:globals t=globals s)by exact(f_equal (@globals 64 F)Frame).
apply(reserved_tables_across_older_frame s t bs tx msg fence first h h owns Runtime H);[unfold heap_ptr_at;rewrite G;exact H|exact A|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact(f_equal (@memaddrs 64 F)Frame)|exact(f_equal (@be 64 F)Frame)|intros x _;rewrite(f_equal (@memory 64 F)Frame:memory t=memory s);reflexivity].
Qed.
End QE2.

Module Qcwk.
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
Import QU Qba QaE QaE1 QaDJ Qos Quw QaL QQ QJ Qac QN QaT Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qbp QaA QT Q0z QU QaE Qfw Qos QQ Qbn QJ Qac Qeu QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbad Qam6 QaDd Quw Qj1 QoH Qar Qht Qb0 Qaf Qfx QqN QY.
Import QyI.

Import Qar0 QbrJ.
Import Qag QBA QbbV Qbae Qa5G QiL.
Lemma typed_delete_increment_frame {F} root(start s t:state 64 F)hp log n outer x y ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")(table_address outer) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start delete_after_guard s ->evaluate(delete_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
set(tab:=table_address outer) in *.
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(deleted_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
assert(Bsize:w2n bytes=table_bytes outer)by exact(journal_lookup_key_width s hp outer bytes Row T Read).
exists z,fin;cbn zeta;rewrite <-Bsize,n2w_w2n;split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.


Lemma typed_jdel_publication {F} root(start s t:state 64 F)hp log outer ret:
truncate_row s hp outer ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->reached root start (function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists z fin n,let next:=heap_next hp(n2w(table_bytes outer))in reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\journal_write_frame s z hp next log /\
forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros Row M H Fit Bound J Cap T At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(early_delete_exit_state root start b last ret Next Body)as[Early|(Visit & Work)].
{ left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
set(tab:=table_address outer) in *.
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(D0 & _ & B0 & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem D0 B0 Row)).
destruct(typed_delete_increment_frame root start b last hp log n outer (Word x)(Word y) ret Rb Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb Old V Tail)
as(z & fin & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,n;cbn zeta;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qcwk.

Module Qder.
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
Import Qbp QaA QT Q0z QU QaE Qfw Qos QQ Qbn QJ Qac Qeu QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qar0 Qbad Qam6 QaDd Quw Qj1 QoH Qar Qht Qb0 Qaf Qfx QqN QY.
Import QyI QbrJ.
Import Qb9w QazT QbB2.
Import Qcwk Qbae QbbV QBA Qa5G QiL Qag.
Theorem jdel_returns_typed_keys {F} root(start s t:state 64 F)hp log n ret target outer:
let tab:=table_address target in
truncate_row s hp target ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->88<=w2n log ->ordered_journal_updates root start log ->mapped start ->reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity /\retained_journal_keys t log(w2n n+1)(heap_next hp(n2w(table_bytes target)))outer).
Proof.
intros tab Target M H Fit Bound J Cap Count T Row Al Past Low Updates Mstart At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(early_delete_exit_state root start b last ret Next Body)as[Early|(Visit & Work)].
{ left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Early;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl. }
right;destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last true publish_delete hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & Read & Next' & Pub & Fz & Range & Heap & Safe).
assert(Rt:truncate_row b hp target)by exact(truncate_row_data s b hp target Mem Dom Byte Target).
assert(Bsize:w2n bytes=table_bytes target)by exact(journal_lookup_key_width b hp target bytes Rt Tb Read).
split.
- destruct(typed_delete_increment_frame root start b last hp log n target (Word x)(Word y)ret Rt Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count) Room ltac:(pose proof(w2n_lt hp);lia) Tb Old V Tail)
as(z' & fin' & Seen & Pub' & Last & Cl' & Az & Sp & Names & _).
rewrite(f_equal (@globals 64 F)(eq_trans End Last):globals t=globals fin').
apply(append_count_exact z' fin' true ret n(path_code _ _ (proj1 Mstart) _ _ Seen));[|exact Pub'].
unfold journal_key;rewrite Names,FLOOKUP_UPDATE,G;exact Count.
- split;[exact Room|]. rewrite <-Bsize,n2w_w2n.
exact(published_keys_at_return root start z fin t publish_delete log(w2n n+1)(heap_next hp bytes)outer ret Mstart Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Next' Pub(eq_trans End Fz)Safe).
Qed.
End Qder.

Module Qdes.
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
Import QU Qba QaE QaE1 QaDJ Qos Quw QaL QQ QJ Qac QN QaT Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qbp QaA QT Q0z QU QaE Qfw Qos QQ Qbn QJ Qac Qeu QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbad Qam6 QaDd Quw Qj1 QoH Qar Qht Qb0 Qaf Qfx QqN QY.
Import QyI.

Import Qar0 QbrJ.
Import Qag QBA QbbV Qbae Qa5G QiL.
Import Qcwk ProtectedGlobal.
Theorem jdel_heap_frontier {F}(s t:state 64 F)hp log outer ret:
truncate_row s hp outer ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/heap_ptr_at t(heap_next hp(n2w(table_bytes outer))).
Proof.
intros Row M H Fit Bound J Cap T Run.
destruct(typed_jdel_publication _ s s t hp log outer ret Row M H Fit Bound J Cap T (reached_root _ _)Run)
as[Same|(z & last & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L)];[left;exact Same|right].
set(k:=strlit "heap_ptr").
assert(Q:globals_check k(routine_keeps_global k 16)publish_delete=true)by(vm_compute;reflexivity).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 F)Frame:globals t=globals last).
change(FLOOKUP(globals last)k=Some(ValWord(heap_next hp(n2w(table_bytes outer))))).
rewrite(globals_check_sound k _ (@routine_keeps_global_sound F k 16) _ Q z last _ (path_code _ _ (proj1 M)_ _ Site) Pub),G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qdes.

Module QaCd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU QZ QaE Qfw Qbae QBA QQ Qab Qg6 Qac Qag Qaf QJ Qhq Qbx Qfx QxI QaH QN Qad Qao Qae.

Open Scope N_scope.

Local Definition delete_call:prog 64:=panLang.Call(Some(None,None))(strlit "htab_del")
[Var Local(strlit "t");Var Local(strlit "key")].
Local Example delete_publication_shape:
publish_delete=Seq journal_increment(Seq delete_call(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Example delete_decl:
exists proto,FLOOKUP guest_table(strlit "htab_del")=
Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,proto)).
Proof. eexists;vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma increment_journal_state {F}(s t:state 64 F):
evaluate(journal_increment,s)=(None,t) ->
exists v,t=set_global(strlit "journal_n")v s.
Proof.
unfold journal_increment;intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[x|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as <-;exists x;reflexivity.
Qed.

Import Qby.
Theorem runtime_jdel_prepares_table_delete_frame_named {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en last value,
reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a) /\
exists hp next,heap_ptr_at s hp /\heap_ptr_at en next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
FLOOKUP(globals en)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
FLOOKUP(globals en)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(jdel_publication_layout root start s t hp log ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) Log Cap Visit Run)
as[Early|(z & finish & next & Here & Pub & Exit & Al & Span & Names & Domain & Byte & Frame & Locals)].
- left;exact Early.
- right;rewrite delete_publication_shape in Here,Pub.
destruct(returning_sequence journal_increment (Seq delete_call(panLang.Return(Const(n2w 0))))
z finish ret eq_refl Pub)as(u & Inc & Tail).
pose proof(reached_child _ _ _ _ _ _ Here(seq_right_run _ _ _ _ Inc))as AtSeq.
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_left_run _ _ _))as AtCall.
destruct(returning_sequence delete_call (panLang.Return(Const(n2w 0)))u finish ret eq_refl Tail)
as(after & Call & End).
destruct(increment_journal_state z u Inc)as(count & ->).
set(u:=set_global(strlit "journal_n")count z)in *.
assert(NamesU:globals u=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count)).
{ change(globals z |+(strlit "journal_n",count)=
(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",count));now rewrite Names. }
assert(Stop:heap_ptr_at u next).
{ unfold heap_ptr_at;rewrite NamesU,!FLOOKUP_UPDATE;reflexivity. }
assert(In:R u).
{ refine(runtime_tables_across_journal s u bs pl rows n bo arr tx log builder msg fence first hp next
Tables Ptr Stop Al Span Before After _ _ Domain Byte _).
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- rewrite NamesU,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
destruct(returning_local_call u after None(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]Call)
as(body & ls & rt & value & last & Entry & Body & Return & _).
pose proof Entry as(vs & Args & Look & Clock).
assert(ArgsExact:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(Locals _ (or_introl eq_refl)),(Locals _ (or_intror(or_introl eq_refl))),Tab,Key in Args.
now injection Args. }
subst vs;destruct delete_decl as(proto & Decl).
pose proof(path_code _ _ (proj1 Map) _ _ AtCall)as Code.
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code Decl Look)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(At:reached root start(function_body guestFn_htab_del)en)
by exact(reached_child _ _ _ _ _ _ AtCall(called_run _ _ _ _ _ _ _ Entry)).
assert(Inputs:has_word en(strlit "t")tab /\has_word en(strlit "key")key).
{ unfold lookup_code in Look;rewrite Code,Decl in Look.
lazymatch type of Look with context[if ?guard then _ else _]=>destruct guard in Look end;
[injection Look as <- <-;split;reflexivity|discriminate Look]. }
pose proof(runtime_msg_state_frame u en bs pl rows n bo arr tx log builder msg fence first eq_refl In)as Live.
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
exists en,last,value;split;[exact At|split;[exact Body|]].
split;[exact(eq_trans Exit(eq_trans(direct_return_frame _ _ _ _ End)Return))|].
split;[exact Live|split;[exact(proj1 Inputs)|split;[exact(proj2 Inputs)|split]]].
+ intros off Fit;unfold gas_cell;change(memory z(tx+n2w off)%w=memory s(tx+n2w off)%w).
apply Frame.
* left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ split.
* intros a High;change(memory z a=memory s a);apply Frame;[right|];lia.
* exists hp,next;split;[exact Ptr|split;[exact Stop|split;[exact Al|split;[exact Span|]]]].
split;[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"));now rewrite NamesU,!FLOOKUP_UPDATE|].
split;[change(FLOOKUP(globals u)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false));now rewrite NamesU,!FLOOKUP_UPDATE|].
exact(conj Domain(conj Byte Frame)).
Qed.
Theorem runtime_jdel_prepares_table_delete_frame {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en last value,
reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a) /\
exists hp next,heap_ptr_at s hp /\heap_ptr_at en next /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") /\
memaddrs en=memaddrs s /\be en=be s /\journal_write_frame s en hp next log.
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(runtime_jdel_prepares_table_delete_frame_named root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en & last & value & At & Body & End & Live & Table & Operand & Fields & Keep & hp & top & Ptr & Stop & Al & Span & Bs & Ts & _ & _ & Dom & Byte & Frame)].
- now left.
- right;exists en,last,value;split;[exact At|split;[exact Body|split;[exact End|split;[exact Live|split;[exact Table|split;[exact Operand|split;[exact Fields|split;[exact Keep|]]]]]]]].
exists hp,top;exact(conj Ptr(conj Stop(conj Al(conj Span(conj Bs(conj Ts(conj Dom(conj Byte Frame)))))))).
Qed.

Theorem runtime_jdel_prepares_table_delete {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key ret:
let R:=fun z=>runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists en last value,
reached root start(function_body guestFn_htab_del)en /\
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return value),last) /\
state_frame t=state_frame last /\ R en /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\
(forall off,off+8<=72 ->gas_cell en tx off=gas_cell s tx off) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Visit Run.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log
builder msg fence first tab key ret Map Tables Before After Log Cap Tab Key Visit Run)
as[Early|(en & last & value & At & Eval & End & Live & Table & Operand & Fields & Keep & _)].
- left;exact Early.
- right;exists en,last,value;repeat first[assumption|split].
Qed.
End QaCd.

Module Qb9E.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QaCd QiX Qag.
Theorem journal_remove_registered_table {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first outer prior key ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->
(forall hp,heap_ptr_at s hp ->truncate_row s hp outer) ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\truncate_row t top outer /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior.
Proof.
intros bits Tables Lo Hi J Cap Away M T K Row Owned Run.
destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ key ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Frame & _ & Te & Ke & _ & _ & hp & top & H & Ptr & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;destruct Tables as(hp & xs & ys & zs & H & A & Fit & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);specialize(Row hp H).
pose proof(truncate_row_data s t hp outer Same D B Row)as R.
pose proof(owned_terminal_segments s t hp outer bits _ Row D ltac:(intros;rewrite Same;reflexivity)Owned)as V.
exists hp;split;[unfold heap_ptr_at;rewrite Names;exact H|exact(conj A(conj Fit(conj R(conj V(indexed_values_of_terminals t hp outer prior R V))))) ].
- specialize(Row hp H).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(remove_registered_table en fin top outer prior rv (raise_row_bound en hp top outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow))
(owned_terminal_segments s en hp outer _ _ Row Dom Old Owned)(proj1 Me)Te Del)as(R & V & Index).
assert(P:heap_ptr_at fin top)by(unfold heap_ptr_at;rewrite(QiX.delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;tauto)(proj1 Me)Del);exact Ptr).
exists top;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact P|].
refine(conj A(conj(proj2 Grow)(conj(truncate_row_frame fin t top outer Frame R)_))).
change(owned_terminal_table(state_frame t)(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values(state_frame t)outer prior);rewrite Frame;exact(conj V Index).
Qed.
End Qb9E.

Module Qcwl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QaCd QiX Qag.
Import Qb9E Qtd Qh4.
Theorem journal_delete_storage_directory {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
heap_ptr_at s hp ->storage_directory s hp log key outer prior ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\storage_directory t top log key outer prior /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior.
Proof.
intros bits Tables Lo Hi J Cap M T K H Dir Owned Run;pose proof Dir as(R & JL & Old & Pair).
destruct(journal_remove_registered_table s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap
(journal_before_linked_row s hp log outer R JL) M T K ltac:(intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact R)Owned Run)
as(top & Pt & Al & Fit & Row & Own & Index).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Finish:w2n hp<=w2n top ->
(forall r,List.In r prior ->truncate_row t top r) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\storage_directory t top log key outer prior /\
owned_terminal_table t(table_address outer)bits(registered_storage_table prior) /\indexed_inner_values t outer prior).
{ intros Grow Frame;exists top;refine(conj Pt(conj Al(conj(conj Grow Fit)(conj _(conj Own Index))))).
refine(conj Row(conj JL(conj _ Pair)));intros r In;exact(conj(Frame r In)(proj2(Old r In))). }
destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;unfold heap_ptr_at in Pt,H;rewrite Names,H in Pt;injection Pt as <-.
apply Finish;[lia|intros r In;exact(truncate_row_data s t hp r Same D B(proj1(Old r In)))].
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Same:heap_ptr_at t next)by(change(heap_ptr_at(state_frame t)next);rewrite Exit;change(heap_ptr_at fin next);unfold heap_ptr_at;rewrite(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;tauto)(proj1 Me)Del);exact Pn).
unfold heap_ptr_at in Same,Pt;rewrite Pt in Same;injection Same as <-.
assert(Prefix:forall r,truncate_row s hp r ->w2n log+journal_bytes<=w2n(table_address r) ->truncate_row en top r).
{ intros r Before Low;apply(raise_row_bound en hp top r);[|lia];apply(truncate_row_segments s en hp r Before Dom Byte).
intros b len x Seg Cell;pose proof(row_segments_below s hp r b len Before Seg).
pose proof(journal_before_linked_row s hp log r Before Low log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer top rv(proj1(Prefix outer R JL))(proj1 Me)Te Del)as Writes.
destruct(evaluate_invariants _ _ _ _ Del)as(Df & _ & Bf & _).
apply Finish;[lia|intros r In];destruct(Old r In)as(Q & _ & L & Sep).
apply(truncate_row_frame fin t top r Exit);apply(truncate_row_segments en fin top r(Prefix r Q L)Df Bf).
intros b len x Seg Cell;apply Writes;intros(c & k & Cs & Start & End).
specialize(Sep c k b len Cs Seg);unfold contained_word in Cell;unfold segment_apart in Sep;lia.
Qed.
End Qcwl.

Module Qdet.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QaCd QiX Qag.
Import Qb9E Qtd Qh4.
Import QaAL Qcwl Qri Qqg QfL Qah.
Theorem journal_delete_transaction_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
transaction_storage_directory s tx hp log key outer prior ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
forall x,contained_word tx 72 x ->memory t x=memory s x.
Proof.
intros Tables Lo Hi Order M T K (Ts & (Valid & Slot) & Base & Align & H & Fit & J & Cap & Dir & Owned) Run.
intros x [Lower UpperWord].
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(row_segments_below s hp outer(table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:truncate_row en next outer).
{ apply(raise_row_bound en hp next outer);[|lia];apply(truncate_row_segments s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(row_segments_below s hp outer b len R Seg).
pose proof(journal_before_linked_row s hp log outer R JL log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(state_frame t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(earlier_region_apart s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold segment_apart in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia].
Qed.
End Qdet.

Module QMw.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qcr QY QT QU Qay Qaj QbX Qbc QcM Qbn Qaf Qan QJ Qac QgH QN Q2e Qao.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition clear_tail:=match clear_storage with Dec _ _ _ p=>p|_=>panLang.Skip end.
Local Example clear_outer_shape:
clear_storage=Dec(strlit "outer")One(gas_load(strlit "ts")32)clear_tail.
Proof. reflexivity. Qed.

Local Definition delete_entry(p:prog 64):bool:=
match p with DecCall k _ f [Var Local tab;Var Local key] (Seq (If (Cmp asm.Equal _ _) (panLang.Return _) panLang.Skip) (Seq (If (Cmp asm.NotLower _ _) _ _) _))=>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")&&
bool_decide(tab=strlit "t")&&bool_decide(key=strlit "key")
|_=>false end.
Local Definition is_delete f:=bool_decide(f=strlit "jdel").
Local Definition clear_del_args:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Local Definition clear_del_operands(xs:list(exp 64)):bool:=
match xs with [Var Local tab;Var Local key]=>
bool_decide(tab=strlit "outer")&&bool_decide(key=strlit "addr")
|_=>false end.
Definition delete_site(p:prog 64):bool:=
match p with panLang.Call _ f _|DecCall _ _ f _ _=>is_delete f|_=>false end.
Local Definition wrong_clear_delete(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_delete f&&negb(clear_del_operands xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000 [](QcM.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Definition delete_parent(p:prog 64):bool:=
match p with Seq a b=>delete_site a&&negb(delete_site b)|_=>false end.

Local Example delete_parent_checked:
forallb(declaration_origin delete_site(fun _=>false))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent delete_site delete_parent)(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent delete_site delete_parent)(fun _=>true)clear_tail=true /\
delete_site clear_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma reached_clear_delete_parent {F}(en s:state 64 F)site:
code en=guest_table ->reached clear_tail en site s ->delete_site site=true ->
exists p,reached clear_tail en p s /\delete_parent p=true.
Proof.
intros Code Visit Mark.
destruct delete_parent_checked as(Decl & Parents & Root & Off).
destruct(reached_incoming delete_site delete_parent (fun _=>false) Decl Parents
clear_tail en s site Code Root Off Visit Mark)
as(p & u & Path & Edge & [Good|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[delete_parent]in Good;apply andb_true_iff in Good as(Left & Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold delete_parent;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Local Example storage_clear_delete_checked:
forallb(declaration_origin delete_entry is_delete)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent delete_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent delete_entry(fun _=>false))(fun _=>true)clear_storage=true /\
delete_entry clear_storage=false /\delete_entry journal_del=true /\
forallb(excluded_entry wrong_clear_delete clear_callee)(functions guestAst)=true /\
excludes_site wrong_clear_delete clear_callee clear_storage=true /\
forallb(excluded_entry delete_parent clear_callee)(functions guestAst)=true /\
scoped_slot(strlit "outer")delete_parent clear_callee clear_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_del_decl:
FLOOKUP guest_table(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma clear_del_operands_checked xs:clear_del_operands xs=true ->xs=clear_del_args.
Proof.
unfold clear_del_operands;intro Good;solve_mark_match Good;apply andb_true_iff in Good as[Tab Key].
apply bool_decide_spec in Tab,Key;subst;reflexivity.
Qed.

Theorem clear_storage_delete_operands {F}(en s:state 64 F)tx:
code en=guest_table ->reached clear_storage en journal_del s ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs en(tx+n2w 32)%w /\gas_cell en tx 32=Word tab /\
has_word s(strlit "t")tab /\has_word s(strlit "key")key.
Proof.
intros Code Visit Tx.
destruct storage_clear_delete_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe & NoOther & Pres).
destruct(reached_incoming delete_entry (fun _=>false) is_delete Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(excluded_reach wrong_clear_delete clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=clear_del_args).
{ apply clear_del_operands_checked;destruct site;cbn[calls_here]in Called;try contradiction;
destruct Called as[-> ->];change(negb(clear_del_operands args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args.
assert(Site:delete_site site=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
pose proof(path_code _ _ Code _ _ Path)as Cs.
rewrite clear_outer_shape in Path.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Within)];[rewrite <-Bad in Site;discriminate Site|].
inversion Edge;subst.
match goal with Read:eval en(gas_load(strlit "ts")32)=Some ?v|-_ =>
destruct(table_field_loaded en(strlit "ts")32 v Read)as(holder & tab & G & Access & Cell & ->)
end.
rewrite Tx in G;injection G as <-.
destruct(reached_clear_delete_parent (set_var(strlit "outer")(ValWord tab)en)caller site Code Within Site)
as(parent_site & ReachedParent & Parent).
pose proof(scoped_slot_sound (strlit "outer")delete_parent clear_callee NoOther clear_tail Pres
(set_var(strlit "outer")(ValWord tab)en)caller parent_site Code ReachedParent Parent)as Stable.
assert(Outer:has_word caller(strlit "outer")tab).
{ unfold has_word;rewrite Stable;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Outer in Args.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[key|]in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Lookup;rewrite Cs,journal_del_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst;inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(shaped_one key(eq_sym B))as(k & ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.

Theorem clear_storage_delete_reached_caller {F}(en s:state 64 F):
code en=guest_table ->reached clear_storage en journal_del s ->
exists site caller,reached clear_storage en site caller /\delete_site site=true /\
state_frame s=state_frame caller.
Proof.
intros Code Visit.
destruct storage_clear_delete_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming delete_entry (fun _=>false) is_delete Decl Parents
clear_storage en s journal_del Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f;exists site,caller;split;[exact Path|split].
- destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->];reflexivity.
- rewrite Eq;reflexivity.
Qed.
End QMw.

Module Qb9F.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq.
Import Qakk Qht Qd1 QAy Qg2 QaN Qab.
Import QaCd QiX Qag.
Import Qb9E Qtd Qh4.
Import QaAL Qcwl Qri Qqg QfL Qah.
Theorem journal_delete_transaction_directory {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
transaction_storage_directory s tx hp log key outer prior ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,w2n hp<=w2n top /\transaction_storage_directory t tx top log key outer prior /\indexed_inner_values t outer prior.
Proof.
intros Tables Lo Hi Order M T K (Ts & (Valid & Slot) & Base & Align & H & Fit & J & Cap & Dir & Owned) Run.
destruct(journal_delete_storage_directory s t bs pl rows n bo arr tx log builder msg fence first hp outer prior key addr ret
Tables Lo Hi J Cap M T K H Dir Owned Run)as(top & Pt & Al & Size & Done & Own & Index).
pose proof(proj1 Dir)as R;pose proof(proj1(proj2 Dir))as JL.
pose proof(row_segments_below s hp outer(table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite frame_slot_offset by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:truncate_row en next outer).
{ apply(raise_row_bound en hp next outer);[|lia];apply(truncate_row_segments s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(row_segments_below s hp outer b len R Seg).
pose proof(journal_before_linked_row s hp log outer R JL log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(state_frame t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(earlier_region_apart s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold segment_apart in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(SlotT:leaf_table_slot t tx 32(table_address outer)).
{ split;[rewrite Dom;exact Valid|unfold gas_cell in *;change(memory t x=panSem.Word(table_address outer));rewrite Word;exact Slot]. }
destruct journal_globals_fixed as(Jf & Cf).
exists top;refine(conj(proj1 Size)(conj _ Index)).
refine(conj _(conj SlotT(conj _(conj Al(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done Own))))))))).
- rewrite(run_keeps_key _ _ (proj1 message_transaction_pointer)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
- lia.
- rewrite(run_keeps_key _ _ (proj2 Jf)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact J.
- rewrite(run_keeps_key _ _ (proj2 Cf)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Cap.
Qed.
Import QMw.
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
End Qb9F.

Module Qb1K.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QpZ Qbyt Qbhw Qxh Qays QaFD.
Import QaN Q7W QL1 QE2 QaPP Qcg QG.
Theorem framed_storage_journal_history {F}(s t:state 64 F)tx hp top log outer rows count:
w2n tx+72<=dimword 64 ->w2n log+journal_bytes<=dimword 64 ->count<=journal_capacity ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->preserves_rollback_records s t tx log ->
journal_targets s log count(known_journal_table s tx(table_address outer)rows) ->
retained_journal_pointers s log count outer rows ->retained_journal_keys s log count hp outer ->inner_key_history s tx log count hp rows ->
journal_targets t log count(known_journal_table t tx(table_address outer)rows) /\
retained_journal_pointers t log count outer rows /\retained_journal_keys t log count top outer /\inner_key_history t tx log count top rows.
Proof.
intros Room Fit Cap Grow Domain Frame Hist Ptr Keys Inner.
assert(Word:forall i off,w2n i<count ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
unfold gas_cell;apply Frame;right;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Move:forall r,retained_inner_layout hp r top r)by(intro r;split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]).
split.
- intros i Lt;destruct(Hist i Lt)as(tab & key & old & T & K & V & Cases).
exists tab,key,old;rewrite !(Word _) by lia;refine(conj T(conj K(conj V _))).
destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|].
exact(restored_tx_slot s t tx log off tab Room ltac:(destruct Ix as[<-|[<-|[<-|[]]]];lia) Domain Frame Slot).
- split;[intros i Lt;rewrite !(Word _) by lia;exact(Ptr i Lt)|split].
+ apply(retained_keys_transport s t log count count hp top outer outer(N.le_refl _)eq_refl);[|intro key;exact(retained_inner_key hp outer top outer key (Move outer))|exact Keys].
intros i off Lt [->| ->];apply Word;lia.
+ refine(surviving_inner_key_history s t tx log count count hp top rows rows(N.le_refl _)Cap Fit Frame Inner _).
intros r I;exists r;auto.
Qed.
End Qb1K.

Module QbPL.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QpZ Qbyt Qbhw Qxh Qays QaFD.
Import QaN Q7W QL1 QE2 QaPP Qcg QG.
Import Qder Qdes Qdet Qb9F QaZc Qag Qb1K.
Theorem journal_delete_rollback_directory {F}(s t:state 64 F)bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret count:
runtime_message_tables s bs pl blockrows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n(table_address outer) ->mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")addr ->
transaction_storage_directory s tx hp log key outer rows ->FLOOKUP(globals s)journal_key=Some(ValWord count) ->w2n count<=journal_capacity ->
journal_targets s log(w2n count)(known_journal_table s tx(table_address outer)rows) ->retained_journal_pointers s log(w2n count)outer rows ->
retained_journal_keys s log(w2n count)hp outer ->inner_key_history s tx log(w2n count)hp rows ->
88<=w2n log ->ordered_journal_updates(function_body guestFn_jdel)s log ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top c,heap_ptr_at t top /\w2n hp<=w2n top /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=journal_capacity /\
((c=count /\top=hp) \/(w2n c=w2n count+1 /\top=heap_next hp(n2w(table_bytes outer)))) /\
transaction_storage_directory t tx top log key outer rows /\journal_targets t log(w2n c)(known_journal_table t tx(table_address outer)rows) /\
retained_journal_pointers t log(w2n c)outer rows /\retained_journal_keys t log(w2n c)top outer /\inner_key_history t tx log(w2n c)top rows.
Proof.
intros Active Lo Hi Offset M T K D C Cap Hist Ptr Keys Inner Low Updates Run.
destruct(journal_delete_transaction_directory s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run)as(top & Grow & Dt & Index).
pose proof D as(_ & _ & _ & Al & H & Fit & Log & Limit & (Row & Jbefore & Members & Pair) & Owned).
pose proof Dt as(_ & _ & _ & _ & Ht & _).
pose proof(row_segments_below s hp outer(table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct(classic(memory_globals t=memory_globals s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold heap_ptr_at in H,Ht;rewrite G,H in Ht;now injection Ht);subst top.
exists hp,count;refine(conj Ht(conj Grow(conj _(conj Cap(conj(or_introl(conj eq_refl eq_refl))(conj Dt _)))))).
+ rewrite G;exact C.
+ refine(framed_storage_journal_history s t tx hp hp log outer rows(w2n count) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Cap Grow Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(Final:top=heap_next hp(n2w(table_bytes outer))).
{ destruct(jdel_heap_frontier s t hp log outer ret Row M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit T Run)as[Bad|Heap];[contradiction|].
unfold heap_ptr_at in Ht,Heap;rewrite Ht in Heap;now injection Heap. }
subst top. set(top:=heap_next hp(n2w(table_bytes outer)))in *.
assert(Save:forall r,truncate_row s hp r ->retained_journal_keys s log(w2n count)hp r ->
FLOOKUP(globals t)journal_key=Some(ValWord(count+n2w 1)%w) /\w2n count<journal_capacity /\retained_journal_keys t log(w2n count+1)top r).
{ intros r R Past;destruct(jdel_returns_typed_keys _ s s t hp log count ret outer r Row M H Fit ltac:(lia) Log Limit C T R Al Past Low Updates M(reached_root _ _)Run);tauto. }
destruct(Save outer Row Keys)as(End & Room & Ks).
set(c:=(count+n2w 1)%w).
assert(Number:w2n c=w2n count+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change journal_capacity with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
assert(BoundC:w2n c<=journal_capacity)by lia.
exists top,c;refine(conj Ht(conj Grow(conj End(conj BoundC(conj(or_intror(conj Number eq_refl))(conj Dt _)))))).
rewrite Number;split.
+ destruct(returning_jdel_journal_catalog s t hp log count(table_address outer)ret (known_journal_table s tx(table_address outer)rows) M H Fit ltac:(lia) Log Limit C T (or_intror(or_introl eq_refl)) Hist Low Updates Run)
as[Bad|(_ & _ & _ & _ & _ & _ & Done)];[contradiction|].
intros i I;destruct(Done i I)as(tab & copied & old & W1 & W2 & W3 & Cases).
exists tab,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid & Word);split;[rewrite Dom;exact Valid|].
unfold gas_cell;rewrite(journal_delete_transaction_words s t bs pl blockrows n bo arr tx log builder msg fence first hp outer rows key addr ret Active Lo Hi Offset M T K D Run);[exact Word|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+ split.
* destruct(returning_jdel_rollback_history s t hp log count(table_address outer)addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low Updates Run);tauto.
* split;[exact Ks|]. intros r I;destruct(Inner r I)as(B & Past);split;[exact B|exact(proj2(proj2(Save r(proj1(Members r I))Past)))].
Qed.
End QbPL.

Module QauD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNi.
Import QbQ QaA Qxh.
Import QaFD Qays.

Import QaNj.
Import QauB Q7W Q0L QL1 Qcg QbR QcB Qay QgU QaN QG.
Import Qtd QaFF.
Import Qri Qj3 QfL Qah Qbb.
Import QAC QcP Qzn.
Lemma storage_segment_above_header {F}(s:state 64 F)hp r b n:
truncate_row s hp r ->instance_segments r b n ->w2n(table_address r)<=w2n b.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _) Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End QauD.

Module QbKY.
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
Import QU Qba QaE QaE1 QaDJ Qos Quw QaL QQ QJ Qac QN QaT Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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
Import Qbp QaA QT Q0z QU QaE Qfw Qos QQ Qbn QJ Qac Qeu QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbad Qam6 QaDd Quw Qj1 QoH Qar Qht Qb0 Qaf Qfx QqN QY.
Import QyI.

Import Qar0 QbrJ.
Import Qag QBA QbbV Qbae Qa5G QiL.
Import Qcwk ProtectedGlobal.
Import Qhq Qa4f.
Lemma returning_jset_count {F}(s t:state 64 F)hp log n tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity.
Proof.
intros M H Fit Bound J Cap Count T Run.
destruct(jset_before_publication_frame _ s s t hp log tab ret M H Fit Bound J Cap T (reached_root _ _)Run)
as(z & fin & top & m & Site & Ev & Exit & Cl & A & Range & Nm & Room & G & _).
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as <-.
split;[|exact Room]. rewrite(f_equal (@globals 64 F)Exit:globals t=globals fin).
apply(append_count_exact z fin false ret n(path_code _ _ (proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
Lemma returning_jdel_count {F}(s t:state 64 F)hp log n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/(FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity).
Proof.
intros M H Fit Bound J Cap Count Run.
destruct(returning_delete_append_ready s t ret M ltac:(exists(n2w journal_capacity);split;[exact Cap|right;reflexivity])Run)
as[Same|(_ & m & Nm & Room)];[left;exact Same|].
change(FLOOKUP(globals s)journal_key=Some(ValWord m))in Nm;rewrite Count in Nm;injection Nm as <-.
destruct(jdel_publication_layout _ s s t hp log ret M H Fit Bound J Cap (reached_root _ _)Run)
as[Same|(z & fin & top & Site & Ev & Exit & A & Range & G & _)];[left;exact Same|right].
split;[|exact Room]. rewrite(f_equal (@globals 64 F)Exit:globals t=globals fin).
apply(append_count_exact z fin true ret n(path_code _ _ (proj1 M)_ _ Site));[unfold journal_key;rewrite G,FLOOKUP_UPDATE;exact Count|exact Ev].
Qed.
End QbKY.

Module Qani.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qcr QY QT QU Qay Qaj QbX QcM Qbn Qac Qaf Qan QJ QN Qao.
Import QgH.

Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation setter := (function_body guestFn_htab_set).

Local Definition set_entry(p:prog 64):bool:=
match p with Dec a _ _ (Dec b _ _ (DecCall c _ f _ (Dec _ _ _ _)))=>
bool_decide(a=strlit "klen")&&bool_decide(b=strlit "stride")&&
bool_decide(c=strlit "leaf")&&bool_decide(f=strlit "htab_find_leaf")
|_=>false end.
Local Definition is_set f:=bool_decide(f=strlit "htab_set").
Local Definition clear_set_args:=[gas_load(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)].
Local Definition clear_set_operands(xs:list(exp 64)):bool:=
match xs with [panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v]=>
bool_decide(g=strlit "ts")&&bool_decide(off=n2w 24)&&
bool_decide(k=strlit "k")&&bool_decide(v=n2w 1)
|_=>false end.
Local Definition wrong_clear_set(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>is_set f&&negb(clear_set_operands xs)
|_=>false end.
Local Definition clear_functions:=Eval vm_compute in call_closure 5000 [](QcM.callees clear_storage).
Local Definition clear_callee f:=existsb(fun k=>bool_decide(k=f))clear_functions.

Local Example storage_clear_set_checked:
forallb(declaration_origin set_entry is_set)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent set_entry(fun _=>false))(fun _=>true)clear_storage=true /\
set_entry clear_storage=false /\set_entry setter=true /\
forallb(excluded_entry wrong_clear_set clear_callee)(functions guestAst)=true /\
excludes_site wrong_clear_set clear_callee clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example table_set_decl:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Local Lemma clear_set_operands_checked xs:clear_set_operands xs=true ->xs=clear_set_args.
Proof.
unfold clear_set_operands;intro Good;solve_mark_match Good;rewrite !andb_true_iff in Good.
destruct Good as(((G & Off) & Name) & Value).
apply bool_decide_spec in G,Off,Name,Value;subst;reflexivity.
Qed.

Theorem clear_storage_set_operands {F}(en s:state 64 F)tx:
code en=guest_table ->reached clear_storage en setter s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key,memaddrs s(tx+n2w 24)%w /\gas_cell s tx 24=Word tab /\
has_word s(strlit "t")tab /\has_word s(strlit "key")key /\has_word s(strlit "value")(n2w 1).
Proof.
intros Code Visit Tx.
destruct storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe).
destruct(reached_incoming set_entry (fun _=>false) is_set Decl Parents
clear_storage en s setter Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(excluded_reach wrong_clear_set clear_callee Closed clear_storage en site caller Code Safe Path)as Good.
assert(Exact:args=clear_set_args).
{ apply clear_set_operands_checked;destruct site;cbn[calls_here]in Called;try contradiction;
destruct Called as[-> ->];change(negb(clear_set_operands args)=false)in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[gas_load(strlit "ts")24;Var Local(strlit "k");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(gas_load(strlit "ts")24))as[ptr|]eqn:E;[|discriminate Args].
destruct(table_field_loaded caller(strlit "ts")24 ptr E)as(holder & tab & T & Access & Cell & ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as <-.
destruct(eval caller(Var Local(strlit "k")))as[key|]in Args;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ Path),table_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
destruct(shaped_one key(eq_sym B))as(k & ->).
exists tab,k;repeat split;try assumption;reflexivity.
Qed.
End Qani.

Module QcOc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qai2 Qagi Qbw Qa2 Qbj QaX Qar QaH Qbi Qef Qbx QaD Qae QT QU QQ QN Qgd Q6u Qac QaJ Qan QaR QJ Qam QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QamS QUx Qve Qdg Qg4.
Import Qatv QajC QadY.
Import QTN QNs QuG.
Import QqG QqN Qa9 QgQ Qarh.
Import Permutation.
Import Qari Qakj Qdt Qdw.
Import Qacr QalE Qef QcE.
Import lemmas.
Import Qeb QYJ QoY Qdt Qcf.
Import Qhq Qfw QaE QafV Qb2 QY QaG.

Import Qwt.
Import QAA Qb0 QXS Qj1 QkP.
Import QoH Qog QlK QZJ QQP Qjq Qwo Q1B.
Import Qakk Qht Qd1 QAy Qg2 Qab.
Import QsA Qjd.
Import QAH QyA QaNi.
Import QbQ QaA Qxh.
Import QaFD Qays.

Import QaNj.
Import QauB Q7W Q0L QL1 Qcg QbR QcB Qay QgU QaN QG.
Import Qtd QaFF.
Import Qri Qj3 QfL.
Import QAC QcP Qzn.
Import QauD Qb9F Qani QaEo Qbp QdK Qag QaQ Qbb Qbv Qah.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true /\
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\
FLOOKUP guest_table(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst arithmetic_reader.
End QcOc.

Module QaBc.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QpZ Qbyt Qbhw Qxh Qays QaFD.
Import QaN Q7W QL1 QE2 QaPP Qcg QG.
Import QbK QAC QaJ Qani QsA QcOc Qb1K Qai3 Qah.
Definition rollback_history_at {F}(s:state 64 F)tx hp log outer rows n:=
FLOOKUP(globals s)journal_key=Some(ValWord n) /\w2n n<=journal_capacity /\
journal_targets s log(w2n n)(known_journal_table s tx(table_address outer)rows) /\retained_journal_pointers s log(w2n n)outer rows /\
retained_journal_keys s log(w2n n)hp outer /\inner_key_history s tx log(w2n n)hp rows.
Theorem runtime_tx_row_owned {F}(s:state 64 F)bs tx msg fence first owns hp spec r:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->List.In spec tx_rows ->
leaf_table_slot s tx(record_offset spec)(table_address r) ->reusable_instance_ready s hp r ->apart_from owns r.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds) H I Sl Ready.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(catalog_member_address s tx _ _ spec _ Tr I Sl)as(q & Q & Id).
assert(InQ:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;auto).
destruct(proj1 Group q InQ)as(ReadyQ & Apart).
assert(q=r)by exact(reusable_address_unique s hp hp q r ReadyQ Ready Id);now subst q.
Qed.
End QaBc.

Module Qdeu.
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
Import Qbp QaA QT Q0z QU QaE Qfw Qos QQ Qbn QJ Qac Qeu QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qar0 Qbad Qam6 QaDd Qj1 QoH Qar Qht Qb0 Qaf Qfx QqN QY.
Import Qcjz Qb9v QbB2 Qab Qaa Qag QBA.

Import Qb1F QbKV QazT QcjA QyI QzS Quw QZ QaG.
Import Qb9w Qcg QaN QaQQ.
Lemma journal_keys_at_returned_frontier {F}(deleting:bool)(s z fin t:state 64 F)root log n before after row ret:
let p:=if deleting then publish_delete else publish_journal in
mapped s ->88<=w2n log ->w2n log+journal_bytes<=dimword 64 ->n<=journal_capacity ->ordered_journal_updates root s log ->
reached root s p z ->evaluate(p,z)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->
heap_ptr_at z before ->w2n before<=w2n heap_limit ->heap_ptr_at t after ->
retained_journal_keys z log n before row ->retained_journal_keys t log n after row.
Proof.
intros p M Low Fit Cap U Site Run End H Lim Final Keys.
assert(Check:journal_control p=true)by(destruct deleting;[exact(proj1(proj2 journal_control_checked))|exact(proj1 journal_control_checked)]).
pose proof(published_keys_at_return root s z fin t p log n before row ret M Low Fit Cap U Check Site Run End Keys)as Keep.
assert(Floor:allocated_through(w2n before)(globals z))by(exists before;auto using N.le_refl).
destruct(returning_marked_heap_floor p z fin(w2n before)ret (path_code _ _ (proj1 M)_ _ Site)
ltac:(destruct deleting;reflexivity) ltac:(destruct deleting;reflexivity) ltac:(destruct deleting;reflexivity) Floor Run)as(top & Ptr & Grow & _).
unfold heap_ptr_at in Final;rewrite(f_equal (@globals 64 F)End:globals t=globals fin),Ptr in Final;injection Final as <-.
intros i I Target;destruct(Keep i I Target)as(key & K & stop & A & B & L & R & Apart);exists key;split;[exact K|exists stop;repeat split;try assumption;lia].
Qed.
Theorem journal_set_keys_at_exit {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->truncate_row s hp row ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp row ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->retained_journal_keys t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(jset_records_copied_keys _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as(base & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys).
exact(journal_keys_at_returned_frontier false s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia) U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
Theorem journal_delete_keys_at_exit {F}(s t:state 64 F)hp top log n tab ret row:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->truncate_row s hp row ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp row ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jdel)s log ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s \/retained_journal_keys t log(w2n n+1)top row.
Proof.
intros M H Last Lim Fit J Cap C T R A Past Low U Run.
destruct(jdel_records_copied_keys _ s s t hp log n tab ret row M H Lim Fit J Cap C T R A Past(reached_root _ _)Run)
as[Same|(base & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys)];[left;exact Same|right].
exact(journal_keys_at_returned_frontier true s z fin t _ log(w2n n+1)base top row ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia) U Site Ev Exit Hp(proj2 Range)Last Keys).
Qed.
End Qdeu.

Module QcjG.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0 Qhq.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QpZ Qbyt Qbhw Qxh Qays QaFD.
Import QaN Q7W QL1 QE2 QaPP Qcg QG.
Import QaBc Qdeu QbKY Qb1K Qag.
Theorem external_journal_history {F}(deleting:bool)(s t:state 64 F)tx hp top log buf outer rows n tab addr ret:
let body:=if deleting then function_body guestFn_jdel else function_body guestFn_jset in
mapped s ->w2n tx+72<=w2n hp ->88<=w2n log ->transaction_storage_directory s tx hp log buf outer rows ->
rollback_history_at s tx hp log outer rows n ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
known_journal_table s tx(table_address outer)rows tab hp ->
ordered_journal_updates body s log ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t top ->(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
exists c,(c=n \/w2n c=w2n n+1) /\rollback_history_at t tx top log outer rows c.
Proof.
intros body M Tx Low Dir(C & Cap & Hist & Ptr & Keys & Inner)T K Good U Run Final Words.
destruct Dir as(_ & _ & _ & Al & H & Fit & Log & Limit & (Row & Jbefore & Members & Pair) & Owned).
pose proof(row_segments_below s hp outer(table_address outer)88 Row(or_introl(conj eq_refl eq_refl)))as Above.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct(classic(memory_globals t=memory_globals s))as[Same|Changed].
- pose proof(f_equal snd Same:globals t=globals s)as G.
assert(Eq:hp=top)by(unfold heap_ptr_at in H,Final;rewrite G,H in Final;now injection Final);subst top.
exists n;split;[left;reflexivity|split;[rewrite G;exact C|split;[exact Cap|]]].
refine(framed_storage_journal_history s t tx hp hp log outer rows(w2n n) ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia) Cap(N.le_refl _) Dom _ Hist Ptr Keys Inner).
intros x _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
- assert(End:FLOOKUP(globals t)journal_key=Some(ValWord(n+n2w 1)%w) /\w2n n<journal_capacity).
{ destruct deleting;[destruct(returning_jdel_count s t hp log n ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit C Run);tauto|exact(returning_jset_count s t hp log n tab ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit C T Run)]. }
destruct End as(Count & Room);set(c:=(n+n2w 1)%w).
assert(Number:w2n c=w2n n+1)by(unfold c,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change journal_capacity with 524288 in Room;change(dimword 64)with 18446744073709551616;lia]).
exists c;split;[right;exact Number|split;[exact Count|split;[lia|]]];rewrite Number.
assert(Tables:journal_targets t log(w2n n+1)(known_journal_table s tx(table_address outer)rows)).
{ destruct deleting.
- destruct(returning_jdel_journal_catalog s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as[Bad|(p & z & _ & _ & _ & _ & Done)];tauto.
- destruct(returning_jset_journal_catalog s t hp log n tab ret _ M H Fit ltac:(lia)Log Limit C T Good Hist Low U Run)as(p & z & _ & _ & _ & _ & Done);exact Done. }
assert(Save:forall r,truncate_row s hp r ->retained_journal_keys s log(w2n n)hp r ->retained_journal_keys t log(w2n n+1)top r).
{ intros r R Past;destruct deleting.
- destruct(journal_delete_keys_at_exit s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run);tauto.
- exact(journal_set_keys_at_exit s t hp top log n tab ret r M H Final Fit ltac:(lia)Log Limit C T R Al Past Low U Run). }
split.
+ intros i I;destruct(Tables i I)as(q & copied & old & W1 & W2 & W3 & Cases).
exists q,copied,old;refine(conj W1(conj W2(conj W3 _)));destruct Cases as[(off & Ix & Slot)|Other];[left|right;exact Other].
exists off;split;[exact Ix|]. destruct Slot as(Valid & Word);split;[rewrite Dom;exact Valid|].
unfold gas_cell;rewrite Words;[exact Word|]. unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Ix as[<-|[<-|[<-|[]]]];lia);destruct Ix as[<-|[<-|[<-|[]]]];lia.
+ split.
* destruct deleting.
-- destruct(returning_jdel_rollback_history s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run);tauto.
-- exact(returning_jset_rollback_history s t hp log n tab addr ret outer rows M H Fit ltac:(lia)Log Limit C T K Row Owned Ptr Low U Run).
* split;[exact(Save outer Row Keys)|]. intros r I;destruct(Inner r I)as(B & Past);split;[exact B|exact(Save r(proj1(Members r I))Past)].
Qed.
End QcjG.

Module QcjH.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QpZ Qbyt Qbhw Qxh Qays QaFD.
Import QaN Q7W QL1 QE2 QaPP Qcg QG.
Import Qfw QAC QauD Qhq QAN.
Theorem journal_prefix_directory {F}(s t:state 64 F)tx hp next log buf outer rows n:
transaction_storage_directory s tx hp log buf outer rows ->w2n tx+72<=w2n hp ->w2n log+journal_bytes<=w2n tx ->
aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
globals t=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord n) ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp next log ->
transaction_storage_directory t tx next log buf outer rows /\forall a,contained_word tx 72 a ->memory t a=memory s a.
Proof.
intros D TxEnd Lo Al Size G Dom Byte Mem.
pose proof D as(_ & _ & _ & _ & _ & _ & _ & _ & (R & Ord & Rs & _) & _).
assert(Tx:forall a,contained_word tx 72 a ->memory t a=memory s a)by(intros a [L U];apply Mem;[left;lia|lia]).
split;[|exact Tx]. refine(transaction_storage_directory_frame s t tx hp next log buf outer rows D TxEnd ltac:(unfold heap_ptr_at;rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity) Al Size ltac:(intros k [<-|[<-|[<-|[]]]];rewrite G;repeat rewrite FLOOKUP_UPDATE;reflexivity) Dom Byte _).
intros b len a [(-> & ->)|[Seg|(r & I & Seg)]] Cell;[exact(Tx a Cell)| |].
+ pose proof(row_segments_below s hp outer b len R Seg);pose proof(storage_segment_above_header s hp outer b len R Seg);unfold contained_word in Cell;apply Mem;[left;lia|lia].
+ destruct(Rs r I)as(Rr & _ & Or & _);pose proof(row_segments_below s hp r b len Rr Seg);pose proof(storage_segment_above_header s hp r b len Rr Seg);unfold contained_word in Cell;apply Mem;[left;lia|lia].
Qed.
End QcjH.

Module QO3.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QpZ Qbyt Qbhw Qxh Qays QaFD.
Import QaN Q7W QL1 QE2 QaPP Qcg QG.
Import Qfw QAC QauD Qhq QAN.
Lemma journal_prefix_reusable_row {F}(s t:state 64 F)hp next log r:
reusable_instance_ready s hp r ->apart_from(fun b n=>b=log /\n=journal_bytes)r ->
w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp next log ->
reusable_instance_ready t next r.
Proof.
intros(Base & W & Wide & Live) Apart Grow Dom Byte Frame;refine(conj Base(conj W(conj Wide _))).
apply(reusable_contents_frame s t hp next _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a Seg Cell;pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End).
pose proof(Apart log journal_bytes b n(conj eq_refl eq_refl)Seg)as Gap.
apply Frame;unfold contained_word in Cell;unfold segment_apart in Gap;[left;lia|lia].
Qed.
End QO3.

Module Qb9G.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qaj QU QN QT QJ Qos Quw Qam6 QoH Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import QQ Qakk QQP Qb0 Qj1 QkP Qjq Qcf Qae QZ QaG Qacr Qab Qad Qht Qac QlK Qbj Qa2.
Import Qbi QaAL QAC Qtd Qah Qri Qjd Qj3 QOj QiX QfL Qbb QAy Qd1.
Import QaHS QzS QyI QaE QiL QaEo.
Import QB8 QaLZ Qate QBc Qa0 ProtectedGlobal Qha.
Import QCi QcR Qaf QaA.
Import QBW QAN Qawj Qam Qaa.

Import QCq Qw7.
Import QzY.

Import QaJ QaD.

Import QzJ Qbs.

Import QayZ.

Import QaQQ QaZd.

Import QaTI QaVv Qa1J Qa0C QaSQ.


Import Qv2 Qwp Qai3 QaQ QaR QaX.
Import Qa6S QaZc QazT Qa4f.
Import Parameters.
Import Qa5F QCh QyA Qwt Qri Qtd Qa8q QaH Qbx QiS Qah.
Import Qa5G Qar0.
Import Qbag.
Import QauB Qbmt QbjF QbjG QbjH QbjI QaFF Qbmu.
Import Qqg QfL.
Import QpZ Qbyt Qbhw Qxh Qays QaFD.
Import QaN Q7W QL1 QE2 QaPP Qcg QG.
Import Qfw QAC QauD Qhq QAN.
Import QbKY QaBc QcjG QcjH QO3 QsA.
Theorem external_jset_directory {F}(s t:state 64 F)tx hp log buf outer rows n tab addr val ret:
mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
transaction_storage_directory s tx hp log buf outer rows ->rollback_history_at s tx hp log outer rows n ->
has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->has_word s(strlit "value")val ->
known_journal_table s tx(table_address outer)rows tab hp ->external_rollback_target s tx hp log outer rows ->
ordered_journal_updates(function_body guestFn_jset)s log ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top c,w2n hp<=w2n top /\w2n c=w2n n+1 /\transaction_storage_directory t tx top log buf outer rows /\rollback_history_at t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K V Good(r & Target & Ready & Apart)U Run.
unfold has_word in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_ & _ & _ & _ & H & Fit & Log & Limit & _).
destruct(returning_jset_writer_frame _ s s t hp log (table_address r) addr val ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit T K V (reached_root _ _)Run)
as(en & fin & rv & next & old & At & Ev & Exit & Cl & Te & Ke & Ve & Al & Size & Room & G & Dom & Byte & Mem).
destruct(journal_prefix_directory s en tx hp next log buf outer rows (old+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir & Words).
assert(Re:reusable_instance_ready en next r).
{ refine(journal_prefix_reusable_row s en hp next log r Ready _ (proj1 Size) Dom Byte Mem).
intros b len c k Own Seg;exact(Apart b len c k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Sep:apart_from(storage_directory_regions tx outer rows)r)by(intros b len c k Own Seg;exact(Apart b len c k(or_introl Own)Seg)).
destruct(setter_frames_storage_directory en fin tx next log buf outer rows r addr val rv Dir Tx ltac:(lia) Re Sep Me Te Ke Ve Ev)as(top & Grow & Done).
pose proof(transaction_directory_same_frame fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & Ht & _).
assert(Word:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal (@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(separated_row_set_word en fin next r addr val rv a Re (proj1(proj2(proj2(proj2(proj2 Dir))))) (proj2 Size) Me Te Ke Ve Ev).
exists tx,72;split;[exact Tx|split;[lia|split;[lia|split;[|exact Cell]]]].
exact(proj1(apart_as_segments _ _)Sep tx 72(or_introl(conj eq_refl eq_refl))). }
destruct(external_journal_history false s t tx hp top log buf outer rows n (table_address r) addr ret M End Low D Hist T K Good U Run Ht Word)as(c & Choice & Last).
destruct(returning_jset_count s t hp log n(table_address r)ret M H Fit ltac:(pose proof(w2n_lt hp);lia) Log Limit(proj1 Hist)T Run)as(N & Bound).
pose proof(proj1 Last)as C;rewrite N in C;injection C as <-.
assert(Both:w2n hp<=w2n top)by lia.
exists top,(n+n2w 1)%w;refine(conj Both(conj _(conj Dt Last))).
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word64))with 1;rewrite N.mod_small;[reflexivity|change journal_capacity with 524288 in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qb9G.

Module QbKZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qht Qab QAN Qri.
Import QxI Qac.
Import Qaw Qbl QbT Qbd.
Import QaQ QbK Qb0.

Import QCh Qbx QiS.
Import QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf QlH.
Import QGM QHl QBA Qos Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import Q88 Qr1 QEh Qar Qam Qdi Qbi Qhq Qfw Qko QG QiL QaE QnM QaH QQ.
Local Opaque guest_table guestAst evaluate.
 
Theorem jset_group_frame {F} root(start s t:state 64 F)(r:table_instance) key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(L++(old++fresh)++warm) /\table_address q<>table_address r /\instance_segments q b len) ->
contained_word b len x ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(returning_jset_writer_frame root start s t hp log(table_address r)key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
set(G:=L++(old++fresh)++warm)in *.
assert(Ol:owns log journal_bytes)by(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,instance_segments q c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->instance_segments q c k ->contained_word c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1 & L2 & L3).
pose proof(proj2(proj1 Gr q I)log journal_bytes c k Ol Sg)as Sp.
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Gen:reusable_instance_group en next owns G).
{ apply(runtime_group_data_frame s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Bds:88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]];
[apply Bnd;unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity|apply Bnd;unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity|apply Bnd;unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity|exact(Rq q I b len Sg)]. }
assert(ApX:apart_from(fun c k=>c=b /\k=len)r).
{ intros c k c0 k0[-> ->]Sr.
destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sg)]]].
- exact(proj2(proj1 Gr r Ir)bs 80 c0 k0 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;left;left;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)tx 72 c0 k0 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;left;right;split;reflexivity)Sr).
- exact(proj2(proj1 Gr r Ir)fence(w2n first-w2n fence)c0 k0 ltac:(unfold owns,message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions;right;split;reflexivity)Sr).
- exact(proj2 Gr r q Ir I(fun E=>Nq(eq_sym E))b len c0 k0 Sg Sr). }
pose proof(proj1(apart_as_segments _ _)ApX b len(conj eq_refl eq_refl))as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1 & L2 & L3).
exact(reusable_set_segment en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ destruct Reg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]];[apply Jf;unfold contained_word in Cell;lia..|exact(SegKeep q b len x I Sg Cell)]. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
Import Qb9G QAN QaBc QazT Qv2 Qw7 Qwp Qri QoH.
Lemma jt_registry {F}(s:state 64 F)tx log address xs ys count:
(forall ptr,registered_storage_table xs ptr ->registered_storage_table ys ptr) ->
journal_targets s log count(known_journal_table s tx address xs) ->journal_targets s log count(known_journal_table s tx address ys).
Proof.
intros Registry H i I;destruct(H i I)as(tab & k & v & W & K & V & Cases).
exists tab,k,v;refine(conj W(conj K(conj V _)));destruct Cases as[Slot|[E|Row]];[left;exact Slot|right;left;exact E|right;right;now apply Registry].
Qed.
 
End QbKZ.

Module QZo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr Qas QgW.
Import QFG QBc QFb Qa9 QaB QcR QCi QB8 QCq Qht Qab QAN Qri.
Import QxI Qac.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QG8.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIB QkW QuH QFN QiL.
Import QHo QF5 QHb QIv Qr1 QKL QbrK QzJ Qw7 Qwp Qv2 QoH Qam Qos QZ Qg1.
Local Opaque guest_table guestAst evaluate.
 
Theorem restore_heads_all {F}(e:state 64 F) tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
roll_inv e bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->
forall w,witer QiL.journal_guard journal_body e w ->
head_facts e w tx floor log kbuf address prior rn /\roll_inv w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Pe.
apply(restore_heads_inv e _ tx floor log kbuf address prior rn _ M Tx Ord Low Cap N Seed Hist).
- intros x y E(Rx & Ox & Dx);split;[exact(rt_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Rx E)|split;[exact(hist_frame x y tx log E Ox)|exact(dir_ext_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ord E Dx)]].
- exact Pe.
- intros w count Wi Hf Qw Count Pos d en hp outer rws tab key _ Fr W32 Dir Id Reg Pres Ne Al T _.
exact(targets_from_inv e w en tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first hp outer rws tab key
Ord Hf Qw Count Fr W32 Dir Id Reg Pres Ne Al T).
- intros w count en fin rv d Wi Hf Qw Count Pos FrEn T K V _ Run Cf.
exact(rollback_step_core e w en fin tx floor log kbuf address prior rn count rv d bs pl rows n bo arr builder msg fence first
M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf Qw Count Pos FrEn T K V Run Cf).
Qed.
 
Theorem restore_head_live {F}(e w:state 64 F) tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->owner_hist e tx log ->
inner_extended e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
witer QiL.journal_guard journal_body e w ->
rollback_live w bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(restore_heads_all e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(dir_ext_from_ext e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At & Dw & count & Le & Count & Keep & Dfull) & (Rw & Ow & Xw)).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp & outer & rws & Reg & _ & Id & Dir & _).
pose proof Dir as(_ & _ & _ & _ & H & _).
exists count,prior,(List.filter(fun r=>bool_decide(table_bytes r=32))rws).
assert(Cc:w2n count<=journal_capacity)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab & key & o & W0 & W8 & W24 & Kn).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
assert(Jc:forall off,off+8<=32 ->gas_cell w(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros off O;unfold gas_cell;apply Keep;right;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold gas_cell in *;rewrite Keep;[exact Gc|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src & Is & Ad & B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.
 
End QZo.

Module QLS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qht Qab QAN Qri.
Import QxI Qac.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import QIv Qr1 QKL QZo Qau.
Local Opaque guest_table guestAst evaluate.
Lemma restore_lookup {F}(u:state 64 F) args b ls rt:code u=guest_table ->QJ.entry_call u(strlit "state_restore")args b ls rt ->
b=function_body guestFn_state_restore.
Proof.
intros C(vs & _ & Lk & _).
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(function_body guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c end;[injection Lk as <- _ _;reflexivity|discriminate Lk].
Qed.
 


 


Import Qbk.
 
Theorem rollback_live_keys {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Live Mem Dom Byt Keys Before After.
pose proof Live as(rn0 & pr0 & L0 & N0 & C0 & D0 & T0 & R & O0).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
apply(rollback_live_heap x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live);[|apply Keys;cbn;tauto..|exact Before|exact After].
constructor;try assumption.
- unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact H.
- split;[lia|exact Lim].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _;rewrite Mem;reflexivity.
Qed.
End QLS.

Module QZW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qgb Qau Qao Qd3 QaDH QaA Qcs QU QQ QaI QaC QZ Qaa QaK QhE QV8 QoP Qeq Qc7.
Open Scope N_scope.
Import Parameters.
Import Qac Qag QJ Qbt QeY QbC Qa4.
Local Opaque evaluate.
Section Handled.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
 
Lemma preserves_handled_call f args tag key h:tag=strlit "EvmErr" ->
preserves_invocation root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
preserves_phrase root start P h ->preserves_phrase root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before;injection E as <- <-;match goal with |-P ?z=>exact(same u z eq_refl Before) end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply reached_child;[exact At|exact(handler_run None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(same u z eq_refl Before) end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(same u z eq_refl Before) end.
Qed.
End Handled.
End QZW.

Module QGD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkx Qaj Qab Qan QN QT Qel QIS QZW QjL Qbt QeY Qbp Qag Qac Qa4 QbC Qaa QG QQ QJ.
Open Scope N_scope.
Definition finish_names:=List.map strlit["create_finish";"state_restore";"refill_frame_state_gas";"frame_halt";
"rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"stack_push";"incorporate_child_on_success";
"memcpy";"scratch_release";"frame_mem_release";"pc_add";"frame_exception"].
Definition finish_allow f:=List.existsb(fun g=>bool_decide(f=g))finish_names.
Definition base_leaf:=arithmetic_read_only(arithmetic_reader 5).
Definition ev_store(p:prog 64):bool:=match p with panLang.Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "ev")|_=>false end.
Definition handler_leaf p:=base_leaf p ||ev_store p.
Definition finish_test(handler:prog 64->bool)(p:prog 64):bool:=match p with
|Assign Global k _=>bool_decide(k=strlit "ev") ||bool_decide(k=strlit "cur_cont")
|panLang.Return _=>true
|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&
invariant_check handler(writes_or_reads finish_allow)h
|_=>base_leaf p end.


Definition return_value(dv:exp 64)(offset:N):bool:=match dv with
|Var Global key=>(offset=?120) &&bool_decide(key=strlit "evm_empty")
|Const w=>(offset=?128) &&(w2n w=?0)
|_=>false end.
Definition return_store(p:prog 64):bool:=match p with
|panLang.Store de dv=>match ev_offset de with Some k=>return_value dv(w2n k)|None=>false end
|_=>false end.
Definition return_handler p:=base_leaf p ||return_store p.
Example return_finish_checked:invariant_check(finish_test return_handler)(writes_or_reads finish_allow)(function_body guestFn_finish_child)=true.
Proof. vm_compute;reflexivity. Qed.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Lemma finish_test_cases handler p:finish_test handler p=true ->base_leaf p=true \/
(exists k e,p=Assign Global k e /\(k=strlit "ev" \/k=strlit "cur_cont")) \/(exists e,p=panLang.Return e) \/
exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args /\tag=strlit "EvmErr" /\f=strlit "create_finish" /\
invariant_check handler(writes_or_reads finish_allow)h=true.
Proof.
intros L;destruct p;cbn[finish_test]in L;try(left;exact L).
- destruct v;[left;exact L|right;left;lazymatch goal with |-context[Assign Global ?k ?e]=>exists k,e end;split;[reflexivity|]].
apply orb_true_iff in L as[L|L];apply bool_decide_spec in L;[left|right];exact L.
- destruct o as[[[dst|] [[tag [key h]]|]]|];try(left;exact L).
apply andb_true_iff in L as(L & C);apply andb_true_iff in L as(T & Fc);apply bool_decide_spec in T,Fc.
right;right;right;exists tag,key,h,m,l;auto.
Qed.




Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis mapped_start:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->preserves_phrase root start P(Assign Global k e).
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->preserves_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.

Local Lemma reader_sound p:base_leaf p=true ->preserves_phrase root start P p.
Proof.
intros Read x r z At L E _.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ mapped_start At))E).
Qed.

Local Lemma handle_sound p:return_handler p=true ->preserves_phrase root start P p.
Proof.
intros H;apply orb_true_iff in H as[H|H];[exact(reader_sound p H)|].
destruct p;cbn[return_store]in H;try discriminate H;now apply store.
Qed.

Theorem finish_child_effects:preserves_phrase root start P(function_body guestFn_finish_child).
Proof.
refine(checked_leaf_effects root start P transfer (finish_test return_handler) _ finish_allow calls mapped_start _ return_finish_checked).
intros p Test;destruct(finish_test_cases return_handler p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(reader_sound p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L) end.
- subst tag;apply(preserves_handled_call root start P framed);[reflexivity| |].
+ apply calls;[reflexivity|cbn;split;reflexivity].
+ exact(checked_leaf_effects root start P transfer return_handler handle_sound finish_allow calls mapped_start h H).
Qed.
End Effects.
End QGD.

Module QKe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QCi QB8 QCq Qht Qab QAN Qri.
Import QxI Qac.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import Qr1 QLS QZW QeY Qbp Qel QIS QjL QcR Qg7 Qyn QbC Qa4 Qbt Qag Qn8 QbH Qbk Qad.
 

Definition finish_names := QGD.finish_names.
Definition finish_allow := QGD.finish_allow.
Definition base_leaf := QGD.base_leaf.
Definition ev_store := QGD.ev_store.
Definition handler_leaf := QGD.handler_leaf.








Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Section FinishChild.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Lemma live_transfer(x y:state 64 F):memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof.
intros E D B L;apply(rollback_live_keys x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(f_equal fst E)D B);[|exact Before|exact After].
intros k _;rewrite(f_equal snd E:globals y=globals x);reflexivity.
Qed.
Hypothesis mapped_start:mapped start.
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
 
Hypothesis placed:forall de dv(s:state 64 F) dst v,ev_store(panLang.Store de dv)=true ->reached root start(panLang.Store de dv)s ->P s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall y,w2n y+8<=w2n heap_limit ->misses_words y dst(flatten v).






 


End FinishChild.
End QKe.

Module QBt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qht Qab QAN Qri.
Import QxI Qac.
Import Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qd1 Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa Qdi.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN QiL.
Import Qr1 QLS QZo QKL QKe QeK Qbt Qa4.
Local Opaque guest_table guestAst evaluate.
Example restore_quiet:evm_quiet_fn(strlit "state_restore")=true.
Proof. vm_compute;reflexivity. Qed.
 


Import QdO QeY Qbp Qel QIS QbC Qag QbH QQ.


Definition no_calls(_:funname):=false.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
 


Import Qn8 Qbk Qad.
 












 


Import Qf2 QAM Qwm Qg0 QiD Qiw ProtectedGlobal QZ QY.
Definition live_keys:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"].
 




 






Import QWC Qaf.


 








 






 
End QBt.

Module Qbfu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkK Qciz Qoz Qnc Qdv Qf3 QaA Qom QaW.
Local Opaque guest_table guestAst evaluate dispatcher.
 


 




Definition heap_grown {F}(s:state 64 F)(hp:word 64):=exists stop,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord stop) /\
aligned 3 stop /\w2n hp<=w2n stop /\w2n stop<=w2n heap_limit.
 


Import Qam QnM QaE QiL QaH Qr1 Qa6R QBt Qdi Qbi Qad.
 






 
End Qbfu.

Module Q5l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qcm Qbk QQ ProtectedGlobal Qad Qaa.
Import QeP Qfd.
Import Qiw QiD Qej QY QZ.
Import Qf2 Qea Qel Qbt Qan Qbg Qa7 Qab Qaf.
Import QdV Qee QbL QaU Qjf QaO QaF QbC.
Import Qii QdN.
Import QpR Qg0 Qim QiR QiH Qb5 QaW Qhp Qir Qmu Qd6 QpN RunInvCont QmA QpW Qic Qpa.
Import SiteEm QnW Qot QiC Qiy QiJ QjU Qay QcM QoR PlacedSites Qm5 QlP HandlerFam3 Qnf QoF Qah QnR CoreSites2 Qon QoM Qkx Qm7 QlM QiG Qox Qov QeK Qa4 Qae Qax Qat QbP Qcj Qbq Qa9 QoV Ql1 Qlc Qoe Qaj QhI QeB QhH Qbp QoK QoI Qf3 Qoh Qao Qag QnF QgS Qe5 QnV QoN Qc0 QbA Qjk Qa6 QdR QkJ Qls QjR Qpn Qoy QeF QdD Qa1 QaG Qmp Qo5 Qjv QhC Qa8 QoX Qoz QoQ Qkj CoreSites3 QaT QaA Qnc Qbo Qdv QbH Qom.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkK Qbfu QBt QKe Qr1 Qa6R QG5 QeK QdO QeY Qbp Qel QIS Qbt Qa4 QQ QbH QiL QaE Qbk Qae QWC Qaf ProtectedGlobal QnM.
Local Opaque guest_table guestAst evaluate.
Section Create.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Ms:mapped start.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Example create_facts:evm_quiet_fn(strlit "alloc")=true /\evm_quiet_fn(strlit "memcpy")=true /\
FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
 


 


End Create.






Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
 


Import Qn8.
 










 


 






 
End Q5l.

Module Qbhx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qab.
Import QxI Qac.
Import Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK.

Import QCh Qbx QiS.
Import QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3.
Import QF0 QyI.
Import QGC.
Import Qa2 Qh3.

Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf QlH.
Import QHl QBA Qos Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8.
Import Qdl QaJ Qb9 QaR Qpq.
Import QId QvM QCN Qoa.
Import QIv QIB QkW QuH QFN.
Import QGv Qb0 Qd1 Qauy Qht Qyh QGM Qfw Qsc QbKZ Q5l Qr1 Q88 QEh Qar Qam Qdi Qb9G QAN QaBc QazT Qv2 Qw7 Qwp Qri QoH Qhq QaH QeK QdO QeY Qbp Qel Qbt Qa4 QQ QiL QaE QnM QaD.
Local Opaque guest_table guestAst evaluate.
 


 


Section Commit.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Low:88<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 














 


End Commit.
End Qbhx.

Module Qbvf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb QiL Qw7 QkW QuH Qa9 QaB QzJ QcR QCi QB8 QCq Qht Qab QAN Qri QoH.
Import Qac.
Import Qdi Qar Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK Qb0.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh Qfw QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.

Import QaR Qa2 QaD Qd1 Qh3 Qos.
Import Qyh QvM Qoa QCN Qh4 QaG.
Import QC6 QxA QzS QlK QlH.
Import QiX Qlw.
Import QGT.
Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QFN QBW.
Import QG8 QAC Qtd QzY Qwp Qv2.
Import QHb QF5 QHk.
Import QHo QzL QGL Qjq.
Import QFf.
Import QGv QGM QHl QBA QsQ QGC QxI.
Local Opaque guest_table guestAst evaluate.
 




Import Q88 Q7B QG5 Qar Qb0.
 


Import QbPL Qh4 Qtd Qd1 QMJ Qr1 Qbhx QbKZ QazT Qht Qauy.
Example jdel_bs_keeps:forallb(Qah.entry_ok(strlit "bs")jn_family)(functions guestAst) && Qah.keeps_key(strlit "bs")jn_family(function_body guestFn_jdel)=true.
Proof. vm_compute;reflexivity. Qed.
 
End Qbvf.

Module QbdB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb QiL Qw7 QkW QuH Qa9 QaB QzJ QcR QCi QB8 QCq Qab QAN Qri QoH.
Import Qac.
Import Qdi Qaw Qbl QbT Qbd Qbi.
Import QaQ QbK.
Import QEh.
Import QCh Qbx QiS QaH.
Import Qhq QyA QAH Qxh Qfw QfL Qbb Qah QuG QFc QqG QQ QaA Qwt.
Import QE8.
Import Qs3 QzF QsA Qj3 Qam.
Import QF0 QyI.

Import QaR Qa2 QaD Qh3 Qos.
Import QvM Qoa QCN QaG.
Import QC6 QxA QzS QlK QlH.

Import QGT.
Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QFN QBW.
Import QG8 QAC QzY Qwp Qv2.
Import QHb QF5 QHk.
Import QHo QzL QGL Qjq.
Import QFf.
Import QGv QGM QHl QBA QsQ QGC QxI.
Import Q88 Q7B QG5 Qar Qb0.
Import QbPL Qh4 Qtd Qd1 QMJ Qr1 Qbhx QbKZ QazT Qht Qauy.
Import Qbvf Qyh QH9 Qlw QiX.
Local Opaque guest_table guestAst evaluate.
 
Lemma tx_dir_rows {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
exists f16 f24 f32 f48 f64,List.In f16 fresh /\List.In f24 fresh /\List.In f32 fresh /\List.In f48 fresh /\List.In f64 fresh /\
gas_cell s tx 16=Word(table_address f16) /\gas_cell s tx 24=Word(table_address f24) /\gas_cell s tx 32=Word(table_address f32) /\
gas_cell s tx 48=Word(table_address f48) /\gas_cell s tx 64=Word(table_address f64) /\
List.NoDup[table_address f16;table_address f24;table_address f32;table_address f48;table_address f64].
Proof.
intros Lay;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tl & _ & _ & ND & _).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;
inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(nodup_app_inv _ _ ND)as(ND1 & _);destruct(nodup_app_inv _ _ ND1)as(_ & Nf).
cbn[List.map]in Nf.
exists y1,y2,y3,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R2))|split;[exact(proj2(proj1 R3))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]]]].
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;
inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst;
inversion Nf6 as[|a6 l6 N6 Nf7];subst.
repeat constructor;cbn;intro H;repeat destruct H as[H|H];try contradiction;
first[solve[apply N1;rewrite<-H;cbn;tauto]|solve[apply N2;rewrite<-H;cbn;tauto]|solve[apply N3;rewrite<-H;cbn;tauto]|solve[apply N5;rewrite<-H;cbn;tauto]].
Qed.
 
Lemma tx_slot_in_items {F}(w:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
runtime_lookup_layout w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In off[16;24;32;48;64] ->gas_cell w tx off=Word(table_address r0) ->reusable_instance_ready w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
destruct(tx_dir_rows w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(f16 & f24 & f32 & f48 & f64 & I16 & I24 & I32 & I48 & I64 & S16 & S24 & S32 & S48 & S64 & _).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];
[rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S24 in S;pose proof(Fi f24 I24)as If|rewrite S32 in S;pose proof(Fi f32 I32)as If
|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];
injection S as E;rewrite(reusable_address_unique w hp hp r0 _ Rd(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
 
Theorem jdel_hist_gen2 {F}(Q:state 64 F->Prop)(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n nj<journal_capacity ->
(exists top z fin,evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\
(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n nj)hp outer ->retained_journal_keys z log(w2n nj+1)top outer) /\
journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\
code z=guest_table /\has_word z(strlit "t")tab /\has_word z(strlit "key")key) ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
(forall(en u:state 64 F)v,w2n nj<journal_capacity ->journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Rs OH Ms Hs Cs Fit Before After Ncap(top & z & fin & Ev & Frame & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & Cz & Tz & Kz) QEq DelStep.
pose proof Rs as(hq & _ & _ & _ & Hq & Al & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj))by(rewrite Gz,FLOOKUP_UPDATE;exact Cs).
assert(Rz:runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
{ refine(runtime_tables_across_journal s z bs pl rows n bo arr tx log builder msg fence first hp top Rs Hs Hz Alt Span Before After _ _ Dz Bz Older);
rewrite Gz,FLOOKUP_UPDATE;reflexivity. }
unfold publish_delete in Ev.
destruct(returning_sequence(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))_ z fin ret eq_refl Ev)as(z1 & A1 & Rest).
destruct(assign_jn z z1 nj Nz A1)as(Fz1 & Lz1 & Cz1).
destruct(seq_call_ret _ _ _ _ _ _ Rest)as(m & Em & Er).
destruct(ordinary_call_exit _ _ z1 m None Em Logic.I)as(vs & p & ls & rt & v & u & Args & Lk & Run2 & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lz1 in Args;unfold has_word in Tz,Kz;rewrite Tz,Kz in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite Cz1,Cz,hdel_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "t",One);(strlit "key",One)],[ValWord tab;ValWord key]))(dec_clock z1))in *.
assert(FrEn:state_frame en=state_frame(set_global journal_key(ValWord(nj+n2w 1)%w)z))by exact Fz1.
assert(Ren:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first).
{ refine(rt_jn z en bs pl rows n bo arr tx log builder msg fence first _ Before After Rz FrEn). }
assert(LogHp:w2n log+journal_bytes<=w2n tx)by exact After.
assert(OHen:owner_hist en tx log).
{ refine(owner_hist_at_entry s z en tx log hp top nj OH Cs Hs Older Dz Bz Hz(proj1 Span)After ltac:(lia)RetZ FrEn Fit). }
assert(Cen:FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w)).
{ change(FLOOKUP(globals(state_frame en))journal_key=Some(ValWord(nj+n2w 1)%w));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals];
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Men:mapped en).
{ split;[exact(eq_trans Cz1 Cz)|].
rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs z),Dz;exact(proj2 Ms). }
assert(Tn:has_word en(strlit "t")tab)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Kn:has_word en(strlit "key")key)by(unfold has_word,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w))by(rewrite(del_keeps_jn en u _(proj1 Men)Run2);exact Cen).
assert(OldEn:journal_older_frame s en hp log).
{ intros a A B;rewrite(f_equal(@memory 64 F)FrEn:memory en=memory(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact(Older a A B). }
assert(DEn:memaddrs en=memaddrs s)by(rewrite(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Dz).
assert(BEn:be en=be s)by(rewrite(f_equal(@be 64 F)FrEn:be en=be(set_global journal_key(ValWord(nj+n2w 1)%w)z));exact Bz).
assert(HEn:exists top0,heap_ptr_at en top0 /\aligned 3 top0 /\w2n hp<=w2n top0<=w2n heap_limit).
{ exists top;split;[|exact(conj Alt Span)].
change(FLOOKUP(globals(state_frame en))(strlit "heap_ptr")=Some(ValWord top));rewrite FrEn;cbn[set_global set_globals globals state_frame set_clock set_locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact Hz]. }
pose proof(DelStep en u v Ncap OldEn DEn BEn HEn Ren OHen Cen Men Tn Kn Run2 Cu)as Qu.
destruct(ret_const _ _ _ _ Er)as(Mu & Gu & Du & Bu & _).
cbn[set_locals memory globals memaddrs be]in Mu,Gu,Du,Bu.
assert(Mt:memory t=memory u)by(rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);exact Mu).
assert(Gt:globals t=globals u)by(rewrite(f_equal(@globals 64 F)Frame:globals t=globals fin);exact Gu).
assert(Dt:memaddrs t=memaddrs u)by(rewrite(f_equal(@memaddrs 64 F)Frame:memaddrs t=memaddrs fin);exact Du).
assert(Bt:be t=be u)by(rewrite(f_equal(@be 64 F)Frame:be t=be fin);exact Bu).
exact(QEq u t Mt Gt Dt Bt Qu).
Qed.
Theorem jdel_hist_actual_gen2 {F}(Q:state 64 F->Prop) root(start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret:
mapped start ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->heap_ptr_at s hp ->aligned 3 hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord nj) ->w2n nj+1<dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached root start(function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->Q s ->
(forall(en u:state 64 F)v,w2n nj<journal_capacity ->journal_older_frame s en hp log ->memaddrs en=memaddrs s ->be en=be s ->
(exists top,heap_ptr_at en top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->owner_hist en tx log ->
FLOOKUP(globals en)journal_key=Some(ValWord(nj+n2w 1)%w) ->mapped en ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return v),u) ->FLOOKUP(globals u)journal_key=Some(ValWord(nj+n2w 1)%w) ->Q u) ->
Q t.
Proof.
intros Mst Rs OH Hs Al J Cap Cn Fit T K At Run Before After QEq Qs DelStep.
pose proof Rs as(hq & _ & _ & _ & Hq & _ & Lim & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq Hs Hq)as E;subst hq.
pose proof(path_mapped _ _ _ _ Mst At)as Ms.
destruct(jdel_records_with_arguments root start s t hp log nj tab ret Ms Hs Lim ltac:(lia)J Cap Cn T Al At Run)
as[Same|(top & z & fin & Site & Ev & Frame & Ncap & Span & Alt & Hz & RetZ & Older & Dz & Bz & Gz & PA)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exact(QEq s t(f_equal fst Same)(f_equal snd Same)Dt Bt Qs).
- apply(jdel_hist_gen2 Q s t bs pl rows n bo arr tx log builder msg fence first hp nj tab key ret Rs OH Ms Hs Cn Fit Before After Ncap);[|exact QEq|exact DelStep].
exists top,z,fin;refine(conj Ev(conj Frame(conj Span(conj Alt(conj Hz(conj RetZ(conj Older(conj Dz(conj Bz(conj Gz _)))))))))).
split;[exact(proj1(path_mapped _ _ _ _ Mst Site))|].
unfold has_word in *;rewrite(PA(strlit "t")ltac:(cbn;tauto)),(PA(strlit "key")ltac:(cbn;tauto)).
exact(conj T K).
Qed.
Import QbPL Qh4 Qtd Qd1 QMJ Qr1 Qbhx QbKZ QazT Qht Qauy Q88 Q7B Qb0.
Lemma w2n_add_small(a:word 64) k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intros B;rewrite<-(n2w_w2n a)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;exact B. Qed.
 
End QbdB.

Module QbPM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qab QAN Qri.
Import QxI Qac.
Import Qaw Qbl QbT Qbd.
Import QaQ QbK.

Import QCh Qbx QiS.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QaA Qwt.
Import QE8.
Import Qs3 QzF QsA.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QvM QCN Qoa.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import Q88 Q7B QEh Qam Qdi Qbi Qb0 Qht QnM QaH QiL QaE QQ Qj3.
Import QbVk.
Import QbdB QId QGv QG5 Qr1 Qar Qauy Qd1 Qko.
Local Opaque guest_table guestAst evaluate.
 
Definition marks_row {F}(s:state 64 F)(tx:word 64):=forall hp,heap_ptr_at s hp ->exists r,gas_cell s tx 24=Word(table_address r) /\truncate_row s hp r.






 


 


 


 
End QbPM.

Module QtD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg9 Qyb Qjr QhL Qay QgU Qcg QaN QA6 Qbh QbH.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qc7 QhE QaG Qmp Qaq.
Import QZ QY QaK QhP Qec QaS QaU Qbf QJ Qac QiH Qaw.
Import Qcm Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeP Qjf Qee QbL.
Import Qfd QaF QaO Qaj QeB Qim Qa4 Qiw QiD Qej.
Import Qf2 Qea Qel Qao Qbt Qan Qbg Qa7 Qab QhH Qe5 Qaf.
Import QdV Qir QbC Qag Qii QiR QdN Qhp Qbp Qm5 Qnf PlacedSites.
Import QpR QnR Qox Qg0 Qmu Qd6 Qa6 Qc0 QbA QpN RunInvCont Qov.
Import QeK QmA SiteEm QoI QoK QoN QpW Qic Qf3.
Import Qoh Qpa Qkj QnW QoQ Qot QiC Qiy QiJ QjU QcM QoR.
Import QlP HandlerFam3 QoF CoreSites2 Qon QoM Qkx Qm7 QlM Qjk CoreSites3.
Import Qnc QhC Qa8 QiG QoX Qax Qat QbP Qoz Qcj Qbq Qa9.
Import QoV Ql1 Qlc Qoe QhI QnF QgS QnV QdR QkJ Qls QjR.
Import Qpn Qoy QeF QdD Qa1 Qo5 Qjv QaT QaA Qdv Qom QkK.
Import Qta Qtf Qla QxO Qu6 Qbz Qyt QcK Qce QbR QG Qcl.
Import Qcx Qgg QAO QwS QAq QAD Qr6 QcU QAG QA5 QsR.
Import QrF Qs1 Qe8 Qcr Quy Qgt Qf9 QbF Qh2 QwW.
Import QvR Qwe Qwr Qsh Qp2 Qba QqL Qp9 Qd9 Qap.
Import QaV Qak QaP QbX Qbb QpH Qbc Qob Qpg QbS QbU QcF.
Import Qg4 Qdg Qmx Qc8 Qoi Qeo Qtr Qkk Qcb Qwg Qdx.
Import Qxu Qai Qnq Qh8 QfE QcL QeG Qxb QjK QbN.
Import QwE QeT Qes Qbm QgH QaH Qf1 Qq5 Qqv Qwn Qch QjE.
Import QAs Qx9 QAx Qne Qau Qpi QsM Qwc Qhe Qw2.
Import QxM QzW Qbn Qda Qdj QhS Qcs Qn7 QlF QaM QcY QlO.
Import QkI Qhb Qca QnT Qfg Qcn QtB QqR Qr7 QpQ Qr9.
Import QwN Qj8 QnX QnS QuU QxG QwO QxT Qg8 Qw1 QdT QqD.
Import Quu QvS QxH Qy0 Qo4 Qzs LowCells Qzz QzA Qy1 Qy6 Qi7.
Import QbE QyG QzP QyH Qh1 QuD QAp Qav QcI.
Import QdX QAW QAP QzX QAo QmE Qk7 QyM QA4 QA3 QcC.
Import Qd2 Qbd QbJ QbT Qas Qaz Qik Qbx Qeu Qky QaY Qfx.
Import QzR QxU Qb6 Qqx Qdu QfF Qcd Qbr Qbv Qoj Qn5 QtI.
Import QvB Qn6 Qmw QwG Qx1 QdH QnU QnO Qds Qdf Qcw QgA.
Import Qd7 Qtv Qdp Qv0 Qhw Qpx Qvc Qlp Qbe Qam Qhj QaR.
Import Qa3 QaJ Qa2 QvF Qrm Qws Qar QaD QbG QAU Qfp QeA.
Import QfV QfN QaL QbY Qfa QbI Qcz Qew Qfc QaZ Qa5 QcH.
Import QdF Qbw Qdl Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ.
Import QdU Qex Qfi Qc9 Qfm Qcp QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5.
Import QeV Qgc Qge Qf7 Qgf Qgn Qgl Qgm Qfr Qek Qgp Qgi.
Import Qc1 QfW QcT Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz Qgs.
Import Qb3 Qga Qfz QgG Qb1 Qgv Qdr Qgk QgD QfQ QgE QgI.
Import Qgw QdY QeO Qb2 Qgr Qc4 QcV QdM QeH Qet QdC Qe0.
Import QaE Qbj Qcq QcO QaX Qey Qgx QeL Qfk Qb8 Qil Qe9.
Import QcB QcX Qe3 Qff Qia Qfy QjM QcJ QqA QbQ QAV Qk9.
Import QAt QqO.
Import Qlb.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QAT QBs QBH QBo QCv QC3.
Import QBZ QCD QvC QCF QC4 QCG QDf.
Import QkS QDr Qpl QCE QC2 QDb.
Import QnL QCs QCr QC1 Qjo QkW QiT QbV Qkq Qdy QBn.
Import QeU QkU QgP QdS Qhn QaB QjG Qiv Qig Qkn Qhc.
Import QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG Qg7 Qez Qgb.
Import Qj6 QiY QlD Qkp QaI QeR QdQ QkV QaC Ql5 Qmv.
Import Qa0 Qd0 Qci Qld QjD Qjh Qer QlZ QlT Qk5 Qmj.
Import Qmi QmW Qml Qmr Qmn QhJ QmI Ql8 Qj0 Qeh Qmo QlJ.
Import QhA QkZ Qlz QmC QlW QjY Qmq Qny QlE Qnm QnD.
Import QnE QnH QmL QkM Qie Qit Qkr Qjl Qjs QlS Qtt QlA.
Import Qih Qsd Qsr QgY QbM Qs0 Qsl QtG Quh QuP.
Import QBy QBE QrH QBQ QlU QBG QCf QDc QlQ QhT QCK QDp.
Import Qj4 Qco QeX Qck QgN QeQ Qcy Qcv QkN QbD Qfe.
Import QgO Qlq Qm3 Qnb QhX QcD Qk0 Qjb QeZ QoL Qn3 Qu1.
Import QmX QmV Qns Qhk Qrj QrJ QpL QdK Qem Qqd Qpd.
Import QDK QDF.
Import QCX Qtq Qs9 QDg QDq Qlv QCj QBI Qmh QDh QmS.
Import QhN Qlx Qsp Qux QlG.
Import QDL Qlt.
Import Parameters SourceSemantics.
Import option.
Import QCL QoW QCd Qdb QBg QA1 QAu Qzp Qtu QAL Qo7 Qly.
Import Qbs Qyz QuR Qut QA0 Qcc QsE QCJ Qjt Qli QtQ Qq1.
Import Qvu Qzm QCp QCS QsF Qsv.
Import QrQ Qx5 QCI QdF QcT QmS Qbb QhN Qlt QDM.
Import QhY QfZ Qjc Qgd QjC Qj9 Qka QhF Qe7 Qcf.
Import QcE QcS Qib Qfq QhO Qg3 QeN Qkb Qg2 QjQ Qkg Qeb.
Import Qgh QiK QjN Qkh Qki QjS Qei Qe4 QcQ.
Import Qdt QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 Qll QmO QkP Qj1 Qrb QjB Qqh Qi8 Qod QiS.
Import Qt7 Qpq Qww QwK QwL QwQ Qwq Qwl QDP.
Import Qno QqQ Qc1.
Import QsP QrZ Qrv QpC.
Import Qy7 QDX.
Import QDG Qnd Ql4 QnQ Qjg QDs LinRel Qxi Qvs QwT Qx2 LinDom.
Import Qyp Qzk QDi.
Import QD8 Quv Qr5 QBh Qlv.
Import ZArith.
Import QsC QiV Qq3 Qyf Qyv Qwz QyW QzZ QAI QjT QqF QxV.
Import QeM Qm9 QrI Qu5 QCw QBC RmdEffect ShaEffect.
Import QD9.

Import QDY QCB Qlt Qno QqQ Qc1 Qpl.
Import Qvb Qyk Qx7 Qma QCu QDx QmK Qv8 Qp3 QyQ Qoo.
Import Qpv QyB Qyw QC5 QA2 QCU Qyg QDy QCT QDz QyR.
Import QDS QBP Qqy QAB QDR QtV QDE QDa QEa.
Import Qn8 Qui QD3 QEb QCM QEl Qyd QEp QpS QEc.
Import QoW Qg9 Qla QjR Qcj Qa9 Qdv Qo4.
Import QcE QlB Qn0 Qji QjP QcS Qad QaD Qi1 Qgy Qdw Qdt QY.
Import Qdg Qmx QaW Qay Qbo QcM.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxN Qlr.
Import QN QQ Qa9 QJ Qan QU QaH Qos Qfw Quw QaE Qae Qat QdD Qa8 Qa1 Qha QcP Qbn Qbp Qag QxI Qhq QkW QlQ QdR Qn8 Qdv Qcj Qt6 QZ Qjg.
Import alignment.

Import Qdi QbU QlG QeF QaG QdD Qap.
Import QnM QeB QhI QkJ Qjv Qau Qaj QhC Qa8 Qbp.
Import QxN QEd Qa3 Qvq.
Import Qxe QBi QAe Qvo QxW Qc6 QbE Qaw Qaq Qjk Qay Qbh QBJ QuH QN Qsc QgW QaR QaJ Qas Qa7 Qbv QaE.
Open Scope N_scope.
Import QBR Qwj Qzx QDj Qzn Qvq Qau Qf8 Qph Qog Qa8 Qt6 Qqf.
Import QsQ Qxe QxW Qsc QpS Qdb Qlr QZ Qas QgW.
Import QFG QBc QFb Qa9 QaB QzJ QcR QCi QB8 QCq Qab QAN Qri.
Import QxI Qac.
Import Qaw Qbl QbT Qbd.
Import QaQ QbK.

Import QCh Qbx QiS.
Import Qhq QyA QAH Qxh QfL Qbb Qah QuG QFc QqG QaA Qwt.
Import QE8.
Import Qs3 QzF QsA.
Import QF0 QyI.
Import QGC.
Import Qa2 QaD Qh3.
Import Qyh.
Import QC6 QxA QzS QlK.


Import QEY QGu Qbe.
Import QGO.
Import QG4 QDT QBW.
Import QAC Qtd QzY.
Import QF5 QHk.
Import QzL QGL Qjq.
Import QFf Qfw QlH.
Import QGM QHl QBA Qos Qag.
Import QGT QiX Qlw Qh4 QaG.
Import QH9 QHo QHb QG8 QoH.
Import Qdl QaJ Qb9 QaR Qpq.
Import QvM QCN Qoa.
Import QIv Qv2 Qw7 Qwp QIB QkW QuH QFN.
Import Q88 Q7B QEh Qam Qdi Qbi Qb0 Qht QnM QaH QiL QaE QQ Qj3.
Import QbVk.
Import QbdB QId QGv QG5 Qr1 Qar Qauy Qd1 Qko.
Import QbPM.
Local Opaque guest_table guestAst evaluate.
 
Definition linked_slot {F}(s:state 64 F)(base:word 64)(off:N):=forall hp,heap_ptr_at s hp ->exists r,gas_cell s base off=Word(table_address r) /\truncate_row s hp r.
Definition linked_rows {F}(s:state 64 F)(bs tx msg:word 64):=linked_slot s bs 72 /\linked_slot s tx 24 /\linked_slot s msg 152 /\linked_slot s msg 160.


Lemma bs72_in_items {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
gas_cell s bs 72=Word(table_address r0) ->reusable_instance_ready s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & _ & _ & Gr & _).
unfold block_rows in Bl.
inversion Bl as[|a0 y0 l0 m0 R0 B1];subst;inversion B1 as[|a1 y1 l1 m1 R1 B2];subst;inversion B2 as[|a2 y2 l2 m2 R2 B3];subst;
inversion B3 as[|a3 y3 l3 m3 R3 B4];subst;inversion B4 as[|a4 y4 l4 m4 R4 B5];subst;inversion B5 as[|a5 y5 l5 m5 R5 B6];subst;
inversion B6 as[|a6 y6 l6 m6 R6 B7];subst;inversion B7;subst.
assert(I6:List.In y6((y0::y1::y2::y3::y4::y5::[y6]++fresh)++warm))by(cbn;tauto).
pose proof(proj2(proj1 R6))as S6;change(gas_cell s bs 72=Word(table_address y6))in S6;rewrite S6 in S;injection S as E0.
rewrite(reusable_address_unique s hp hp r0 y6 Rd(proj1(proj1 Gr y6 I6))(eq_sym E0));exact I6.
Qed.
Lemma msg_in_items {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[152;160] ->
gas_cell s msg off=Word(table_address r0) ->reusable_instance_ready s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay Io S Rd;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wl & Gr & _).
unfold message_access_rows in Wl.
inversion Wl as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
assert(I0:List.In y0((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
assert(I1:List.In y1((old++fresh)++[y0;y1]))by(apply in_or_app;right;cbn;tauto).
cbn[List.In]in Io;destruct Io as[<-|[<-|[]]].
- pose proof(proj2(proj1 R0))as S0;change(gas_cell s msg 152=Word(table_address y0))in S0;rewrite S0 in S;injection S as E0.
rewrite(reusable_address_unique s hp hp r0 y0 Rd(proj1(proj1 Gr y0 I0))(eq_sym E0));exact I0.
- pose proof(proj2(proj1 R1))as S1;change(gas_cell s msg 160=Word(table_address y1))in S1;rewrite S1 in S;injection S as E0.
rewrite(reusable_address_unique s hp hp r0 y1 Rd(proj1(proj1 Gr y1 I1))(eq_sym E0));exact I1.
Qed.
 
Definition linked_slots(bs tx msg:word 64):list(word 64*N*N):=[(bs,72,80);(tx,24,72);(msg,152,176);(msg,160,176)].
Lemma linked_slot_in_items {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm base off len r0:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In(base,off,len)(linked_slots bs tx msg) ->
gas_cell s base off=Word(table_address r0) ->reusable_instance_ready s hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Rd;cbn[linked_slots List.In]in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as <- <- <-.
- exact(bs72_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0 Lay S Rd).
- exact(tx_slot_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 24 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(msg_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 152 r0 Lay ltac:(cbn;tauto)S Rd).
- exact(msg_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 160 r0 Lay ltac:(cbn;tauto)S Rd).
Qed.


 
Theorem linked_slot_keep {F}(s t:state 64 F) base off len hp stop:linked_slot s base off ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->off+8<=len ->w2n base+len<dimword 64 ->
(forall a,contained_word base len a ->memory t a=memory s a) ->
(forall r b l a,gas_cell s base off=Word(table_address r) ->truncate_row s hp r ->instance_segments r b l ->contained_word b l a ->memory t a=memory s a) ->
linked_slot t base off.
Proof.
intros Ls H Pt Le D B Lo Fit Kb Kr hq Hq.
pose proof(heap_fold t stop hq Pt Hq)as Eq;subst hq.
destruct(Ls hp H)as(r & S & Tr);exists r;split.
- unfold gas_cell in *;rewrite Kb;[exact S|].
unfold contained_word;rewrite(w2n_add_small base off ltac:(lia));lia.
- apply(truncate_row_raise_bound t hp stop r);[|exact Le].
apply(truncate_row_segments s t hp r Tr D B);intros b l cell Sg C;exact(Kr r b l cell S Tr Sg C).
Qed.
 


 
End QtD.

Module Q1C.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7A Qcm Qbl Q4w QRK QbZ QdH Qaw QbJ Qas QmE QFk Qk3 Qxk Qa7 Qr6 Qbz QcU Qbh QaS Qh1 Qd9 Qcv Qeu Qba Qap QbF Qai QaA Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qak Qav QY Qbk QZ Qbn QaY Qpw QaD.
Import QoG.
Import QZ8 Q6v Qact.
Open Scope N_scope.
Import Qad QadZ Qxc Qb9 Qbw Qcf QaD QZ Qbk.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
 
Theorem system_process_warm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper tx log buf address fence first ak hpP,
reached body sys message_wrapper wrapper /\reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\lower<=clock mid /\
has_word process(strlit "msg")msg /\empty_message process msg te /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
empty_rollback_fields process tx log address /\
leaf_table_slot process msg 152 first /\leaf_table_slot process msg 160 ak /\
root_known_empty process first /\root_known_empty process ak /\
heap_ptr_at process hpP /\w2n msg+176<=w2n first /\w2n first+88<=w2n ak /\w2n ak+88<=w2n hpP.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_with_empty_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & Fields) & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_rollback_packet_reservation wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) Fields R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Reservation & Pc & Finish).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
destruct(initialized_warm_pair input ctxt s0 k call msg lower D Full U P Time Msg)as(tab & ak & stop & S152 & S160 & WBase & WLow & WGap & Old & New).
assert(Etab:tab=first).
{ destruct S152 as(_ & C1);destruct First as(_ & C2);rewrite C1 in C2;injection C2 as E0;exact E0. }
subst tab.
destruct Old as(ks & ns & ord & half & _ & _ & EmptyAa & _).
destruct New as(Hstop & _ & (AkLo & AkHi) & (ks2 & ns2 & ord2 & half2 & _ & _ & EmptyAk & _)).
destruct Prefix as[Hb Ha _ Sp _ _ Dom _ Keep].
assert(Ep:packet=stop).
{ change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Hb.
unfold heap_ptr_at in Hstop;rewrite Hb in Hstop;injection Hstop as E0;exact E0. }
subst stop.
assert(Cell:forall off,off+8<=176 ->gas_cell process msg off=gas_cell call msg off).
{ intros off Lo0;unfold gas_cell;rewrite Keep;[reflexivity|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(Root:forall t,w2n t+88<=w2n packet ->root_known_empty call t ->root_known_empty process t).
{ intros t Fit0 E0;unfold root_known_empty,gas_cell in *;rewrite Keep;[exact E0|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
exists process,mid,frame,msg,te,wrapper,tx,log,buf,address,fence,first,ak,top.
split;[exact E|split;[exact Process|split;[exact Body|split;[|split;[exact Name|split;[exact Empty|split;[exact Pg|split;[exact W|split;[exact Preserved|]]]]]]]]].
- pose proof(reached_return_time _ _ _ _ Process)as T0;rewrite R,Body in T0;cbn[snd]in T0.
rewrite system_tail_shape in Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
rewrite evaluate_eqn in Skip;injection Skip as <-.
pose proof(evaluate_clock _ _ _ _ Tail)as L0;change(clock last<=clock returned)in L0;lia.
- split;[exact FirstAtProcess|split;[split;[rewrite Dom;exact(proj1 S160)|unfold gas_cell in *;rewrite(Cell 160 ltac:(lia));exact(proj2 S160)]|]].
split;[exact(Root first ltac:(lia)EmptyAa)|split;[exact(Root ak ltac:(lia)EmptyAk)|]].
split;[exact Ha|split;[exact WLow|split;[exact WGap|lia]]].
Qed.
Import QadJ QeC Qaw.
 


Import Qae Qd3 Qa9 QaI QaS QgN Qco QhE QgC QaG Qaj QbH QaA Q8z Qag Qau QJ Qaa Qcv Qbn QaC.
Example child_tail_shapes:process_child_tail=Seq panLang.Skip(Seq preparation prepared) /\
prepared=Seq panLang.Skip(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq snapshot_store process_launch_tail)) /\
FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)).
Proof. repeat split;vm_compute;reflexivity. Qed.
 
Theorem child_tail_launch {F}(after t:state 64 F) ret rec:
code after=guest_table ->FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(process_child_tail,after)=(Some(panSem.Return ret),t) ->
(exists r u,evaluate(preparation,after)=(Some r,u)) \/
exists t1 launch last,evaluate(preparation,after)=(None,t1) /\
reached process_child_tail after process_launch_tail launch /\evaluate(process_launch_tail,launch)=(Some(panSem.Return ret),last) /\
(forall a,a<>(rec+n2w 24)%w ->memory launch a=memory t1 a) /\globals launch=globals t1 /\memaddrs launch=memaddrs t1 /\be launch=be t1.
Proof.
intros C Cur Run.
destruct child_tail_shapes as(Sh1 & Sh2 & Fsnap).
pose proof(eq_rect _(fun q=>reached process_child_tail after q after)(reached_root process_child_tail after)_ Sh1)as R0.
rewrite Sh1 in Run.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Run)as(a0 & Skip0 & Run1).
pose proof(reached_child _ _ _ _ _ _ R0(seq_right_run _ _ _ _ Skip0))as R1.
rewrite evaluate_eqn in Skip0;injection Skip0 as <-.
rewrite evaluate_eqn in Run1;cbn[evaluate_body]in Run1;rewrite fix_clock_evaluate in Run1.
destruct(evaluate(preparation,after))as[[r|]t1]eqn:Prep;[left;exists r,t1;reflexivity|right].
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Prep))as R2.
assert(Ct1:code t1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Prep)C).
assert(Cur1:FLOOKUP(globals t1)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(normal_preparation_keys after t1 C Prep _(or_intror eq_refl));exact Cur).
rewrite Sh2 in Run1;pose proof(eq_rect _(fun q=>reached process_child_tail after q t1)R2 _ Sh2)as R2'.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Run1)as(a1 & Skip1 & Run2).
pose proof(reached_child _ _ _ _ _ _ R2'(seq_right_run _ _ _ _ Skip1))as R3.
rewrite evaluate_eqn in Skip1;injection Skip1 as <-.
destruct(returning_local_binding _ _ _ _ _ t1 t ret Run2)as(b & ls & rt & v & mid & last & En & G & Edge & Tail & Et).
pose proof(reached_child _ _ _ _ _ _ R3(lchild_child _ _ _ _ Edge))as R4.
destruct En as(vs & Args & L & _).
pose proof(returning_bind_shape _ _ _ _ t1 t ret vs b ls rt v mid Run2 Args L G)as Shp.
destruct(shaped_one v Shp)as(w0 & Ev0).
unfold lookup_code in L;rewrite Ct1,Fsnap in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals(FEMPTY |++ [])(dec_clock t1))mid _ Ct1 G)as Dm.
destruct(evaluate_invariants _ _ _ _ G)as(Dd & _ & Bb & _).
lazymatch type of Tail with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Gn1:globals n1=globals t1)by exact(f_equal snd Dm).
assert(Mn1:memory n1=memory t1)by exact(f_equal fst Dm).
pose proof(fun Hf=>returning_sequence _ _ n1 last ret Hf Tail)as RS;destruct(RS eq_refl)as(launch & St & Rest).
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ St))as R5.
assert(Ea:eval n1(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gn1;exact Cur1).
assert(Ew:eval n1(Var Local(strlit "snapshot"))=Some(ValWord w0)).
{ unfold n1;cbn[eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[rewrite Ev0;reflexivity|exfalso;exact(Ne eq_refl)]. }
destruct(stored_word _ _ _ _ _ _ Ea Ew St)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ St)as(_ & Gs).
destruct(evaluate_invariants _ _ _ _ St)as(Ds & _ & Bs & _).
exists t1,launch,last;split;[reflexivity|split;[exact R5|split;[exact Rest|split;[|split;[|split]]]]].
- intros a Na;rewrite(Keep a Na),Mn1;reflexivity.
- rewrite Gs;exact Gn1.
- rewrite Ds;exact Dd.
- rewrite Bs;exact Bb.
Qed.

 
End Q1C.

Module Q55.
Import Qg5 Qbe QbG QY QcS QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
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
Import QgW QeL QbK Qcm Qar Qam QaH Qa2 Qaw QaX QwD QcE Qe7.
Local Opaque guest_table guestAst evaluate.
 
Definition seg_kept {F}(s t:state 64 F)(r:table_instance):=forall b len x,instance_segments r b len ->contained_word b len x ->memory t x=memory s x.
Lemma read_ready_instance {F}(s:state 64 F)hp r:instance_ready s hp r ->read_table_instance s(table_address r)=r.
Proof.
destruct r as[tab size lanes [ks ns ord half]];intros(_ & _ & _ & Min & _ & _ & _ & _ & Shape).
assert(LH:exists pos next,insertion_table_layout s tab ks ns ord pos size(8*lanes)(2*half) /\node_header s tab(n2w 0)next(2*half)(8*lanes)).
{ destruct Shape as[(Lay & Head & _)|(pos & next & ((Lay & Head) & _) & _)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Head). }
destruct LH as(pos & next & Lay & Head).
destruct Lay as((HR & NR & OR) & KL & KN & P & W & (_ & Len) & (_ & Str) & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
pose proof(proj2(Head 80 (n2w(2*half))ltac:(auto)))as Cap.
unfold read_table_instance,read_table_word;cbn[table_address];rewrite Len,Str,Keys,Nodes,Order,Cap.
cbn[theWord];change(w2n heap_limit)with 2952790016 in OR.
assert(Bounds:size<dimword 64 /\8*lanes<dimword 64 /\2*half<dimword 64).
{ change(dimword 64)with 18446744073709551616;nia. }
rewrite !w2n_n2w;repeat rewrite N.mod_small by lia.
replace(8*lanes/8)with lanes by lia;replace(2*half/2)with half by lia;reflexivity.
Qed.
Lemma ready_same_reusable {F}(s:state 64 F)hp h q r:instance_ready s hp q ->reusable_instance_ready s h r ->table_address q=table_address r ->q=r.
Proof. intros A B E;rewrite<-(read_ready_instance s hp q A),<-(read_reusable_instance s h r B);now rewrite E. Qed.
 
Definition warm_member {F}(s:state 64 F)(msg:word 64)(r:table_instance):=exists off,(off=152 \/off=160) /\gas_cell s msg off=Word(table_address r).
 



 
Lemma add_small_w(a:word 64) k:w2n a+k<dimword 64 ->w2n(a+n2w k)%w=w2n a+k.
Proof. intro H;unfold word_add;rewrite !w2n_n2w;rewrite (N.mod_small k) by lia;apply N.mod_small;exact H. Qed.
Lemma nodup_app_apart {A}(l1 l2:list A) a:List.NoDup(l1++l2) ->List.In a l1 ->List.In a l2 ->False.
Proof.
induction l1 as[|x l IH];cbn;[tauto|].
intros N I J;apply NoDup_cons_iff in N as[Nx Nl];destruct I as[<-|I];[apply Nx;apply in_or_app;right;exact J|exact(IH Nl I J)].
Qed.
Definition tracked {F}(s:state 64 F)msg r:=warm_member s msg r /\read_table_instance s(table_address r)=r /\
w2n(table_address r)+88<=w2n(array_keys(table_arrays_at r)).
Lemma tracked_in_warm {F}(s:state 64 F)msg hp owns L warm r:
List.Forall2(represents_block_row s msg)message_access_rows warm ->instance_group s hp owns L ->(forall q,List.In q warm ->List.In q L) ->
tracked s msg r ->List.In r warm.
Proof.
intros Warm Group Sub((off & Off & Wslot) & Rd & _).
assert(Wm:exists q,List.In q warm /\table_address q=table_address r).
{ unfold message_access_rows in Warm.
inversion Warm as[|a0 y0 l0 m0 R0 W1];subst;inversion W1 as[|a1 y1 l1 m1 R1 W2];subst;inversion W2;subst.
destruct Off as[->| ->].
- exists y0;split;[cbn;tauto|].
pose proof(proj2(proj1 R0))as S0;change(gas_cell s msg 152=Word(table_address y0))in S0;rewrite S0 in Wslot;injection Wslot as E0;exact E0.
- exists y1;split;[cbn;tauto|].
pose proof(proj2(proj1 R1))as S1;change(gas_cell s msg 160=Word(table_address y1))in S1;rewrite S1 in Wslot;injection Wslot as E0;exact E0. }
destruct Wm as(q & Iq & Eq).
pose proof(read_ready_instance s hp q(proj1(proj1 Group q(Sub q Iq))))as Rq.
rewrite Eq,Rd in Rq;rewrite Rq;exact Iq.
Qed.
Lemma tracked_keep {F}(s t:state 64 F)msg r:
tracked s msg r ->seg_kept s t r ->(forall off,off=152 \/off=160 ->gas_cell t msg off=gas_cell s msg off) ->tracked t msg r.
Proof.
intros((off & Off & W) & Rd & Lo) Kept Msg.
split;[exists off;split;[exact Off|rewrite(Msg off Off);exact W]|split;[|exact Lo]].
assert(Cell:forall o,o+8<=88 ->gas_cell t(table_address r)o=gas_cell s(table_address r)o).
{ intros o Ho;unfold gas_cell;apply(Kept(table_address r)88);[unfold instance_segments,array_segments,table_segment;left;split;reflexivity|].
pose proof(w2n_lt(array_keys(table_arrays_at r))).
unfold contained_word;rewrite add_small_w by lia;lia. }
rewrite<-Rd at 2;unfold read_table_instance,read_table_word;rewrite !Cell by lia;reflexivity.
Qed.
 
Theorem record_set_tracked {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) o row tab key value ret r:
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->o<>warm_fields ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
tracked s msg r ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->seg_kept s t r.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member NotWarm Slot M T K V Fit Query Tr Run.
pose proof(tracked_in_warm s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I) Tr)as Iw.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\List.In item(old++fresh) /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record];[| |exfalso;exact(NotWarm eq_refl)].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|split;[apply in_or_app;left;apply in_or_app;right;left;reflexivity|exact Binding]].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|split;[apply in_or_app;right;apply in_or_app;right;left;reflexivity|exact Binding]]. }
destruct Sel as(pre & item & post & ListEq & Iitem & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Nw:table_address r<>table_address item).
{ intros E;rewrite map_app in Unique;apply(nodup_app_apart _ _ (table_address r) Unique);[rewrite E;apply in_map;exact Iitem|apply in_map;exact Iw]. }
assert(IqG:List.In r(pre++item::post))by(rewrite<-ListEq;apply in_or_app;right;exact Iw).
rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(Ir:List.In r(pre++post)).
{ apply in_app_or in IqG as[I|[E0|I]];[apply in_or_app;left;exact I|exfalso;apply Nw;rewrite E0;reflexivity|apply in_or_app;right;exact I]. }
intros b len x Sg C;apply(Keep b len x);[right;exists r;exact(conj Ir Sg)|exact C].
Qed.
End Q55.

Module QadK.
Import Qas.
Import Qbd Q1z Qaw Qam.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa QG Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY Qat QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr QaA Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG.
Import alignment.
Import QbT QeL.
Import QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qcx QcB QcX Qe3 Qff Qcb Qb6 Qia.
Import Qfy.

Import Qeb Qei.
Import Qe7 Qfq Qe4 Qgh QcE QhF Qt2.
Import QcS Qcf Qe8 QaC QmU QmF Qi2 QeN.
Import Qbx QeZ Qp5.
Import Qqk.
Import Qfe Qhk Qs2 QcU.
Import Qba QOO QEk Qbp QcP QqB Qcv Qbn Qfx.
Import QFp Qi9.
Import QXa QIR.
Import Qxp Qqg.
Import QSR.
Import QVT.
Import Qa7.
Import Qyy.
Import QGl.
Import Qx6 Qou Qhw.
Import QES Q4b QhD Qe2.
Import QvF.
Import QM6 Qul QGg Qr4 QvU QsV.
Import QI1 QUO QTb.
Import Qvy Q8f.

Import Qaml.
Import QbK Qar Qcm QgW Qdp QjZ Qbj Qbe QfB Qa8.
Import Q55.

 
Lemma tracked_same_memory {F}(s t:state 64 F)msg r:memory t=memory s ->tracked s msg r ->tracked t msg r.
Proof. intros E;unfold tracked,warm_member,read_table_instance,read_table_word,gas_cell;rewrite E;exact(fun T=>T). Qed.
Lemma group_apart {F}(s:state 64 F)bs tx msg fence first owns r:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->
exists hp,heap_ptr_at s hp /\instance_ready s hp r /\apart_from owns r.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Tr.
pose proof(tracked_in_warm s msg hp owns _ warm r Warm Group ltac:(intros q I;apply in_or_app;right;exact I) Tr)as Iw.
exists hp;split;[exact H|exact(proj1 Group r(in_or_app _ _ _(or_intror Iw)))].
Qed.
Lemma seg_apart_kept {F}(s t:state 64 F)bs tx msg fence first owns r b0 len0:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->owns b0 len0 ->
(forall a,w2n a+8<=w2n b0 \/w2n b0+len0<=w2n a ->memory t a=memory s a) ->seg_kept s t r.
Proof.
intros G Tr O Out;destruct(group_apart s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;apply Out;destruct(Ap b0 len0 b len O Sg)as[L|L];unfold contained_word in C;[right|left];lia.
Qed.
Lemma seg_low_kept {F}(s t:state 64 F)bs tx msg fence first owns r:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->owns(n2w 88)(w2n bs+80-88) ->
(forall hp,heap_ptr_at s hp ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory t x=memory s x) ->seg_kept s t r.
Proof.
intros G Tr O Low;destruct(group_apart s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;pose proof(instance_span s hp r b len Rd Sg)as(Lo & Hi).
pose proof(proj1 Rd)as Base;unfold sourceBase in Base.
unfold contained_word in C;apply(Low hp H);destruct(Ap _ _ b len O Sg)as[L|L];change(w2n(n2w 88:word 64))with 88 in L;lia.
Qed.
Lemma tracked_step {F}(s t:state 64 F)msg r:
tracked s msg r ->seg_kept s t r ->w2n msg+176<=dimword 64 ->(forall a,contained_word msg 176 a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros Tr K Fit Msg;apply(tracked_keep s t msg r Tr K);intros off Off;destruct Off as[->| ->];unfold gas_cell;apply Msg;
unfold contained_word;rewrite add_small_w by lia;lia.
Qed.
Lemma owning_msg_fit {F}(s:state 64 F)bs tx msg fence first owns:
message_tables_owning s bs tx msg fence first owns ->w2n msg+176<=dimword 64 /\w2n tx+72<=w2n msg.
Proof. intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & _);pose proof(w2n_lt first);lia. Qed.

Lemma mark_tx_seg {F}(s t:state 64 F) bs tx msg fence first (owns:word 64->N->Prop) row key name r:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
List.In row tx_rows ->has_word s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
tracked s msg r ->evaluate(mark_read_call (record_offset row) name,s)=(None,t) ->seg_kept s t r.
Proof.
intros M G Member Key Fit Query Tr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) name tx (table_address item)key (proj1 M) Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(state_frame en)msg r);rewrite Entry;exact Tr).
pose proof(record_set_tracked en fin bs tx msg fence first owns transaction_fields row (table_address item) key (n2w 1) rv r Ge Member ltac:(discriminate) Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma block_read_seg {F}(s t:state 64 F) bs tx msg fence first (owns:word 64->N->Prop) addr ret r:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,query_words addr 20 a ->exists b len,owns b len /\contained_word b len a) ->has_word s(strlit "addr")addr ->
tracked s msg r ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->seg_kept s t r.
Proof.
intros M G Fit Query Addr Tr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:gas_cell en bs(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)bs(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Te:tracked en msg r)by(change(tracked(state_frame en)msg r);rewrite Entry;exact Tr).
pose proof(record_set_tracked en fin bs tx msg fence first owns block_fields row (table_address item) addr (n2w 1) rv r Ge Member ltac:(discriminate) Se Me T K V Fit Query Te Body)as Kf.
intros b len x Sg C;change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry;exact(Kf b len x Sg C).
Qed.
Lemma code_key_seg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) r:
mapped s ->message_tables_owning s bs tx msg fence first owns ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->tracked s msg r ->evaluate(mark_read_call 40 "k",s)=(None,t) ->seg_kept s t r.
Proof.
intros M G addr Fit Key Tr Run;set(row:=Build_record_table 40 52 56 8).
refine(mark_tx_seg s t bs tx msg fence first owns row addr "k" r M G ltac:(unfold row,tx_rows;cbn[List.In];tauto) Key ltac:(change(w2n addr+52<=dimword 64);lia) _ Tr Run).
intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
Theorem code_return_seg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ret r:
let buf:=block_key_address bs in mapped s ->message_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
tracked s msg r ->evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->seg_kept s t r.
Proof.
intros buf M G Buf Lo Floor Tr Run.
pose proof(owning_msg_fit s bs tx msg fence first owns G)as(MsgFit & MsgAbove).
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- intros b len x _ _;now rewrite(f_equal fst Data:memory t=memory s).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(owned_message_same_data s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(f_equal fst Before:memory en=memory s)as MemEn.
pose proof(tracked_same_memory s en msg r MemEn Tr)as Te.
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
pose proof(owned_message_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0 (conj Lo Floor) Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0;
assert(Kz:seg_kept entry z r)by(apply(seg_apart_kept entry z bs tx msg fence first owns r buf 64 Ge0 Te ltac:(apply Cover;left;apply active_key_region));
intros a Hor;apply Around;destruct Hor;[left|right];lia);
assert(Tz:tracked z msg r)by(apply(tracked_step entry z msg r Te Kz MsgFit);intros a C;apply Around;right;unfold contained_word in C;lia)
end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
assert(Tu:tracked u msg r)by exact Tz.
pose proof(code_key_seg u mid bs pl rows n bo arr tx log builder msg fence first owns Cover r Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Tu Write)as Km.
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem.
intros b0 len x Sg C;rewrite Mem,(Km b0 len x Sg C);change(memory z x=memory s x);rewrite(Kz b0 len x Sg C);exact(f_equal(fun m=>m x)MemEn).
Qed.
Lemma witness_return_old input ctxt s0 k sys en last lower bs tx msg fence first (owns:word 64->N->Prop) rv h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
heap_ptr_at en h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory last x=memory en x.
Proof.
intros D start Sys Site U P G Floor Run Time Hh x L Hx;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & BsFit & TxFit & F0 & F1 & F2 & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Hh,Hp;rewrite Hh in Hp;injection Hp as <-.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last h nib x lower rv D At Hh Hi Hx Nib);try assumption;lia.
Qed.
Theorem witness_return_seg input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) rv r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning en bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
tracked en msg r ->seg_kept en last r.
Proof.
intros D start Sys Site U P G Floor Run Time Tr.
apply(seg_low_kept en last bs tx msg fence first owns r G Tr);[apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto|].
intros h Hh;exact(witness_return_old input ctxt s0 k sys en last lower bs tx msg fence first owns rv h D Sys Site U P G Floor Run Time Hh).
Qed.
Lemma seg_below_kept {F}(s t:state 64 F)bs tx msg fence first owns r:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->
(forall hp,heap_ptr_at s hp ->forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->seg_kept s t r.
Proof.
intros G Tr Low;destruct(group_apart s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;pose proof(instance_span s hp r b len Rd Sg)as(Lo & Hi).
unfold contained_word in C;apply(Low hp H);lia.
Qed.
Lemma tracked_owned {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) r:
message_tables_owning s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->
tracked s msg r ->seg_kept s t r ->(forall a,framed_table_word owns a ->memory t a=memory s a) ->tracked t msg r.
Proof.
intros G Reg Tr K W;apply(tracked_step s t msg r Tr K(proj1(owning_msg_fit s bs tx msg fence first owns G)));intros a C.
apply W;exact(proj1(message_external_region s bs tx msg fence first owns a G Reg(or_introl C))).
Qed.
Theorem block_lookup_seg input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
tracked st msg r ->seg_kept st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv LocalSite (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- intros b len x _ _;change(memory(state_frame last)x=memory st x);now rewrite Eq.
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(state_frame en)msg r);rewrite Entry;exact Tr).
pose proof(block_read_seg en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(owned_mark_message_block_read_words en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
pose proof(tracked_owned en fin bs tx msg fence first owns r MarkG(Cover _ _ (or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(state_frame before)msg r);rewrite Next;exact Tf).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(reached_return_time _ _ _ _ SysW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(witness_return_seg input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia) Tb)as K2.
intros b len x Sg C;change(memory(state_frame last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(state_frame before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(state_frame en)x=memory st x);now rewrite Entry.
Qed.
Theorem ext_code_seg input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
tracked ex msg r ->seg_kept ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _ (or_intror(conj eq_refl eq_refl)))as Reg.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(state_frame mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(mark_tx_seg mark after bs tx msg fence first owns row target "addr" r Mm Gm (or_introl eq_refl) Addr Fit Query Tm Mark)as K1.
destruct(owned_mark_message_transaction_words mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & Wa).
pose proof(tracked_owned mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>dispatch_recipient_word dispatch msg a \/older_witness_word start bs a).
assert(Obs:forall a,protected a ->framed_table_word owns a).
{ intros a [Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G
(Cover _ _ (or_intror(conj eq_refl eq_refl))) (forget_recipient_order _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+ apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:message_tables_owning result bs tx msg fence first owns /\(forall a,protected a ->memory result a=memory after a) /\seg_kept after result r).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|split;[intros a _;change(memory(state_frame result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(state_frame result)x=memory after x);now rewrite Hit]].
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(state_frame m)msg r);rewrite Fm;exact Ta).
pose proof(mark_tx_seg m z bs tx msg fence first owns row target "addr" r M2 G2 (or_introl eq_refl) A Fit Query T2 W)as K2.
destruct(owned_mark_message_transaction_words m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & Wz).
pose proof(tracked_owned m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
pose proof(block_lookup_seg input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(dispatch_block_lookup_words_with_older input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time)as(End & Wb & Earlier).
split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End|split].
+ intros a O;change(memory(state_frame result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(state_frame m)a=memory after a);now rewrite Fm.
+ intros b len x Sg C;change(memory(state_frame result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(state_frame m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr & Wr & K5).
assert(Tr5:tracked result msg r).
{ apply(tracked_step after result msg r Ta K5(proj1(owning_msg_fit _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & MsgBase & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
assert(K6:seg_kept result lookup r).
{ apply(seg_below_kept result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(tracked_step result lookup msg r Tr5 K6(proj1(owning_msg_fit _ _ _ _ _ _ _ Gr)));intros a C;unfold contained_word in C;exact(Old a ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(code_return_seg lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Tl Code)as K7.
intros b len x Sg C;change(memory(state_frame ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(state_frame mark)x=memory ex x);now rewrite Entry.
Qed.
End QadK.

Module QQG.
Import Base.
Import words alignment.
Import panSem.
Import QbG Qajz Qt2 Qaik Qjq Qg5 QBR Qam Qar QaX Qey.

Open Scope N_scope.

Theorem allocated_region_supplies_resident_query hp row key lanes:
aligned 3 key ->table_bytes row<=8*lanes ->w2n key+8*lanes<=w2n hp ->
apart_from(fun b len=>b=key /\len=8*lanes)row ->
let a:=table_arrays_at row in
resident_table_query(table_address row)hp(array_keys a)(array_nodes a)(array_order a)
(array_capacity a)(table_stride row)key(table_bytes row).
Proof.
intros Align Size Bound Apart.
assert(Width:w2n key+table_bytes row<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply aligned_iff in Align;change(w2n key mod 8=0)in Align.
assert(Packet:forall a,query_words key(table_bytes row)a ->w2n key<=w2n a /\w2n a+8<=w2n key+8*lanes).
{ intros a(j & J & ->);rewrite(query_cell_address key(table_bytes row)j Width J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate))as KeyDiv.
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate))as SumDiv.
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate))as Rest.
lia. }
assert(Away:forall b len a,instance_segments row b len ->query_words key(table_bytes row)a ->outside_array a b len).
{ intros b len a Seg Contains.
pose proof(Packet a Contains)as(Low & High).
pose proof(Apart key (8*lanes)b len(conj eq_refl eq_refl)Seg)as Sep.
unfold segment_apart in Sep;unfold outside_array;lia. }
split.
- intros a WordAt;split;[pose proof(Packet a WordAt);lia|].
exact(Away _ _ _ (or_introl(conj eq_refl eq_refl))WordAt).
- split;[lia|].
split.
+ pose proof(Apart key (8*lanes) (array_keys(table_arrays_at row))
((array_capacity(table_arrays_at row)+1)*table_stride row)
(conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))as Sep.
unfold segment_apart in Sep;lia.
+ intros a WordAt.
exact(conj(Away _ _ _ (or_introl(conj eq_refl eq_refl))WordAt)
(conj(Away _ _ _ (or_intror(or_introl(conj eq_refl eq_refl)))WordAt)
(conj(Away _ _ _ (or_intror(or_intror(or_introl(conj eq_refl eq_refl))))WordAt)
(Away _ _ _ (or_intror(or_intror(or_intror(conj eq_refl eq_refl))))WordAt)))).
Qed.
End QQG.

Module QxX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QGv QQG Qko Qb0 Qar Qam QjT QaA Qf3 QY QU QZ QtD.
Local Opaque guest_table guestAst evaluate.
Example warm_address_facts:
function_body guestFn_warm_address=Seq(panLang.Call(Some(None,None))(strlit "htab_set")
[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]);Var Local(strlit "addr");Const(n2w 1)])(panLang.Return(Const(n2w 0))) /\
FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. split;vm_compute;reflexivity. Qed.
Lemma load_glob_w {F}(x:state 64 F) g base off tab:FLOOKUP(globals x)g=Some(ValWord base) ->
eval x(panLang.Load One(Op asm.Add[Var Global g;Const(n2w off)]))=Some(ValWord tab) ->gas_cell x base off=Word tab.
Proof.
intros G E;cbn[eval extra.OPT_MMAP lookup_kvar]in E;rewrite G in E;cbn in E.
destruct(classical_dec _);[|discriminate E];injection E as E;rewrite word_add_n2w,N.add_0_r in E;exact E.
Qed.
 
Theorem warm_address_linked {F}(s t:state 64 F) child r hp a ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 168=Word(table_address r) ->
has_word s(strlit "addr")a ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
exists stop r',heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row t stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)r ->
contained_word base bytes cell ->memory t cell=memory s cell) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
cbn[eval lookup_kvar]in Ek;unfold has_word in Ha;rewrite Ha in Ek;injection Ek as <-.
assert(Etr:tab=table_address r).
{ pose proof(load_glob_w s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.
assert(Tr2:truncate_row e2 hp r)by exact(truncate_row_data s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:heap_ptr_at e2 hp)by exact H.
pose proof(allocated_region_supplies_resident_query hp r a 3 Aa ltac:(lia)Ka Ap)as RQ;cbv zeta in RQ.
destruct(owner_reloc e2 z r hp a vw v Tr2 H2 Al Lim RQ Me2 Ht Hk Hv Body)as(stop & r' & Pt & At' & Span & Ea & Eb & Es & Tr' & ApT).
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists stop,r';split;[unfold heap_ptr_at;rewrite Gt;exact Pt|split;[exact At'|split;[exact Span|split;[exact Ea|split;[exact Eb|split;[exact Es|]]]]]].
split;[apply(truncate_row_data z t stop r');[exact Mt|rewrite Dmt,Dz;reflexivity|rewrite Bmt,Bz;reflexivity|exact Tr']|].
split;[exact ApT|split;[|split;[exact Dmt|exact Bmt]]].
intros base bytes cell B1 B2 B3 ApX C.
rewrite Mt.
exact(reusable_set_segment e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body base bytes cell B1 B2 B3
(proj1(apart_as_segments _ _)ApX base bytes(conj eq_refl eq_refl))C).
Qed.
Example warm_address_lookup:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem warm_address_call_linked {F}(x y:state 64 F)(arg:exp 64) child r hp a:
mapped x ->eval x arg=Some(ValWord a) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->gas_cell x child 168=Word(table_address r) ->
truncate_row x hp r ->heap_ptr_at x hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->apart_from(fun b len=>b=a /\len=24)r ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->
exists stop r',heap_ptr_at y stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row y stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->apart_from(fun c k=>c=base /\k=bytes)r ->
contained_word base bytes cell ->memory y cell=memory x cell) /\
memaddrs y=memaddrs x /\be y=be x /\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr H Al Lim Bytes Aa Ka Ap Call.
destruct(call_none _ _ x y Call)as(b & ls & rt & v & z & En & Body & ->).
destruct(checked_scalar_call_argument x(strlit "warm_address")_ b ls rt _ _ _ 0%nat(strlit "addr")arg(proj1 M)En warm_address_lookup eq_refl eq_refl)
as(a' & -> & Ea' & Ha).
rewrite Ea in Ea';injection Ea' as <-.
set(e:=set_locals ls(dec_clock x))in *.
destruct(warm_address_linked e z child r hp a v M Ev Slot Ha(truncate_row_data x e hp r eq_refl eq_refl eq_refl Tr)H Al Lim Bytes Aa Ka Ap Body)
as(stop & r' & Pt & At & Span & E1 & E2 & E3 & Tr' & ApT & Keep & Dm & Bm).
exists stop,r';split;[exact Pt|split;[exact At|split;[exact Span|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
split;[exact(truncate_row_data z(set_locals(locals x)z)stop r' eq_refl eq_refl eq_refl Tr')|].
split;[exact ApT|split;[exact Keep|split;[exact Dm|split;[exact Bm|reflexivity]]]].
Qed.
Import Qht Qh3 Qd1.
 
Lemma fresh_key_apart {F}(s:state 64 F) h0 r a:truncate_row s h0 r ->w2n h0<=w2n a ->apart_from(fun b len=>b=a /\len=24)r.
Proof. intros Tr Le b len c k[-> ->]Sg;pose proof(row_segments_below s h0 r c k Tr Sg);unfold segment_apart;lia. Qed.
 
Theorem delegated_warm_linked {F}(x y:state 64 F)(arg:exp 64) child r h0 h1:
mapped x ->eval x arg=Some(ValWord h0) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->gas_cell x child 168=Word(table_address r) ->
truncate_row x h0 r ->aligned 3 h0 ->heap_ptr_at x h1 ->aligned 3 h1 ->w2n h0+24<=w2n h1 ->w2n h1<=w2n heap_limit ->table_bytes r<=24 ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_address")[arg],x)=(None,y) ->
exists stop r',heap_ptr_at y stop /\aligned 3 stop /\w2n h1<=w2n stop<=w2n heap_limit /\
table_address r'=table_address r /\table_bytes r'=table_bytes r /\table_stride r'=table_stride r /\truncate_row y stop r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n h1) ->apart_from X r') /\
(forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n h1 ->apart_from(fun c k=>c=base /\k=bytes)r ->
contained_word base bytes cell ->memory y cell=memory x cell) /\
memaddrs y=memaddrs x /\be y=be x /\locals y=locals x.
Proof.
intros M Ea Ev Slot Tr A0 H A1 Fit Lim Bytes Call.
exact(warm_address_call_linked x y arg child r h1 h0 M Ea Ev Slot(widen_truncate_row x h0 h1 r ltac:(lia)Tr)H A1 Lim Bytes A0 Fit
(fresh_key_apart x h0 r h0 Tr(N.le_refl _))Call).
Qed.
 
End QxX.

Module Qbfv.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa QG Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY Qat QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr QaA Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qcx QcB QcX Qe3 Qff Qcb Qb6 Qia.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU QsV QfB.
Import Qbx.
Import Qcm Qbl Qaxs QNP QajU QuJ QgW Qat3 QapF.
Import Qe2 QzI QbA QiI Qara QWB Qaqd QaxP Qahi Qca Qaq Qh0 QQ6 QER.
Import QjK QiQ QSp QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP.
Import Qh2 Qe8 Qib QS4.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qp9.
Import QfC Qk3 QH7 QFk Qs6 QkX QbH QaK QTY Qco QV8 QhP Qlu Qbf Qev Qeq Qd3 QbS Qnh.
Import QMp QW1.
Import QNo QJ2 Qpd.
Import QNU.
Import QN6 QSW Qer.
Import asm.
Import Q3o Qbn Qc0.
Import QaT QGr Ql6 Qhk.
Import Qfx.
Import QOy.
Import Qo8 Qa0 QlC Qa8 QcP.
Import Q4J Qcf QhI Qbp.
Import Qeb QmU Qi2 QhG.
Import Q3p.
Import QaMw.
Import Qa5w.
Import ffi.
Import Qqz QvA Qb5 QeQ QrM.
Import Qfg Qpo QsZ Qc5 QaU Qec QbO QaF QaB.
Import QB3 QiW.
Import QcY QpO.
Import Qa6 QbD QjF QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz.
Import QaW Qe6 QBe QAE QhV.
Import Qfd QfH Qku.
Import Qdm QBM Qkc QbL.
Import QDN Qvd QsO Qee.
Import QpP QoB.
Import Qck Qof QeX Qbs.
Import Qcn Qbo Qbt Qa4.
Import QeS QrK Qx8 QmT.
Import QoU QgH QEs.
Import QnT QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qcc Q8e QbC QaC QaI.
Import QGR Q2e Qh8 QaM.
Import Q4H.
Import QPi QKS.
Import Qly.
Import QtR.
Import QBN QBO.
Import QIz Qqv QsR QhN.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW.
Import QagD.
Import QaFs QhD QavT.
Import Qayd.

Import QbQ.
Import Qazw QGs Q0A.
Import Qalk Q4T QabQ Qjw Q9F.
Import QNB QI1.
Import QvF.
Import QaE2 QYv Qxk Q2K QpB.
Import Qb0 Qd1 Qh3 Qht QbK Qbj QcE.
Import Qgg QgU Qcg QaN Qbl QxX.
Import Q55 QadK.

 
Import QbKS.
Lemma truncate_warm_tracked {F}(s:state 64 F)h r msg off:(off=152 \/off=160) ->truncate_row s h r ->gas_cell s msg off=Word(table_address r) ->tracked s msg r.
Proof.
intros Off Tr W;split;[exists off;exact(conj Off W)|split;[exact(read_reusable_instance s h r(proj1 Tr))|]].
destruct r as[tab size lanes [ks ns ord half]];destruct Tr as((_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _)) & _).
cbn[table_address table_arrays_at array_keys];exact(proj1(proj2 Lay)).
Qed.

Lemma access_slot_addresses_apart {F}(s:state 64 F)msg items rest aa ak:
List.Forall2(represents_block_row s msg)message_access_rows items ->
List.NoDup(map table_address(rest++items)) ->
gas_cell s msg 152=Word aa ->gas_cell s msg 160=Word ak ->ak<>aa.
Proof.
intros Rows ND A K;unfold message_access_rows in Rows.
inversion Rows as[|a x l xs R0 R1];subst;inversion R1 as[|b y m ys R2 R3];subst;inversion R3;subst.
pose proof(proj2(proj1 R0))as X;pose proof(proj2(proj1 R2))as Y.
change(gas_cell s msg 152=Word(table_address x))in X;change(gas_cell s msg 160=Word(table_address y))in Y.
rewrite X in A;rewrite Y in K;injection A as <-;injection K as <-.
rewrite map_app in ND;idtac.
assert(N:List.NoDup(map table_address [x;y])).
{ clear - ND;induction (map table_address rest);[exact ND|inversion ND;auto]. }
inversion N as[|v vs Apart _];subst;cbn in Apart;tauto.
Qed.
Theorem warm_preserves_access_key_row {F}(s t:state 64 F)child tab key bs tx msg fence first owns h r:
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->message_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->truncate_row s h r ->gas_cell s msg 160=Word(table_address r) ->
truncate_row t h r /\gas_cell t msg 160=Word(table_address r) /\message_tables_owning t bs tx msg fence first owns.
Proof.
intros M K Ev Frame AA G Bs Tx Reg Fit Query Run Tr AK.
destruct(warm_message_retains_peers s t child tab key bs tx msg fence first owns M K Ev Frame AA G Run)
as(hp & old & fresh & warm & H & Block & Fresh & Warm & Gr & ND & Peer).
assert(Sub:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
pose proof(truncate_warm_tracked s h r msg 160(or_intror eq_refl) Tr AK)as Track.
pose proof(tracked_in_warm s msg hp owns _ warm r Warm Gr Sub Track)as In.
pose proof(access_slot_addresses_apart s msg warm (old++fresh)tab(table_address r) Warm ND AA AK)as Ne.
destruct(warm_message_table s t child tab key bs tx msg fence first owns M K Ev Frame AA G Bs Tx Reg Fit Query Run)
as(_ & Gt & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(truncate_row_segments s t h r Tr Dom Byte(fun b len a=>Peer r b len a (Sub r In) Ne))|split;[|exact Gt]].
pose proof(owning_msg_fit s bs tx msg fence first owns G)as(Mf & _).
pose proof G as(h0 & old0 & fresh0 & warm0 & H0 & A & Limit & BsF & TxF & Fence & Top & Further & _).
unfold gas_cell;rewrite(Keep fence (w2n first-w2n fence) _ Reg);[exact AK|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
End Qbfv.

Module Q06.
Import Qyy QGl Qaw.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa QG Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY Qat QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr QaA Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qil Qe9 Qcx QcB QcX Qe3 Qff Qcb Qb6 Qia.
Import Qfy.
Import Qx6 Qou Qhw.
Import QM6 QES Qul Qa7 QGg Qr4 QvU QsV QfB.
Import Qbx.
Import Qcm Qbl Qaxs QNP QajU QuJ QgW Qat3 QapF.
Import Qe2 QzI QbA QiI Qara QWB Qaqd QaxP Qahi Qca Qaq Qh0 QQ6 QER.
Import QjK QiQ QSp QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP.
Import Qh2 Qe8 Qib QS4.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qp9.
Import QfC Qk3 QH7 QFk Qs6 QkX QbH QaK QTY Qco QV8 QhP Qlu Qbf Qev Qeq Qd3 QbS Qnh.
Import QMp QW1.
Import QNo QJ2 Qpd.
Import QNU.
Import QN6 QSW Qer.
Import asm.
Import Q3o Qbn Qc0.
Import QaT QGr Ql6 Qhk.
Import Qfx.
Import QOy.
Import Qo8 Qa0 QlC Qa8 QcP.
Import Q4J Qcf QhI Qbp.
Import Qeb QmU Qi2 QhG.
Import Q3p.
Import QaMw.
Import Qa5w.
Import ffi.
Import Qqz QvA Qb5 QeQ QrM.
Import Qfg Qpo QsZ Qc5 QaU Qec QbO QaF QaB.
Import QB3 QiW.
Import QcY QpO.
Import Qa6 QbD QjF QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz.
Import QaW Qe6 QBe QAE QhV.
Import Qfd QfH Qku.
Import Qdm QBM Qkc QbL.
Import QDN Qvd QsO Qee.
Import QpP QoB.
Import Qck Qof QeX Qbs.
Import Qcn Qbo Qbt Qa4.
Import QeS QrK Qx8 QmT.
Import QoU QgH QEs.
Import QnT QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qcc Q8e QbC QaC QaI.
Import QGR Q2e Qh8 QaM.
Import Q4H.
Import QPi QKS.
Import Qly.
Import QtR.
Import QBN QBO.
Import QIz Qqv QsR QhN.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QG6 QaaW.
Import QagD.
Import QaFs QhD QavT.
Import Qayd.

Import QbQ.
Import Qazw QGs Q0A.
Import Qalk Q4T QabQ Qjw Q9F.
Import QNB QI1.
Import QvF.
Import QaE2 QYv Qxk Q2K QpB.
Import Qb0 Qd1 Qh3 Qht QbK Qbj QcE.
Import Qgg QgU Qcg QaN Qbl QxX.
Import Q55 QadK.

 
Import Qbfv.
Section SelectedAccessTable.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
Lemma truncate_tracked {F}(s:state 64 F)h r msg:truncate_row s h r ->gas_cell s msg selected=Word(table_address r) ->tracked s msg r.
Proof. exact(truncate_warm_tracked s h r msg selected selected_access). Qed.
Lemma reached_be {F} p q(s t:state 64 F):reached p s q t ->be t=be s.
Proof.
intros At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
Lemma msg_off_apart(msg:word 64) off:w2n msg+176<=dimword 64 ->List.In off [104;112;120;168] ->(msg+n2w selected)%w<>(msg+n2w off)%w.
Proof.
intros Fit In E;apply(f_equal w2n)in E;assert(selected=152 \/selected=160)by exact selected_access;rewrite !add_small_w in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma seg_below_away {F}(s t:state 64 F)bs tx msg fence first owns r:
message_tables_owning s bs tx msg fence first owns ->tracked s msg r ->owns fence(w2n first-w2n fence) ->
(forall hp,heap_ptr_at s hp ->forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->seg_kept s t r.
Proof.
intros G Tr Reg Low;pose proof(owning_msg_fit s bs tx msg fence first owns G)as(Fit & _).
pose proof G as(h0 & o & f & w & H0 & Al & Lim & BsFit & TxFit & Fence & Top & First & _).
destruct(group_apart s bs tx msg fence first owns r G Tr)as(hp & H & Rd & Ap).
intros b len x Sg C;pose proof(instance_span s hp r b len Rd Sg)as(Lo & Hi).
unfold contained_word in C;apply(Low hp H);[lia|].
intros off In E;apply(f_equal w2n)in E;rewrite add_small_w in E by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct(Ap _ _ b len Reg Sg)as[L|L];destruct In as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma access_field_kept {F}(s t:state 64 F)bs tx msg fence first owns hp:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
(forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a) ->
gas_cell t msg selected=gas_cell s msg selected.
Proof.
intros G H Obl;pose proof(owning_msg_fit s bs tx msg fence first owns G)as(Fit & _).
pose proof G as(h0 & o & f & w & H0 & Al & Lim & BsFit & TxFit & Fence & Top & First & _).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
unfold gas_cell;apply Obl;[rewrite add_small_w by lia;lia|intros off In;exact(msg_off_apart msg off Fit In)].
Qed.
Theorem result_tail_seg {F}(en s t:state 64 F)child bs tx msg fence first (owns:word 64->N->Prop) r:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en delegated_result_tail s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(delegated_result_tail,s)=(None,t) ->tracked s msg r ->
seg_kept s t r /\gas_cell t msg selected=gas_cell s msg selected /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M Ev Cells Fr Link At Reg G Run Tr;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof delegated_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 0) delegated_result_tail Checks s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a (memory s a) M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I). }
split;[apply(seg_below_away s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold heap_ptr_at in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(access_field_kept s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Theorem dispatch_tail_seg {F}(start en s t:state 64 F)lower child bs tx msg fence first (owns:word 64->N->Prop) rv r:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=Word msg ->reached dispatch_body en after_delegation_test s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->tracked s msg r ->
seg_kept s t r /\gas_cell t msg selected=gas_cell s msg selected /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\be t=be s.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Tr.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp & old & fresh & warm & Ptr & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof dispatch_tail_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 6) after_delegation_test Checks s t _ (path_code _ _ (proj1 Me) _ _ At) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Obl:forall a,w2n a+8<=w2n hp ->(forall off,List.In off [104;112;120;168] ->a<>(msg+n2w off)%w) ->memory t a=memory s a).
{ intros a Fit Away.
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:preserves_phrase after_delegation_test s (tracked_word a (memory s a)) after_delegation_test).
{ refine(invariant_check_sound _ _ _ (tracked_word_frame a (memory s a)) dispatch_final_leaf _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold dispatch_final_leaf in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+ exact(tracked_word_frame _ _ _ _ (arithmetic_read_only_sound _ (@no_reads_sound _) p Pure u z o (path_code _ _ (proj1 Me) _ _ (reached_trans _ _ _ _ _ _ At Visit)) E) Val).
+ destruct p;try discriminate Direct;unfold tracked_word in *;rewrite(direct_dispatch_away en u z child msg a _ _ o Me Ev Cells Link Away Below (reached_trans _ _ _ _ _ _ At Visit) Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P (reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t (reached_root _ _) eq_refl Run Logic.I). }
split;[apply(seg_below_away s t bs tx msg fence first owns r G Tr Reg);intros h Hh;unfold heap_ptr_at in Hh,Ptr;rewrite Hh in Ptr;injection Ptr as E;rewrite E;exact Obl|].
split;[exact(access_field_kept s t bs tx msg fence first owns hp G Ptr Obl)|split;[exact(Keys _ ltac:(right;right;left;reflexivity))|exact Byte]].
Qed.
Lemma fee_low {F}(u v:state 64 F)child fee:frame_record child ->mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(fee_for fee,u)=(None,v) ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) /\globals v=globals u.
Proof.
intros Fr Mu Eu Fee;destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & Gl & Keep);split;[|exact Gl].
intros a Low;pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem warming_linked {F}(copied last:state 64 F)child tab (key stop:word 64) bs tx msg fence first (owns:word 64->N->Prop)(h:word 64) r:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
owns key(w2n stop-w2n key) ->aligned 3 key ->w2n key+24<=w2n stop ->
truncate_row copied h r ->gas_cell copied msg selected=Word(table_address r) ->w2n h<=w2n key ->(selected=152 ->table_bytes r<=24) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
exists top r',truncate_row warmed top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell warmed msg selected=Word(table_address r) /\forall hp,heap_ptr_at warmed hp ->w2n top<=w2n hp.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Room Ak Gap Tr W Hk Bytes Run.
set(before:=fun s:state 64 F=>truncate_row s h r /\gas_cell s msg selected=Word(table_address r) /\forall hp,heap_ptr_at s hp ->w2n h<=w2n hp).
set(after:=fun s:state 64 F=>exists top r',truncate_row s top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell s msg selected=Word(table_address r) /\forall hp,heap_ptr_at s hp ->w2n top<=w2n hp).
assert(Heap0:forall hp,heap_ptr_at copied hp ->w2n h<=w2n hp).
{ intros hp Hp;pose proof G as(h1 & o & f & w & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hp,H1;rewrite Hp in H1;injection H1 as <-;pose proof(Bounds _ _ Room);lia. }
refine(finished_warming_tables_observer copied last child tab key bs tx msg fence first owns before after M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ _ Run).
- intros s Mem Gl Dom Byte;split;[exact(truncate_row_segments copied s h r Tr Dom Byte(fun b len c _ _=>f_equal(fun m=>m c)Mem))|split].
+ unfold gas_cell;rewrite Mem;exact W.
+ intros hp Hp;apply Heap0;unfold heap_ptr_at in *;rewrite<-Gl;exact Hp.
- intros s t fee Ms Es Gs Fee(Trs & Ws & Hs).
destruct(fee_low s t child fee Fr Ms Es Fee)as(Low & Gl).
pose proof(evaluate_invariants _ _ _ _ Fee)as(Dom & _ & Byte & _).
pose proof Gs as(h1 & o & f & w & H1 & _ & L1 & _ & _ & _ & Top & First & _).
pose proof(Hs h1 H1)as Hh;change(w2n heap_limit)with scratchStart in L1.
split;[|split].
+ apply(truncate_row_segments s t h r Trs Dom Byte);intros b len c Sg C;apply Low.
pose proof(row_segments_below s h r b len Trs Sg);unfold contained_word in C;lia.
+ unfold gas_cell;rewrite Low;[exact Ws|].
pose proof(owning_msg_fit s bs tx msg fence first owns Gs)as(MF & _);rewrite add_small_w by lia;lia.
+ intros hp Hp;apply Hs;unfold heap_ptr_at in *;rewrite<-Gl;exact Hp.
- intros s t Ms Ks Es Ss Vs Gs Warm(Trs & Ws & Hs).
destruct selected_access as[Chosen|Chosen].
+ unfold after;rewrite Chosen in *.
rewrite Vs in Ws;injection Ws as Et.
pose proof Gs as(h1 & o & f & w & H1 & A1 & L1 & BsFit & TxFit & Fence & Top & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds _ _ Room)as(_ & _ & KeyTop).
pose proof(widen_truncate_row s h key r Hk Trs)as Trk.
assert(Ea:eval s(Var Local(strlit "daddr"))=Some(ValWord key))by exact Ks.
assert(S168:gas_cell s child 168=Word(table_address r))by(rewrite<-Et;exact(proj2 Ss)).
destruct(delegated_warm_linked s t (Var Local(strlit "daddr")) child r key h1 Ms Ea Es S168 Trk Ak H1 A1 ltac:(lia) L1 (Bytes eq_refl) Warm)
as(top & r' & Pt & _ & _ & E1 & E2 & _ & Tr' & _ & Frame & _ & _ & _).
exists top,r';split;[exact Tr'|split;[exact E1|split;[exact E2|split]]].
* assert(Trk2:tracked s msg r)by(apply(truncate_warm_tracked s h r msg 152 (or_introl eq_refl) Trs);rewrite<-Et;exact Vs).
destruct(group_apart s bs tx msg fence first owns r Gs Trk2)as(hp & _ & _ & Ap).
pose proof(Bounds _ _ Reg)as(Fb & Fl & Ft).
pose proof(owning_msg_fit s bs tx msg fence first owns Gs)as(MF & _).
unfold gas_cell;rewrite(Frame fence(w2n first-w2n fence)(msg+n2w 152)%w Fb Fl ltac:(lia)).
-- rewrite<-Et;exact Vs.
-- intros b n0 c k0(-> & ->) Sg;exact(Ap _ _ c k0 Reg Sg).
-- unfold contained_word;rewrite add_small_w by lia;lia.
* intros hp Hp;unfold heap_ptr_at in Hp,Pt;rewrite Hp in Pt;injection Pt as ->;lia.
+ unfold after;rewrite Chosen in *.
destruct(warm_preserves_access_key_row s t child tab key bs tx msg fence first owns h r Ms Ks Es Ss Vs Gs
Bs Tx Reg Fit Query Warm Trs Ws)as(Tt & SlotT & Gt).
exists h,r;split;[exact Tt|split;[reflexivity|split;[reflexivity|split;[exact SlotT|]]]].
intros hp H;destruct Gt as(top & o & f & w & Pt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limits).
unfold heap_ptr_at in H,Pt;rewrite H in Pt;injection Pt as <-;pose proof(Limits _ _ Room);lia.
- intros s(Trs & Ws & Hs);exists h,r;exact(conj Trs(conj eq_refl(conj eq_refl(conj Ws Hs)))).
Qed.
Lemma ext_marks:check_marks [] (function_body guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma ext_heap:writes_other_heap (function_body guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Lemma ext_site:excludes_site mem_init_mark after_memory_init (function_body guestFn_ext_code_of)=true. Proof. vm_compute;reflexivity. Qed.
Theorem delegated_code_seg input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in let owns:=add_interval base key stop in
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
tracked warmed msg r ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\
message_tables_owning post bs tx msg fence first owns /\seg_kept warmed post r /\gas_cell post msg selected=gas_cell warmed msg selected /\
(forall low,allocated_through low(globals warmed) ->allocated_through low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(owning_msg_fit warmed bs tx msg fence first owns G)as(MF & _).
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>
pose proof(ext_code_seg input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) r D Sys Active (reached_trans _ _ _ _ _ _ Local Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call Tr)as Ks;
destruct(dispatch_ext_code_words_with_older input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns (fun b n O=>or_introl O) D Sys Active (reached_trans _ _ _ _ _ _ Local Entry) U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as(Ge & Wd & _);
assert(Floor':forall low,allocated_through low(globals ex) ->allocated_through low(globals ef))by(intros low L;exact(returning_marked_heap_floor _ ex ef low val (proj1 Mw) ext_marks ext_heap ext_site L Call))
end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_ & _ & Byte & _).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold gas_cell;apply Wd;left;unfold contained_word;rewrite add_small_w by lia;lia.
Qed.
Theorem guard_linked input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first (h:word 64) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,ended) ->
truncate_row gate h r ->gas_cell gate msg selected=Word(table_address r) ->(forall hp,heap_ptr_at gate hp ->w2n h<=w2n hp) ->(selected=152 ->table_bytes r<=24) ->
exists top r',truncate_row ended top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell ended msg selected=Word(table_address r) /\forall hp,heap_ptr_at ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
message_tables_owning u bs tx msg fence first base ->truncate_row u top r' ->table_address r'=table_address r ->table_bytes r'=table_bytes r ->
gas_cell u msg selected=Word(table_address r) ->(forall hp,heap_ptr_at u hp ->w2n top<=w2n hp) ->
exists top r',truncate_row ended top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell ended msg selected=Word(table_address r) /\forall hp,heap_ptr_at ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply(truncate_tracked u top r' msg Tu);rewrite E1;exact Wu).
destruct(dispatch_tail_seg start en u ended lower child bs tx msg fence first base rv r' M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks & W152 & Hp & Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(mapped_preserved _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(truncate_row_segments u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold heap_ptr_at in *;rewrite<-Hp;exact H. }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Finish gate h r (reached_trans _ _ _ _ _ _ At Visit) End G Trg eq_refl eq_refl Wg Hg).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey & Gcop & Around).
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg & o & f & w & Hgp & Alg & Lg & BsFit & TxFit & Fence & Top & First & _).
unfold heap_ptr_at in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as <-.
pose proof(owning_msg_fit gate bs tx msg fence first base G)as(MF & _).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(reached_be _ _ _ _ Where)as Bc.
assert(Trc:truncate_row copied h r).
{ apply(truncate_row_segments gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(row_segments_below gate h r b len Trg Sg);unfold contained_word in C;lia. }
assert(Wc2:gas_cell copied msg selected=Word(table_address r)).
{ unfold gas_cell;rewrite Around;[exact Wg|left;rewrite add_small_w by lia;lia]. }
destruct(warming_linked copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) (or_intror(conj eq_refl eq_refl)) Al Gap Trc Wc2 Hk Bytes Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & top & r1 & Tr1 & E1 & E2 & W1 & H1).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply(truncate_tracked warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(delegated_code_seg input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)
as(post & z & Stores & Done & Back & Gz & Kz & Wz & Hz & Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(mapped_preserved _ _ _ _ Done Mp)as Mz.
assert(Trp:truncate_row post top r1)by(apply(truncate_row_segments warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity) Bz Kz)).
assert(Wp:gas_cell post msg selected=Word(table_address r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,heap_ptr_at post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw & _ & _ & _ & Hw & _ & Lw & _).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' & Hp' & Lo & _).
intros hp Hh;unfold heap_ptr_at in Hh;rewrite Hh in Hp';injection Hp' as <-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply(truncate_tracked post top r1 msg Trp);rewrite E1;exact Wp).
destruct(result_tail_seg en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link (reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg) Gz Done Tp)as(Kr & Wr & Hr & Br).
assert(Trz:truncate_row z top r1)by(apply(truncate_row_segments post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity) Br Kr)).
assert(Wz2:gas_cell z msg selected=Word(table_address r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,heap_ptr_at z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold heap_ptr_at in *;rewrite<-Hr;exact Hh).
pose proof(delegated_result_tables en post z child bs tx msg fence first owns Me Ev Cells Fr Link (reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg) Gz Done)as Good.
assert(Ge:message_tables_owning end_arm bs tx msg fence first base).
{ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(narrow_message_tables z bs tx msg fence first owns base (fun b l O=>or_introl O) Good). }
assert(SF:state_frame end_arm=state_frame z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:truncate_row end_arm top r1).
{ apply(truncate_row_segments z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:gas_cell end_arm msg selected=Word(table_address r))by(change(gas_cell(state_frame end_arm)msg selected=Word(table_address r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,heap_ptr_at end_arm hp ->w2n top<=w2n hp)by(intros hp;change(heap_ptr_at(state_frame end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1 (reached_trans _ _ _ _ _ _ At Next) End Ge Tre E1 E2 We He).
Qed.
 
Theorem dispatch_access_linked input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first (h:word 64) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
truncate_row en h r ->gas_cell en msg selected=Word(table_address r) ->heap_ptr_at en h ->(selected=152 ->table_bytes r<=24) ->
exists top r',truncate_row ended top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell ended msg selected=Word(table_address r) /\forall hp,heap_ptr_at ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & Hp0 & _ & Hlim & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:state_frame ex=state_frame en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:truncate_row ex h r).
{ apply(truncate_row_segments en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply(truncate_tracked ex h r msg Trx);change(gas_cell(state_frame ex)msg selected=Word(table_address r));rewrite SFx;exact W).
pose proof(ext_code_seg input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call Tx)as Ks.
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(Trf:truncate_row ef h r)by exact(truncate_row_segments ex ef h r Trx Dom Byte Ks).
assert(Hx:allocated_through(w2n h)(globals ex)).
{ change(allocated_through(w2n h)(globals(state_frame ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold heap_ptr_at in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as <-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(returning_marked_heap_floor _ ex ef (w2n h) val (proj1 Mx) ext_marks ext_heap ext_site Hx Call)as Hf.
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ destruct(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(SFg:state_frame gate=state_frame ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:truncate_row gate h r).
{ apply(truncate_row_segments ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:gas_cell gate msg selected=Word(table_address r)).
{ unfold gas_cell;rewrite Obs;[exact W|left;unfold contained_word;rewrite add_small_w by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,heap_ptr_at gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(heap_ptr_at(state_frame gate)hq)in Hq;rewrite SFg in Hq;change(heap_ptr_at ef hq)in Hq.
destruct Hf as(hq' & Hq' & Lo & _);unfold heap_ptr_at in Hq;rewrite Hq in Hq';injection Hq' as <-;exact Lo. }
destruct(guard_linked input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor Handle R Trg Wg Hg Bytes)
as(top & r' & Trz & E1 & E2 & Wz & Hz).
assert(SFe:state_frame ended=state_frame z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(truncate_row_segments z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(gas_cell(state_frame ended)msg selected=Word(table_address r));rewrite SFe;exact Wz.
- intros hq Hq;change(heap_ptr_at(state_frame ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTable.
End Q06.

Module Q5m.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa QG Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY Qat QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr QaA Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import extra.
Import option.
Import QaF QaO QgT QmZ Qcy.
Import Qaq QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK QbZ QdH Qas Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN Qco QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QbL QfC QrT QWK.
Import Qaam QrP QtC Qef Qca.
Import Qb0 Qd1 Qh3 Qht QtD QadI Q1C.
Import Q55 QadK Q06.

 
Lemma aa_truncate_at {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first tab:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->gas_cell s msg 152=Word tab ->root_known_empty s tab ->
exists hp q,heap_ptr_at s hp /\truncate_row s hp q /\table_address q=tab /\table_bytes q<=24.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Slot Empty.
unfold message_access_rows in Warm.
destruct warm as[|y0 l0];[inversion Warm|].
inversion Warm as[|a0 b0 l1 l2 R0 W1];subst.
destruct R0 as((_ & S0) & Size & _);change(gas_cell s msg 152=Word(table_address y0))in S0;rewrite S0 in Slot;injection Slot as E0.
assert(Iy:List.In y0((old++fresh)++y0::l0))by(apply in_or_app;right;left;reflexivity).
destruct(proj1(proj1 Group y0 Iy))as(Base & W & St & C).
exists hp,y0;split;[exact H|split;[split;[exact(conj Base(conj W(conj St(fresh_contents_reusable _ _ _ _ _ _ C))))|left;rewrite E0;exact Empty]|split;[exact E0|]]].
rewrite Size;cbn;lia.
Qed.
Lemma ak_truncate_at {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->gas_cell s msg 160=Word tab ->root_known_empty s tab ->
exists hp q,heap_ptr_at s hp /\truncate_row s hp q /\table_address q=tab.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Slot Empty.
destruct(row_binding_member s msg message_access_rows warm (Build_record_table 160 52 56 4) Warm (or_intror(or_introl eq_refl)))
as(pre & item & post & Formula & (Cell & Width & Stride)).
destruct Cell as(_ & W);change(gas_cell s msg 160=Word(table_address item))in W;rewrite W in Slot;injection Slot as Eq.
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Formula;apply in_or_app;right;now left).
destruct(proj1(proj1 Group item Member))as(Base & Wide & St & C).
exists hp,item;split;[exact H|split;[split;[exact(conj Base(conj Wide(conj St(fresh_contents_reusable _ _ _ _ _ _ C))))|left;now rewrite Eq]|exact Eq]].
Qed.
Import Qul.
Theorem prep_prefix_access_tables selected (Off:selected=152 \/selected=160) input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first (h:word 64) r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
truncate_row s h r ->gas_cell s msg selected=Word(table_address r) ->heap_ptr_at s h ->(selected=152 ->table_bytes r<=24) ->
evaluate(preparation,s)=(None,t1) ->
active_message_tables t1 bs pl rows n bo arr tx log builder msg fence first /\
exists top r' hp,truncate_row t1 top r' /\table_address r'=table_address r /\table_bytes r'=table_bytes r /\
gas_cell t1 msg selected=Word(table_address r) /\heap_ptr_at t1 hp /\w2n top<=w2n hp /\w2n hp<=w2n heap_limit.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(mapped_preserved _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1 & _ & Byte1 & _).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
unfold heap_ptr_at in Hs,H;rewrite Hs in H;injection H as <-.
destruct(source_work_total statement_steps preparation s)as(j & Wk).
destruct(normal_preparation_mapped_trace s t1 j (proj1 M) Prep Wk)as[(Same & _)|(depth & finish & value & i & Cde & Eq & PrepRun & _ & End & _ & Dd & Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(message_tables_frame s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);
first [exact Al|lia|exact Dom1|exact Byte1|unfold heap_ptr_at;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(truncate_row_segments s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold gas_cell;rewrite Mem;exact W|split;[unfold heap_ptr_at;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(preparation_is_reached s)as PrepR.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold heap_ptr_at;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(reached_be _ _ _ _ (reached_trans _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch false depth finish child msg te value (proj1 Md) Ev DomC K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime.
destruct(evaluate(process_child_tail,s))as[res eof]eqn:Whole in EndTime;cbn[snd]in EndTime.
pose proof(evaluate_clock _ _ _ _ Whole)as T.
assert(Ord:dispatch_order dispatch(child+n2w 168)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root PrepR) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:truncate_row dispatch h r).
{ apply(truncate_row_segments s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(reached_be _ _ _ _ (reached_trans _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:gas_cell dispatch msg selected=Word(table_address r))by(unfold gas_cell;rewrite SFd;exact W).
assert(Hd:heap_ptr_at dispatch h)by(unfold heap_ptr_at;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ PrepR(reached_trans _ _ _ _ _ _ Visit At)))as SysD.
destruct(dispatch_access_linked selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)
as(top & r' & Tre & E1 & E2 & We & He).
pose proof(system_dispatch_message_tables input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he & _ & _ & _ & He' & Ale & Hie & _).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_ & _ & ByteE & _).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(reached_be _ _ _ _ (reached_trans _ _ _ _ _ _ PrepR Visit))). }
pose proof(mapped_preserved _ _ _ _ Eval Me)as Mend.
split.
{ apply(message_tables_frame ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');
first [exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold heap_ptr_at;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(truncate_row_segments ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold gas_cell;rewrite MemT,MF;exact We|]]].
assert(Ht:heap_ptr_at t1 he)by(unfold heap_ptr_at in *;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.












 
End Q5m.

Module Q6P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import QadI QoS QbS QbA Qca QbL QfC QrT QY Qdn QG Qak QQ Qab QaS Qco QT QN Qau QWK Qag Qac Qdk QJ Qav Qfb QaA.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
 
Theorem launch_start_low {F}(x y:state 64 F) child rec:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->
(quiet_system_message x child \/exists m,gas_cell x child 112=Word m /\continuing_start_case y x m) ->
evaluate(start_call,x)=(None,y) ->low_same x y.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Flow Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
rewrite(proj1 Mx),frame_start_lookup in L;injection L as <- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in *.
assert(Men:mapped en)by exact Mx.
assert(Same:memory_globals y=memory_globals z)by(rewrite Ey;reflexivity).
assert(Low:(forall a,w2n a+8<=scratchStart ->memory z a=memory en a) /\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr")).
{ destruct Flow as[Q|(m & Ptr & C)].
- exact(quiet_frame_start_frame en z child rec ret Men Empty Ev Cur Rs Ord Cells Q Body).
- pose proof(head_start_memory y en z child m ret Men Ev Ptr C Same Body)as E0.
split;[intros a _;exact(f_equal(fun q=>fst q a)E0)|exact(f_equal(fun q=>FLOOKUP(snd q)(strlit "heap_ptr"))E0)]. }
destruct Low as(Lm & Lh).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byt & _).
rewrite Ey;split;[|split;[|split;[|split]]].
- exact Lm.
- exact Lh.
- exact(frame_start_keeps_ws en z _(proj1 Men)Body).
- exact Dom.
- exact Byt.
Qed.
 


 


 
Lemma launch_tail_start {F}(launch t:state 64 F) ret:
evaluate(process_launch_tail,launch)=(Some(panSem.Return ret),t) ->exists y,evaluate(start_call,launch)=(None,y) /\evaluate(driver_tail,y)=(Some(panSem.Return ret),t).
Proof. intros Run;exact(returning_sequence start_call driver_tail launch t ret eq_refl Run). Qed.
End Q6P.

Module Q56.
Import Qc7.
Import QaS.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QU.
Import Parameters.
Import QG Qbm Qag.
Import SourceSemantics.
Import lemmas.
Import QY.
Import alignment.
Import Qbn.
Import QcU.
Import Qk3.
Import QeC Qeq.
Import QiI.
Import Qco.
Import extra.
Import option.
Import QgN.
Import asm.
Import list.
Import alist.
Import Q1C.
Import QeQ.
Import QkN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QU QY.
Import Qag.
Import QaS QJ.
Import QeC Qbn.
Import alist.
Import Qaf Qco QG.
Import QgN.
Import QeQ.
Import Qbm.
Import QkN.
Import alignment.
Import extra.
Import Parameters SourceSemantics.
Import Qai Qc7.
Import QbE.
Import QiI.
Import Qyr Qbm QkN QcU Qeq Qk3 Q1o QeQ.


 
Lemma frame_open_entry {F}(o:state 64 F) body ls rt:code o=guest_table ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]body ls rt ->
body=frame_open_body /\exists msg,has_word o(strlit "msg")msg.
Proof.
intros C(vs & A & L & _).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals o)(strlit "msg"))as[v|]eqn:V in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(frame_open_body,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:Ok in L;[injection L as <- _ _|discriminate L].
split;[reflexivity|].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(shaped_one v(eq_sym Sh))as(w & ->);exists w;exact V.
Qed.


 
End Q56.

Module Qakn.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q84 QcC QJ2 Qaau Qau QaD Qbx Ql6 Qdp Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdh Qe4 QcO.
Import Qaf Qaa Qcf Qb9 QabS Qhk QcU.
Import Qabb.
Import QqB Qadp Qb6.
Import Qfe QaZ Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavV QdA Qbdl Qr4 Qhw Qa36 QaN Qbdm QdP QhT Qcb Qap.
Import Qoj QFp QEk Qbv.
Import Qad4 Q3T.
Import QadF.
Import QcN QAn.
Import Qak Qav QIR QbFE Qa0q QbO5 QbO6.
Import SourceSemantics.
Local Opaque guestAst.
Import QWM Qi6.
Theorem matched_address_lookup_prefix input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start system_route wrapper ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready (target owner tab ct ce cur:word 64),
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\state_frame ready=state_frame codefin /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin /\
heap_ptr_at st cur /\aligned 3 cur /\w2n cur<=w2n heap_limit /\
has_word sys(strlit "target")target /\ has_word st(strlit "addr")target /\heap_ptr_at sys owner /\clock wrapper<=clock sys /\code_row_at st owner ct ce /\separated_address_row st owner tab cur ct ce /\
(forall h,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\
forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\
(112<=w2n owner ->block_prefix_frame sys st owner) /\
(code_row_at fin owner ct ce ->code_row_at lookup owner ct ce) /\
(forall h lim bs bt,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->w2n lim<=w2n h ->block_read_layout fin lim bs bt ->
exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\block_read_layout lookup lim bs bt) /\
forall h,heap_ptr_at fin h ->w2n cur<=w2n h<=w2n heap_limit ->separated_address_row fin owner tab cur ct ce ->exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\separated_address_row lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(reached_system_code_memory start wrapper (proj1 M) Site)as(sys & mid & ex & ef & target & ev & mark & after & Root & Path & New & ExFrame & _ & Target & Key & E & Mark & FirstVisit & result & value & Tail & Time & lookup & codefin & cv & Look & Code & CodeKey & (ready & AtReady & ReadyPath & ReadyFrame) & Credit & Slice & Mem & Carry).
destruct(ProofBatch0049.QqB.confined_first_rows start sys mid mark after target M B Root New E Key Mark)as(owner & hp & src & frontier & Map & Low & Before & Sh & Lim & G & Hp & Slot & Live & Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes (List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w & endp & (Field & WriteFit & ks & ns & ord & half & Lay & Head & Empty & _) & Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & rv & z & Ent & Ev & Fr & Loc).
unfold has_word;rewrite Loc;exact Key. }
assert(C:code after=guest_table).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(state_frame mark)=guest_table);rewrite E.
change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ New);exact(path_code _ _ (proj1 M) _ _ Root). }
destruct(second_mark_reached_lookup _ after after result owner w target value (reached_root _ _) C G Field Empty Key' Tail)as(second & done_ & fin & rv & K & Frame & Run & DoneVisit & Rest & FinalFrame).
assert(Ms:mapped second)by(change(mapped(state_frame second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(state_frame second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:heap_ptr_at second hp)by(change(heap_ptr_at(state_frame second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(lexical_clock _ _ _ _ _ Path).
destruct(two_marks_older_block_words start sys mid mark after second done_ target lower owner hp M B Root New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base & Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr (List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct & ce & Later & Gap & Bound').
assert(Row:stored_record_table done_ owner ct ce cr).
{ apply(live_mark_keeps_later_row second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold table_key_width;lia|cbv[cr record_offset];lia|change(leaf_table_slot(state_frame second)owner 8 src);rewrite Frame;exact Slot|change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live|change(stored_record_table(state_frame second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(reached_fresh_tx_records start sys mid M B Fresh New)as(o & h & Tx & Hmid & Align & Size & Ordered).
pose proof(first_account_mark_globals start sys mid mark after target M B Root New E Key Mark)as Globals.
unfold heap_ptr_at in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as <-.
destruct(fresh_tx_site_heap start sys QcC.fresh_tx_call M B eq_refl Fresh)as(base & Ptr & Floor & _).
unfold heap_ptr_at in Ptr,Base;rewrite Ptr in Base;injection Base as <-.
assert(Older:w2n target+27<=w2n base)by(exact(initialized_target_before_fresh_heap input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:leaf_table_slot second base 8 src)by(change(leaf_table_slot(state_frame second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:live_heap_table second h src 20 24).
{ change(live_heap_table(state_frame second)h src 20 24);rewrite Frame;change(live_heap_table after h src 20 24).
destruct Live as(ks' & ns' & ord' & half' & pos' & next' & R & N & Count & Positive & Ak & An & Ao & End).
exists ks',ns',ord',half',pos',next';repeat first [exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(second_mark_live_table second done_ base src h target Ms Gs Slot2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Live2 Hs Align ltac:(lia) K ltac:(lia) Run)as(cur & Hcur & Al & Limit & Ts & Slot' & L).
assert(Ls:live_heap_table second frontier src 20 24)by(change(live_heap_table(state_frame second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(second_mark_arrays_around_code second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia) Sh Gap Cf Bound' Ls Hs Align ltac:(lia) K ltac:(lia) Run)as(other & Hother & Own).
unfold heap_ptr_at in Hother,Hcur;rewrite Hcur in Hother;injection Hother as <-.
exists sys,done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(reached_trans _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(inner_exit_after_outer _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+ destruct(returning_local_call second done_ None _ _ Run)as(pc & l & sh & r & z & Ent & Ev & Fr & Loc);unfold has_word;rewrite Loc;exact K.
+ assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,heap_ptr_at fin f ->w2n f<=w2n heap_limit ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))).
assert(Pr:heap_ptr_at result f)by(change(heap_ptr_at(state_frame result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n & Pn & FitsN & Tf & Df & Bf & Keep).
change(memaddrs lookup=memaddrs(state_frame fin) /\be lookup=be(state_frame fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(state_frame fin)a);rewrite <-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
* intro Rf;apply(Carry h base ct ce);[change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))|change(heap_ptr_at(state_frame ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(code_row_at(state_frame result)base ct ce);rewrite FinalFrame;exact Rf].
* split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++ change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root)).
++ change(heap_ptr_at(state_frame result)f);rewrite FinalFrame;exact Hf.
++ change(block_read_layout(state_frame result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(state_frame ex));rewrite ExFrame;exact(mapped_preserved _ _ _ _ New (path_mapped _ _ _ _ M Root))).
assert(Pr:heap_ptr_at result floorp)by(change(heap_ptr_at(state_frame result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr (proj2 Limits))as(next & Hn & OrderedEnd & Tsame & Dom & Byte & Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:separated_address_row result base src cur ct ce)by(change(separated_address_row(state_frame result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(separated_address_frame result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.

Theorem matched_separated_address_lookup input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start system_route wrapper ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock wrapper ->
exists sys st fin rv lookup codefin cv ready (target owner tab ct ce cur:word 64),
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
reached (function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_get_code)lookup /\evaluate(function_body guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\state_frame ready=state_frame codefin /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin /\
heap_ptr_at st cur /\aligned 3 cur /\w2n cur<=w2n heap_limit /\
has_word st(strlit "addr")target /\heap_ptr_at sys owner /\clock wrapper<=clock sys /\code_row_at st owner ct ce /\separated_address_row st owner tab cur ct ce /\
(forall limit,w2n limit<=w2n owner ->sponge_block_table sys limit ->sponge_block_table st limit) /\
(code_row_at fin owner ct ce ->code_row_at lookup owner ct ce) /\
(forall h lim bs bt,heap_ptr_at fin h ->w2n h<=w2n heap_limit ->w2n lim<=w2n h ->block_read_layout fin lim bs bt ->
exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\block_read_layout lookup lim bs bt) /\
forall h,heap_ptr_at fin h ->w2n cur<=w2n h<=w2n heap_limit ->separated_address_row fin owner tab cur ct ce ->exists next,heap_ptr_at lookup next /\w2n h<=w2n next<=w2n heap_limit /\separated_address_row lookup owner tab cur ct ce.
Proof.
intros D start Site U P Cut.
destruct(matched_address_lookup_prefix input ctxt s0 k wrapper lower D Site U P Cut)as(sys & st & fin & rv & lookup & codefin & cv & ready & target & owner & tab & ct & ce & cur & Root & At & Look & Code & Ready & Route & Frame & Run & Time & Ptr & Al & Hi & TargetSys & Target & Base & SysTime & Cr & Ar & FinFrame & Prefix & Rest).
exists sys,st,fin,rv,lookup,codefin,cv,ready,target,owner,tab,ct,ce,cur.
do 17 (split;[assumption|]). split;[|exact Rest].
intros limit Cut' Prior;apply(sponge_prefix_frame sys st limit owner);try assumption.
apply Prefix;destruct Prior as(bs & bt & _ & _ & Low & Gap & Fit & _);assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.
End Qakn.

Module QakM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q84 QcC QJ2 Qaau Qau QaD Qbx Ql6 Qdp Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdh Qe4 QcO.
Import Qaa Qcf Qb9 QabS Qhk QcU.
Import Qabb.
Import QqB Qadp Qb6.
Import Qfe QaZ Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavV QdA Qbdl Qr4 Qhw Qa36 QaN Qbdm QdP QhT Qcb Qap.
Import Qoj QFp QEk Qbv.
Import Qad4 Q3T.
Import QadF.
Import QAn.
Import Qav Qak Qaf QaY QTX.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import QZ Qcil Qff Qia QJa QU8 QcN.
Import QjZ QIR Qe3 Qqg.
Theorem separated_address_lookup_return input ctxt s0 k sys st t addr rv lower limit owner tab hp ct ce:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
has_word st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
sponge_block_table st limit ->w2n limit<=w2n owner ->separated_address_row st owner tab hp ct ce ->
heap_ptr_at st hp ->w2n hp<=w2n heap_limit ->separated_address_row t owner tab hp ct ce.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit R Ptr Hi.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs & block & B & Slot & Low & Gap & Fit & All).
assert(Empty:empty_owned_table st limit block 20 24 no_segments)by(first[exact All|exact(proj1 All)]).
destruct(block_lookup_frame_reached_read block_lookup_tail st st t addr rv (reached_root _ _) (proj1 Ms) K Run)as[Eq|(en & fin & before & last & v & ReadAt & Fr & Actual & Read & Next & _ & AfterAt & End & Eq)].
- change(separated_address_row(state_frame t)owner tab hp ct ce);rewrite Eq;exact R.
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:leaf_table_slot en bs 72 block)by(change(leaf_table_slot(state_frame en)bs 72 block);rewrite Fr;exact Slot).
assert(Te:empty_owned_table en limit block 20 24 no_segments)by(change(empty_owned_table(state_frame en)limit block 20 24 no_segments);rewrite Fr;exact Empty).
destruct(first_block_read_layout en fin limit bs block v Me Be Se Low Gap Fit Te Read)as(G & _).
assert(Re:separated_address_row en owner tab hp ct ce)by(change(separated_address_row(state_frame en)owner tab hp ct ce);rewrite Fr;exact R).
destruct(empty_block_read_frame en fin bs block limit 20 24 v Me Be Se Te Read)as(_ & _ & Keep).
assert(Rf:separated_address_row fin owner tab hp ct ce)by(apply(separated_address_frame en fin owner tab hp ct ce Re);[now rewrite G|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Read))))|intros;apply Keep;lia]).
assert(Rb:separated_address_row before owner tab hp ct ce)by(change(separated_address_row(state_frame before)owner tab hp ct ce);rewrite Next;exact Rf).
assert(H:heap_ptr_at before hp)by(change(heap_ptr_at(state_frame before)hp);rewrite Next;change(heap_ptr_at fin hp);unfold heap_ptr_at;rewrite G;change(heap_ptr_at(state_frame en)hp);rewrite Fr;exact Ptr).
assert(Bb:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame before))(strlit "bs")=Some(ValWord bs));rewrite Next;change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite G;exact Be).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(reached_return_time _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read before D Root Sub)as(b & nib & Bo & Nib & Older);rewrite Bb in Bo;injection Bo as <-.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
change(separated_address_row(state_frame t)owner tab hp ct ce);rewrite Eq;change(separated_address_row last owner tab hp ct ce).
destruct(evaluate_invariants _ _ _ _ End)as(Dom & _ & Byte & _).
apply(separated_address_frame before last owner tab hp ct ce Rb);[|exact Dom|exact Byte|].
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (after_block_read,before) C eq_refl _ _ End).
+ intros a Lo Room _;apply(witness_word_kept before last a rv C);[|exact End].
apply(initialized_witness_word input ctxt s0 k before last hp nib a lower rv D Visit H Hi Room Nib);try assumption;lia.
Qed.
End QakM.

Module QakN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qb8 Qbw Qdl QaJ QaR Q84 QcC QJ2 Qaau Qau QaD Qbx Ql6 Qdp Qac QU Qat QcF Qcz QaA.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qdh Qe4 QcO.
Import Qaa Qcf Qb9 QabS Qhk QcU.
Import Qabb.
Import QqB Qadp Qb6.
Import Qfe QaZ Qs2 Qah Qqk.
Import QrJ QbN Qai QaP QavV QdA Qbdl Qr4 Qhw Qa36 QaN Qbdm QdP QhT Qcb Qap.
Import Qoj QFp QEk Qbv.
Import Qad4 Q3T.
Import QadF.
Import QAn.
Import Qav Qak Qaf QaY QTX.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import QZ Qcil Qff Qia QJa QU8 QcN.
Theorem first_lookup_return_tables input ctxt s0 k sys st t addr rv lower limit owner ct ce hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
has_word st(strlit "addr")addr ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
sponge_block_table st limit ->w2n limit<=w2n(owner:word 64) ->w2n owner+72<=w2n(ct:word 64) ->w2n(ce:word 64)<=w2n(hp:word 64) ->
code_row_at st owner ct ce ->allocated_through(w2n hp)(globals st) ->
code_row_at t owner ct ce /\exists bs tab cur,heap_ptr_at t cur /\w2n hp<=w2n cur<=w2n heap_limit /\block_read_layout t limit bs tab.
Proof.
intros D start Root Site K Run Cut Prev Saved Layout Limit Gap CodeEnd R (base & Ptr & Floor & Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Layout as(bs & tab & B & Slot & Low & Before & Fit & All).
assert(Empty:empty_owned_table st limit tab 20 24 no_segments)by(first[exact All|exact(proj1 All)]).
pose proof(proj1(proj2(proj2 R)))as CFit.
assert(L:block_read_layout st limit bs tab)by(exact(conj B(conj Slot(conj Low(conj Before(conj Fit(or_introl Empty))))))).
destruct(block_lookup_frame_reached_read block_lookup_tail st st t addr rv (reached_root _ _) (proj1 Ms) K Run)as[Eq|(en & fin & before & last & v & ReadAt & Fr & Actual & Read & Next & _ & AfterAt & End & Eq)].
- split;[change(code_row_at(state_frame t)owner ct ce);rewrite Eq;exact R|].
exists bs,tab,base;split;[change(heap_ptr_at(state_frame t)base);rewrite Eq;exact Ptr|split;[lia|change(block_read_layout(state_frame t)limit bs tab);rewrite Eq;exact L]].
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Fr;exact Ms).
assert(Be:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact B).
assert(Se:leaf_table_slot en bs 72 tab)by(change(leaf_table_slot(state_frame en)bs 72 tab);rewrite Fr;exact Slot).
assert(Te:empty_owned_table en limit tab 20 24 no_segments)by(change(empty_owned_table(state_frame en)limit tab 20 24 no_segments);rewrite Fr;exact Empty).
destruct(first_block_read_layout en fin limit bs tab v Me Be Se Low Before Fit Te Read)as(G & Lt).
assert(Re:code_row_at en owner ct ce)by(change(code_row_at(state_frame en)owner ct ce);rewrite Fr;exact R).
assert(O:older_empty_block en owner ct).
{ exists bs,tab,limit;split;[exact Be|split;[exact Se|split;[exact Te|split;[rewrite frame_slot_offset by(pose proof(w2n_lt ct);lia);lia|lia]]]]. }
pose proof(code_row_after_empty_read en fin owner ct ce v Me Re O Read)as Rf.
assert(Rb:code_row_at before owner ct ce)by(change(code_row_at(state_frame before)owner ct ce);rewrite Next;exact Rf).
assert(Lb:block_read_layout before limit bs tab)by(change(block_read_layout(state_frame before)limit bs tab);rewrite Next;exact Lt).
assert(H:heap_ptr_at before base)by(change(heap_ptr_at(state_frame before)base);rewrite Next;change(heap_ptr_at fin base);unfold heap_ptr_at;rewrite G;change(heap_ptr_at(state_frame en)base);rewrite Fr;exact Ptr).
pose proof(reached_trans _ _ _ _ _ _ Site AfterAt)as Sub;pose proof(reached_trans _ _ _ _ _ _ Root Sub)as Visit.
pose proof(reached_return_time _ _ _ _ AfterAt)as Exit;rewrite Run,End in Exit;cbn[snd]in Exit.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read before D Root Sub)as(b & nib & Bo & Nib & Older).
rewrite(proj1 Lb)in Bo;injection Bo as <-.
pose proof(initialized_witness_code_row input ctxt s0 k before last base nib owner ct ce lower rv D Visit Rb H Hi ltac:(lia) ltac:(lia) Nib ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Prev Saved End ltac:(lia))as Rlast.
destruct(witness_return_block_slice input ctxt s0 k sys before last base limit bs tab lower rv D Root Sub H Hi ltac:(lia) Lb Prev Saved End ltac:(lia))as(h & Hp & Bounds & Final).
split;[change(code_row_at(state_frame t)owner ct ce);rewrite Eq;exact Rlast|exists bs,tab,h;split;[change(heap_ptr_at(state_frame t)h);rewrite Eq;exact Hp|split;[lia|change(block_read_layout(state_frame t)limit bs tab);rewrite Eq;exact Final]]].
Qed.
End QakN.

Module QakO.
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
Import QdP Qam Qe4.
Import Qg5 Qi8 Qjb QcC Qdh Qaf Qax.
Import QAn QcN.
Import Qa8 QcP Qap.
Import Qi9 QXa QRS.
Lemma table_after_frontier {F}(s:state 64 F)tab ks ns ord pos size stride cap (hp:word 64) (owns:word 64->N->Prop):
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->
(forall b len,owns b len ->w2n hp<=w2n b) ->separated_segments owns tab stride ks ns ord cap.
Proof.
intros((_ & Nend & _) & Gap & Kend & _) End Above b len Own;specialize(Above _ _ Own).
unfold table_outside_segment;repeat split;right;lia.
Qed.
Lemma older_read_table_owned {F}(s:state 64 F)hp bs tab (owns:word 64->N->Prop):
block_read_layout s hp bs tab ->(forall b n,owns b n ->w2n hp<=w2n b) ->owned_block_read_layout s hp bs tab owns.
Proof.
intros(B & S & Low & Gap & Fit & Shape) Above;split;[exact B|split;[exact S|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n Own;right;specialize(Above _ _ Own);lia.
- destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & _)|(ks & ns & ord & half & pos & next & Ready & Props)].
+ left;exists ks,ns,ord,half;split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exact(table_after_frontier s _ _ _ _ _ _ _ _ hp owns Lay End Above).
+ right;exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready Props)].
destruct Props as(_ & _ & _ & _ & _ & _ & End);exact(table_after_frontier s _ _ _ _ _ _ _ _ hp owns (proj1(proj1 Ready)) End Above).
Qed.
Theorem older_block_after_get_code {F}(s t:state 64 F)hp owner tab stop buf ret bs bt limit:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->code_row_at s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
block_read_layout s limit bs bt ->w2n limit<=w2n buf ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->block_read_layout t limit bs bt.
Proof.
intros M H Hi Row Low Gap Stop K End Layout Before Run.
set(owns:=fun b:word 64=>fun n:N=>w2n limit<=w2n b).
apply(owned_block_layout_forget t limit bs bt owns).
exact(owned_block_code_lookup_at s t hp owner tab stop buf ret bs bt owns limit M H Hi Row Low Gap Stop K End
(older_read_table_owned s limit bs bt owns Layout (fun b n A=>A)) Before ltac:(unfold owns;lia) Run).
Qed.
End QakO.

Module QWD.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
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
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qafb Qc4 Qb1 Qfz.
Import QcU Qb6 QAn QTX.
Import Qaz Qcd QEk QdP QadF.
Import Qhk QhT.
Import Qcg Qaij Qoj.
Import Qac Qakn QIR QaiY QakM QakN QakO QFp.
Theorem initialized_system_three_rows input ctxt s0 k wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start system_route wrapper ->lower<=clock wrapper ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists sys ready,reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\follows_route path_after_ext system_ext_tail ready system_route wrapper /\
((exists bs bt buf owner addr ct ce limit next,heap_ptr_at ready next /\w2n next<=w2n heap_limit /\w2n limit<=w2n next /\(w2n buf+64<=w2n owner /\FLOOKUP(globals wrapper)(strlit "sk_buf")=Some(ValWord buf)) /\
block_read_layout ready buf bs bt /\separated_address_row ready owner addr limit ct ce /\(code_row_at ready owner ct ce \/observed_code_row ready owner ct ce)) \/exists first,reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)first /\after_beacon_return first sys).
Proof.
intros D start Site Cut U P.
destruct(matched_separated_address_lookup input ctxt s0 k wrapper lower D Site U P Cut)as(sys & st & fin & rv & lookup & codefin & cv & ready & target & owner & addr & ct & ce & limit & Root & At & Look & Code & Ready & Route & Frame & Run & Time & Ptr & Al & Hi & Target & Base & SysTime & Cr & Ar & Prefix & Carry & Slice & AM).
exists sys,ready;split;[exact Root|split;[exact Ready|split;[exact Route|]]].
destruct(initialized_beacon_key_table_or_return input ctxt s0 k sys lower D Root ltac:(lia) U P)as(first & buf & Visit & Key & Shape & Cases).
destruct Cases as[->|Past];[left|right;exists first;auto].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(system_fresh_storage_workspace start sys M (declaration_base _ _ _ D) Root)as(key & base & H & Gap & Stable).
unfold heap_ptr_at in H,Base;rewrite Base in H;injection H as <-.
pose proof(Stable _ _ (reached_root _ _))as B;rewrite Key in B;injection B as <-.
pose proof(Prefix buf ltac:(lia) Shape)as St.
pose proof Ar as(_ & _ & O & T & CE & Limit & _).
pose proof(separated_address_lookup_return input ctxt s0 k sys st fin target rv lower buf owner addr limit ct ce D Root At Target Run ltac:(lia) U P St ltac:(lia) Ar Ptr Hi)as Rf.
assert(Credit:allocated_through(w2n limit)(globals st))by(exists limit;split;[exact Ptr|lia]).
destruct(first_lookup_return_tables input ctxt s0 k sys st fin target rv lower buf owner ct ce limit D Root At Target Run ltac:(lia) U P St ltac:(lia) ltac:(lia) Limit Cr Credit)as(R & bs & bt & cur & Ph & Bounds & L).
destruct(AM cur Ph Bounds Rf)as(next & Pn & Room & A').
destruct(Slice cur buf bs bt Ph (proj2 Bounds) ltac:(lia) L)as(n & Other & _ & Bl).
unfold heap_ptr_at in Pn,Other;rewrite Pn in Other;injection Other as <-.
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Look)).
pose proof(Carry R)as Rl;pose proof(Stable _ _ Look)as Sk.
assert(Low:88<=w2n owner)by(destruct Shape as(b & x & _ & _ & Low & Gap' & Fit & _);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
pose proof(address_row_after_get_code lookup codefin next owner ct ce buf cv addr limit Ml Pn (proj2 Room) Rl Low ltac:(lia) ltac:(lia) Sk ltac:(lia) A' Code)as Adone.
pose proof(older_block_after_get_code lookup codefin next owner ct ce buf cv bs bt buf Ml Pn (proj2 Room) Rl Low ltac:(lia) ltac:(lia) Sk ltac:(lia) Bl (N.le_refl _) Code)as Bdone.
destruct(initial_code_table_after_lookup lookup codefin next owner ct ce buf cv Ml Pn (proj2 Room) Rl Low ltac:(lia) ltac:(lia) Sk ltac:(lia) Code)as(Post & Cdone).
exists bs,bt,buf,owner,addr,ct,ce,limit,next;split;[change(heap_ptr_at(state_frame ready)next);rewrite Frame;exact Post|split;[lia|split;[lia|split;[exact(conj Gap (Stable _ _ (reached_trans _ _ _ _ _ _ Ready (route_reaches _ _ _ _ _ Route))))|]]]].
change(block_read_layout(state_frame ready)buf bs bt /\separated_address_row(state_frame ready)owner addr limit ct ce /\(code_row_at(state_frame ready)owner ct ce \/observed_code_row(state_frame ready)owner ct ce));rewrite Frame;auto.
Qed.
End QWD.

Module Q7j.
Import Qxk.
Import Qc7.
Import QaS.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qbh QU.
Import Parameters.
Import QG QQ Qag.
Import QaZ Qa5 Qad Qae.
Import SourceSemantics.
Import Qab Qak QaD.
Import lemmas.
Import Qav QY.
Import Qax.
Import alignment.
Import QcU.
Import Qk3 QFk QmE.
Import QeC Qeq.
Import QiI.
Import Qco.
Import extra.
Import option.
Import Qh1.
Import Qxc Qcf.
Import asm.
Import list.
Import alist.
Import Q55.
Import QeQ.
Import Qfe.
Import Qk7.
Import QbE.
Import Q1o.
Import Q56.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qco QaS QG Qag.
Import asm.
Import QU.
Import QeQ.
Import Qa5.
Import QcU QaZ.
Import QY Qfe Qax Qae QQ Qbh.
Import Parameters.
Import lemmas.
Import Qk7 Qh1.
Import Qqd.
Import extra.
Import option.
Import Qai Qab.
Import Qad Qav Qak.
Import SourceSemantics.
Import QaD.
Import alignment.
Import Qk3.
Import Qqd Qpd Qk7 Qbh QmE QFk Qxk Qxc Qh1 Qcf QaD.
Import Qc6 QbE QiI Q7x.
Import Q55 Q56.
Local Opaque guest_table guestAst.

 
Definition sys_child_facts {F}(s:state 64 F)(msg bs te tab ak:word 64):=
empty_message s msg te /\leaf_table_slot s msg 152 tab /\leaf_table_slot s msg 160 ak /\
root_known_empty s tab /\root_known_empty s ak /\system_recipient_inputs s msg bs.
Lemma sys_child_keep {F}(s t:state 64 F)msg bs te tab ak(h:word 64):
sys_child_facts s msg bs te tab ak ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->w2n ak+88<=w2n h ->
memaddrs t=memaddrs s ->(forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->sys_child_facts t msg bs te tab ak.
Proof.
intros((Mf & Gap & Mte & Zte) & (D1 & C1) & (D2 & C2) & E1 & E2 & (ptr & Pl & Ph & R24 & R32 & R104 & R136 & Rz)) L1 L2 L3 Dm Keep.
pose proof(w2n_lt h)as Hh.
assert(Cell:forall b off,w2n b+off+8<=w2n h ->gas_cell t b off=gas_cell s b off).
{ intros b off B;unfold gas_cell;apply Keep;rewrite add_small_w by lia;lia. }
split;[split;[exact Mf|split;[exact Gap|split;[rewrite Cell by lia;exact Mte|rewrite Cell by lia;exact Zte]]]|].
split;[split;[rewrite Dm;exact D1|rewrite Cell by lia;exact C1]|].
split;[split;[rewrite Dm;exact D2|rewrite Cell by lia;exact C2]|].
split;[unfold root_known_empty in *;rewrite Cell by lia;exact E1|].
split;[unfold root_known_empty in *;rewrite Cell by lia;exact E2|].
exists ptr;split;[exact Pl|split;[exact Ph|]].
split;[rewrite Cell by lia;exact R24|split;[rewrite Cell by lia;exact R32|split;[rewrite Cell by lia;exact R104|split;[rewrite Cell by lia;exact R136|]]]].
intros j J;rewrite Cell by lia;exact(Rz j J).
Qed.
Lemma sys_child_same {F}(s t:state 64 F)msg bs te tab ak:
sys_child_facts s msg bs te tab ak ->memory t=memory s ->memaddrs t=memaddrs s ->sys_child_facts t msg bs te tab ak.
Proof.
intros((Mf & Gap & Mte & Zte) & (D1 & C1) & (D2 & C2) & E1 & E2 & (ptr & Pl & Ph & R24 & R32 & R104 & R136 & Rz)) Mem Dm.
unfold sys_child_facts,empty_message,leaf_table_slot,root_known_empty,system_recipient_inputs,gas_cell in *;rewrite Mem,Dm.
repeat split;try assumption;exists ptr;repeat split;assumption.
Qed.
Lemma route_tail_state {F} q(s t:state 64 F):follows_route[seq_first;conditional_no]route_site s q t ->t=s.
Proof.
intros(b & u & Db & Run & b2 & u2 & Db2 & Run2 & _ & ->).
rewrite(proj2 wrapper_route)in Db;cbn[descend]in Db;injection Db as <-.
rewrite(proj2 wrapper_route)in Run;inversion Run;subst.
inversion Run2;subst;reflexivity.
Qed.
 
End Q7j.

Module Qay0.
Import Qaw Qxc Qbk.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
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
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx QqO QLt QGs QJV QKY Qvy Qcd QcU QcI.
Import Qa7.
Import QZ Qe0 Qb2.
Import QaH Qg6 Qh2 Qbz QbY QpH QbS.
Definition prepared_system_entry {F}(s:state 64 F)bo:=exists bs pl rows n arr,
sourceBase<=w2n bs /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\prepared_block_tables s bs pl rows n bo arr /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n(block_key_address bs) /\w2n(block_key_address bs)+64<=w2n bo.
End Qay0.

Module Qahj.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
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
Import Qav QY QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qab Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax Qah.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbd.
Import Qay0 Qad5.
Theorem initialized_first_system_tables input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b first bo,reached QG.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
FLOOKUP(globals first)(strlit "bo")=Some(ValWord bo) /\prepared_system_entry first bo /\
(first=sys \/after_system_return beacon_args b after_beacon first sys).
Proof.
intros D start Sys Cut U P.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & At & Frame & Which & J & W & KeyEnd & Low & Group & Builder).
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_ & Bs & _ & _ & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct J as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Fields & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
exists b,first,bo;split;[exact Visit|split;[exact At|split;[exact(proj1 Fields)|split;[|exact Which]]]].
exists bs,pl,rows,n,arr;split;[lia|split;[exact B|split;[exact Prepared|split;[exact Floor|split;[exact(proj1(proj2 Group))|lia]]]]].
Qed.
End Qahj.

Module QFO.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import words.
Import panProps.
Import Qay Qan QbX Qco QaS QeX QG Qao Qag.
Import asm.
Import Qck QgN Qaj Qbn QU.
Import QgH QaV QeQ Qcy QaL.
Import Qcv QkN Qcp Qa5.
Import QcU QaZ.
Import QdX.
Import Qbm.
Import QQ Qax QbV.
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
Import Qck QgN Qaj Qbn QU.
Import QgH QaV QeQ Qcy QaL.
Import Qbm.
Import QaM.
Import Qbq Qay QcI QcU QaZ Qbc.

 
Fixpoint psize(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>S(psize a+psize b)
|Dec _ _ _ a|DecCall _ _ _ _ a|While _ a=>S(psize a)
|_=>1 end.
Definition body_differs f(b:prog 64):bool:=match FLOOKUP guest_table f with Some(_,(body,_))=>negb(Nat.eqb(psize body)(psize b))|None=>true end.
Fixpoint route_distinct(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],_=>true
|seq_first::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r a
|seq_second::r,Seq a b=>negb(Nat.eqb(psize a)(psize b)) &&route_distinct r b
|conditional_yes::r,If _ a _=>route_distinct r a
|conditional_no::r,If _ _ b=>route_distinct r b
|declaration_tail::r,Dec _ _ _ b=>route_distinct r b
|binding_tail::r,DecCall _ _ f _ b=>body_differs f b &&route_distinct r b
|_,_=>false end.
Lemma entry_call_det {F}(s:state 64 F) f args b1 ls1 rt1 b2 ls2 rt2:
QJ.entry_call s f args b1 ls1 rt1 ->QJ.entry_call s f args b2 ls2 rt2 ->b1=b2 /\ls1=ls2 /\rt1=rt2.
Proof. intros(v1 & A1 & L1 & _)(v2 & A2 & L2 & _);rewrite A1 in A2;injection A2 as <-;rewrite L1 in L2;injection L2 as -> -> ->;auto. Qed.
Lemma entry_body_differs {F}(s:state 64 F) f args b ls rt:code s=guest_table ->QJ.entry_call s f args b ls rt ->body_differs f b=false.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L;unfold body_differs.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|];[|discriminate L].
destruct(_ && _)%bool;[injection L as -> _ _;rewrite Nat.eqb_refl;reflexivity|discriminate L].
Qed.
Lemma step_seq_first {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s a u1 ->child_run(Seq a c)s a u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s a u ->u=s).
{ intros u R;inversion R;subst;[reflexivity|rewrite Nat.eqb_refl in D;discriminate D]. }
rewrite(L _ R1),(L _ R2);reflexivity.
Qed.
Lemma step_seq_second {F} a c(s u1 u2:state 64 F):Nat.eqb(psize a)(psize c)=false ->
child_run(Seq a c)s c u1 ->child_run(Seq a c)s c u2 ->u1=u2.
Proof.
intros D R1 R2.
assert(L:forall u,child_run(Seq a c)s c u ->evaluate(a,s)=(None,u)).
{ intros u R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. }
pose proof(L _ R1)as E1;pose proof(L _ R2)as E2;rewrite E1 in E2;injection E2 as E;exact E.
Qed.
Lemma step_dec {F} k sh e b(s u1 u2:state 64 F):child_run(Dec k sh e b)s b u1 ->child_run(Dec k sh e b)s b u2 ->u1=u2.
Proof.
intros R1 R2;inversion R1 as[x sh1 e1 p1 s1 v1 E1 _| | | | | | | | |];subst.
inversion R2 as[x sh2 e2 p2 s2 v2 E2 _| | | | | | | | |];subst.
rewrite E1 in E2;injection E2 as <-;reflexivity.
Qed.
Lemma step_if {F} g a c x(s u1 u2:state 64 F):child_run(If g a c)s x u1 ->child_run(If g a c)s x u2 ->u1=u2.
Proof. intros R1 R2;inversion R1;subst;inversion R2;subst;reflexivity. Qed.
Lemma step_bind {F} k sh f args q(s u1 u2:state 64 F):code s=guest_table ->body_differs f q=true ->
child_run(DecCall k sh f args q)s q u1 ->child_run(DecCall k sh f args q)s q u2 ->u1=u2.
Proof.
intros C D R1 R2.
assert(L:forall u,child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\u=set_var k val(set_locals(locals s)z)).
{ intros u R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>rewrite(entry_body_differs _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. }
destruct(L _ R1)as(b1 & l1 & r1 & v1 & z1 & E1 & V1 & ->).
destruct(L _ R2)as(b2 & l2 & r2 & v2 & z2 & E2 & V2 & ->).
destruct(entry_call_det _ _ _ _ _ _ _ _ _ E1 E2)as(<- & <- & _).
rewrite V1 in V2;injection V2 as <- <-;reflexivity.
Qed.
Strategy opaque [body_differs].
Theorem follows_det {F} ds:forall p(s t1 t2:state 64 F) q,code s=guest_table ->route_distinct ds p=true ->
follows_route ds p s q t1 ->follows_route ds p s q t2 ->t1=t2.
Proof.
induction ds as[|d r IH];intros p s t1 t2 q C Dst F1 F2;[destruct F1 as(_ & <-);destruct F2 as(_ & <-);reflexivity|].
destruct F1 as(b1 & u1 & D1 & R1 & T1);destruct F2 as(b2 & u2 & D2 & R2 & T2).
rewrite D1 in D2;injection D2 as <-.
destruct d,p;cbn[descend]in D1;try discriminate D1;injection D1 as <-;cbn[route_distinct]in Dst;
try(apply andb_true_iff in Dst as[Dh Dst]).
- apply negb_true_iff in Dh;rewrite(step_seq_first _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- apply negb_true_iff in Dh;rewrite(step_seq_second _ _ _ _ _ Dh R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_if _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_if _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_dec _ _ _ _ _ _ _ R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
- rewrite(step_bind _ _ _ _ _ _ _ _ C Dh R1 R2)in T1;exact(IH _ _ _ _ _ (child_code _ _ _ _ C R2) Dst T1 T2).
Qed.

 
Definition sys_bad:=[strlit "process_unchecked_system_transaction";strlit "process_checked_system_transaction";strlit "execute_block";strlit "process_general_purpose_requests";strlit "run_attempt";strlit "attempt_l1";strlit "attempt_l2";strlit "attempt_l3";strlit "attempt_l4";strlit "attempt_l5";strlit "attempt_l6";strlit "attempt_l7";strlit "verify_stateless_new_payload";strlit "main"].
Definition sys_allowed f:=negb(existsb(fun g=>bool_decide(f=g))sys_bad).
Example sys_closed:forallb(excluded_entry system_route_mark sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Strategy opaque [sys_allowed].
Fixpoint rel_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],DecCall _ _ f _ q=>system_route_mark p &&sys_allowed f &&excludes_site system_route_mark sys_allowed q
|seq_first::r,Seq a b=>negb(system_route_mark p) &&excludes_site system_route_mark sys_allowed b &&rel_check r a
|seq_second::r,Seq a b=>negb(system_route_mark p) &&excludes_site system_route_mark sys_allowed a &&rel_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(system_route_mark p) &&rel_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(system_route_mark p) &&sys_allowed f &&rel_check r b
|_,_=>false end.
Theorem rel_sound {F} ds:forall p(s w:state 64 F) q,rel_check ds p=true ->code s=guest_table ->reached p s q w ->system_route_mark q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[rel_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end.
destruct(reach_first _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(child_code _ _ _ _ C Step)as Ct.
inversion Step;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence.
+ match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(reach_first _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _] end;
apply negb_true_iff in Chk;congruence. }
pose proof(child_code _ _ _ _ C Step)as Ct.
destruct d,p;cbn[rel_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end;
inversion Step;subst;
try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ sys_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ sys_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Definition sys_route_edges:=spine_route system_route_mark(function_body guestFn_process_unchecked_system_transaction).
Example sys_route_checked:rel_check sys_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\ route_distinct sys_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\system_route_mark system_route=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem system_route_unique {F}(sys w1 w2:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route w1 ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route w2 ->w1=w2.
Proof.
intros C R1 R2;destruct sys_route_checked as(Chk & Dst & Mk).
exact(follows_det _ _ _ _ _ _ C Dst(rel_sound _ _ _ _ _ Chk C R1 Mk)(rel_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End QFO.

Module QK0.
Import Qaz.
Import QaY.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ.
Import Qaa Qbq QaZ Qad.
Import SourceSemantics.
Import Qab Qak QaJ.
Import lemmas.
Import Qav Qap Qdc.
Import Qac.
Import Qcd.
Import QaR.
Import alignment.
Import Qbd.
Import QbJ.
Import Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6.
Import Qfy QsV.
Import Qvy QcU.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import QG.
Import asm.
Import Qbn QU.
Import QcU QaZ.
Import QQ.
Import Qbq.
Import Qi6 Qaz.
Import QaY.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ.
Import Qaa Qbq QaZ Qad.
Import SourceSemantics.
Import Qab Qak QaJ.
Import lemmas.
Import Qav Qap Qdc.
Import Qac.
Import Qcd.
Import QaR.
Import alignment.
Import Qbd.
Import QbJ.
Import Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QvU.
Import QqB Qr4 Qb6.
Import Qfy QsV.
Import extra.
Import asm.
Import QcU.
Import Qhk QcC.
Import Qaz.
Import QaY.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ.
Import Qaa Qbq QaZ Qad.
Import SourceSemantics.
Import Qab Qak QaJ.
Import lemmas.
Import Qav Qap Qdc.
Import Qac.
Import Qcd.
Import QaR.
Import alignment.
Import Qbd.
Import QbJ.
Import Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6.
Import Qfy QsV.
Import Qvy QcU.
Import Qi6.
Import extra.
Import asm.
Import QbJ Qfy Qcd QvU QqB.
Import QaY.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qah QU.
Import Parameters.
Import QG QQ.
Import Qaa Qbq QaZ Qad.
Import SourceSemantics.
Import Qab Qak QaJ.
Import lemmas.
Import Qav Qap Qdc.
Import Qac.
Import Qaz.
Import Qcd.
Import QaR.
Import alignment.
Import Qbd.
Import QbJ.
Import Qb6.
Import Qfy.
Import Qx6 Qou Qhw.
Import extra.
Import asm.
Import Qbx.
Import Ql6.
Import alist.
Import Qx6 Qhw.
Import QFO.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

 
Lemma seq_second_run {F} a c(s u:state 64 F):Nat.eqb(psize a)(psize c)=false ->child_run(Seq a c)s c u ->evaluate(a,s)=(None,u).
Proof. intros D R;inversion R;subst;[rewrite Nat.eqb_refl in D;discriminate D|assumption]. Qed.
Lemma bind_tail_run {F} k sh f args q(s u:state 64 F):code s=guest_table ->body_differs f q=true ->
child_run(DecCall k sh f args q)s q u ->exists body ls rt val z,QJ.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),z) /\shape_of val=sh /\u=set_var k val(set_locals(locals s)z).
Proof.
intros C D R;inversion R;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>rewrite(entry_body_differs _ _ _ _ _ _ C E)in D;discriminate D end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption]|reflexivity]]].
Qed.
Example sys_route_split:sys_route_edges=seq_second::binding_tail::path_after_ext.
Proof. vm_compute;reflexivity. Qed.
 
Theorem system_prefix_of_route {F}(sys sc:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route sc ->
exists mid ls rt ev ef,evaluate(QcC.fresh_tx_call,sys)=(None,mid) /\
QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](function_body guestFn_ext_code_of)ls rt /\
evaluate(function_body guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(Return ev),ef) /\
reached(function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid /\
reached(function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail(set_var(strlit "code")ev(set_locals(locals mid)ef)) /\
follows_route path_after_ext system_ext_tail(set_var(strlit "code")ev(set_locals(locals mid)ef))system_route sc.
Proof.
intros C R;destruct sys_route_checked as(Chk & Dst & Mk).
pose proof(rel_sound _ _ _ _ _ Chk C R Mk)as Route;rewrite sys_route_split in Route,Dst.
change(function_body guestFn_process_unchecked_system_transaction)with(Seq QcC.fresh_tx_call system_after_new)in Route,Dst,R|-*.
destruct Route as(b1 & u1 & D1 & R1 & b2 & u2 & D2 & R2 & Rest).
cbn[descend]in D1;injection D1 as <-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[D0 Dst];apply negb_true_iff in D0.
pose proof(seq_second_run _ _ _ _ D0 R1)as Fresh.
change system_after_new with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail)in D2,R2,Dst.
cbn[descend]in D2;injection D2 as <-.
cbn[route_distinct]in Dst;apply andb_true_iff in Dst as[Db _].
pose proof(child_code _ _ _ _ C R1)as Cm.
destruct(bind_tail_run _ _ _ _ _ _ _ Cm Db R2)as(body & ls & rt & ev & ef & Ent & Run & _ & ->).
assert(Eb:body=function_body guestFn_ext_code_of).
{ destruct Ent as(vs & _ & L & _);unfold lookup_code in L;rewrite Cm in L.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L]. }
subst body.
pose proof(reached_child _ _ _ _ _ _(reached_root _ sys)R1)as Rmid.
exists u1,ls,rt,ev,ef;split;[exact Fresh|split;[exact Ent|split;[exact Run|split;[exact Rmid|split;[|exact Rest]]]]].
exact(reached_child _ _ _ _ _ _ Rmid R2).
Qed.

Lemma ext_entry_target {F}(x:state 64 F) ls rt:code x=guest_table ->
QJ.entry_call x(strlit "ext_code_of")[Var Local(strlit "target")](function_body guestFn_ext_code_of)ls rt ->
exists target,has_word x(strlit "target")target /\has_word(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C(vs & A & L & _).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals x)(strlit "target"))as[v|]eqn:V in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool eqn:Ok in L;[injection L as Els _;subst ls|discriminate L].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(shaped_one v(eq_sym Sh))as(w & ->);exists w;split;[exact V|].
unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
 


 
End QK0.

Module Qalm.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa QG Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY Qat QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr QaA Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Qjn Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import extra.
Import option.
Import QaF QaO QgT QmZ Qcy.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK QbZ QdH Qas Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QaM QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import Qgb QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QcC QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah Qly QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7 Qez.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QaP QK0 QFO.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

 
End Qalm.

Module QbGq.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa QG Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY Qat QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr QaA Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import alignment.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Qjn Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import extra.
Import option.
Import QaF QaO QgT QmZ Qcy.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK QbZ QdH Qas Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QaM QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import Qgb QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QcC QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah Qly QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7 Qez.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.
Import QFO.
Import QK0.
Import QaY.
Import Qfp.
Import Qai QeA QZ QfV QfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdx Qah Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QU QaN QcK Qcl ProtectedGlobal Qbv QbY Qay.
Import Parameters.
Import Qbb Qbr Qfa QG Qbm QbN QeG Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qbc Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import Qav QY Qat QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QdW QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr QaA Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz.
Import Qgs Qb3.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbd.
Import Qay0 Qad5.
Import Qaw Qxc Qbk.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import alignment.
Import QbT QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qa7.

Import QaH Qg6 Qh2 QpH QbS.
Import Q1G.
Import Qahj Qay0 QcV QaP.
Import QFO QK0 Qalm.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

 
End QbGq.

Module Qaax.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaS QG Qag.
Import asm.
Import QU.
Import QeQ Qcy.
Import Qbm.
Import Qaf.
Import Parameters.
Import QaV QaZ Qa5 Qan.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qbn.
Import QcU.
Import QeC.
Import Qco.
Import extra.
Import option.
Import list.
Import QbX.
Import Qfe.

Import Qc7.
Import Qai.
Import QY.
Import Qk3.
Import Qeq.
Import QiI.
Import QgN.


Import Qyr.
Import QbE.
Import Q1o.

Import QkN QcU Q56 Q1C Qaa.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Theorem reached_root_message_path {F}(start x:state 64 F) msg:code start=guest_table ->
reached QG.entry_call start root_open x ->has_word x(strlit "msg")msg ->
exists en,reached QG.entry_call start process_body en /\has_word en(strlit "msg")msg /\memory_globals x=memory_globals en /\reached process_body en root_open x.
Proof.
intros C Site Msg;destruct root_parent_chain as(A & B & D & G).
destruct(recover_sole_parent _ _ _ _ _ A C Site eq_refl) as(s1 & At1 & E1).
destruct(recover_sole_parent _ _ _ _ _ B C At1 eq_refl) as(s2 & At2 & E2).
destruct(recover_sole_parent _ _ _ _ _ D C At2 eq_refl) as(s3 & At3 & E3).
destruct(recover_sole_parent _ _ _ _ _ G C At3 eq_refl) as(en & At & E).
assert(Path:reached process_body en root_open x).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact E3]|exact E2]|exact E1]. }
change(child_run (Seq depth_guard_command guarded_open) en guarded_open s3) in E.
inversion E;subst;match goal with R:evaluate(depth_guard_command,_)=(None,_) |- _=>apply depth_guard_state in R;subst end.
unfold guarded_open in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
unfold parent_bind in E2;inversion E2;subst;unfold parent_cont_bind in E1;inversion E1;subst.
eexists;split;[exact At|split;[|exact(conj eq_refl Path)]];unfold has_word in Msg|-*;cbn [set_locals set_var locals] in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem recover_caller_path {F} mark fn body arg sites (start en:state 64 F):
caller_catalogue mark fn body arg sites ->code start=guest_table ->reached QG.entry_call start body en ->
exists p s m,List.In p sites /\reached QG.entry_call start p s /\has_word s arg m /\has_word en(strlit "msg")m /\memory_globals en=memory_globals s /\reached p s body en.
Proof.
intros ((D & P) & Header & Off & Initial & Fn & Only & Args) C R.
destruct(reached_incoming _ _ _ D P QG.entry_call start en body C Initial Off R Header) as(p & s & At & Edge & [Bad|(f & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _ (reached_root p s) Edge)as Path.
unfold message_named in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ C At Marked) as Member;change(List.In p (route_sites fn)) in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg]) by(destruct p;cbn [calls_here] in Args,Here;tauto || congruence || intuition congruence).
subst xs;destruct Enter as(vs & A & L & Tick).
cbn [extra.OPT_MMAP eval] in A;destruct(FLOOKUP(locals s)arg) as[v|] eqn:V in A;[injection A as <-|discriminate].
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool eqn:Ok in L;[injection L as <- <-|discriminate].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(shaped_one v(eq_sym Sh))as(m & ->).
exists p,s,m;split;[exact Member|split;[exact At|split;[exact V|split;[|exact(conj eq_refl Path)]]]].
unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qaax.

Module QaJj.
Import QZ.
Import Qxk.
Import Qbk Qaw.
Import Qc7.

Import QaS.
Import Qaz.
Import QaY.

Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah Qbh QU.
Import Parameters.
Import QG Qag QQ.
Import Qaa QbI QaZ Qa5 Qad Qae.
Import SourceSemantics.
Import Qab Qak Qa3 QaJ.
Import Qdh.

Import lemmas.
Import Qav QY Qap Qdc.

Import QaP.
Import Qax.

Import Qb1.

Import Qc4 QcV Qac.

Import Qa2 Qar Qcd.
Import QaR.

Import alignment.
Import QbT Qbd.
Import QbJ.

Import QHn Ql6 Qhk QmV QmX QC0 Qbx.
Import QqB Qr4.
Import Qfy QsV.
Import QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q2h QmE.
Import Q0A QeC Qeq.

Import QiI.
Import QaW.

Import Qco.

Import extra.
Import option.

Import Qas Qh1.

Import Qxc.

Import QgN.
Import asm.
Import list.
Import alist.

Import Q06.

Import QeQ.

Import Qfe.
Import Qk7.

Import Qyr.

Import QbE.

Import Q1o.

Import Q56.
Import Qqd.

Import Qpd.
Import Qc6 Q7x.


Import Qoj.

Import QWD.
Import Q7j.

Import ffi.

Import QcC.

Import Qi6.
Import QvU.

Import QzE.
Import QcV QaP.
Import QFj.

Import QFO.
Import QK0.

Import Qahj.

Import Qas.
Import QaY.

Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah Qbh QU.
Import Parameters.
Import QG Qag QQ.
Import Qaa QbI QaZ Qa5 Qad Qae.
Import SourceSemantics.
Import Qab Qak Qa3 QaJ.
Import Qdh.

Import lemmas.
Import Qav QY Qap Qdc.

Import QaP.
Import Qax.

Import Qb1.

Import Qc4 QcV Qac.
Import Qaz.
Import Qa2 Qar Qcd.
Import QaR.
Import Qbd QbT Qi6.
Import alignment.
Import QzE.





Import QcC.
Import QFj Qho Qas Qbd QbJ.
Import QFO QK0.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

 
Definition block_rows_entry {F}(s:state 64 F)(bs pl rows n bo arr log:word 64)(region:builder_region):=
exists hp items,heap_ptr_at s hp /\List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr region hp)items /\List.NoDup(map table_address items) /\
forall b len,withdrawal_block_regions bs pl rows n log bo arr region hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.




Theorem fresh_entry_instances {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcC.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcC.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->block_rows_entry s bs pl rows n bo arr log region ->
exists hp stop old fresh,heap_ptr_at s hp /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row t hp)tx_rows fresh /\
List.NoDup(map table_address(old++fresh)) /\instance_group t stop(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region hp)hp)(old++fresh) /\
w2n bs+80<=w2n hp /\w2n hp+72<=w2n stop /\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region hp)hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0 (hp & old & H & Bind & Group & Unique & Bounds).
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists hp,stop,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bind).
- split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Group Unique ltac:(lia) Layout)|].
split.
+ apply(extend_by_transaction s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+ split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
Theorem fresh_entry_tables {F}(start s t:state 64 F)lower bs pl rows n bo arr log(region:builder_region):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcC.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcC.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
block_rows_entry s bs pl rows n bo arr log region ->exists tx,active_block_transaction_tables t bs pl rows n bo arr tx log region.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(fresh_entry_instances start s t lower bs pl rows n bo arr log region M Base At U P Cut Run Low Init)
as(tx & hp & old & fresh & _ & Ts & Hp & Al & Hi & Block & Tx & Unique & Group & Bfit & Tfit & G & Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.


Import QgN.
Import Qaax.





 
End QaJj.

Module QcOd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qb7 Qbu QcL.
Import extra.
Import Qag Qa4 QbC Qyn.
Import Qgb QaM.

Import Qtg Qxf Qme Qbt.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Section Prefix.
Context {F:Type}.
Variables (start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).






End Prefix.
End QcOd.

Module QlR.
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
Import QJ Qaf Qaa Qbu QaL.
Lemma cut_path_reaches {F} mark target(u:state 64 F) p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply reached_trans;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];
eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
End QlR.

Module QaAM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaP Qao QcV Qb3 Qqn QlX QcC QbZ QtK QEK QmD QY Qad Qae QdW Qay.
Import QkO Qac QHZ QQj QG3.
Import Qme QhZ QMd QbJ Qas QdH QaL Qez Qa5 Qjn Qbx Qat QZR Qcy Qbh QaA QaY Qbz.
Import QFU Qb7 Qbu QcL.
Import extra.
Import Qag Qa4 QbC Qyn.
Import Qgb QaM.
Import Qbt.
Import Qtg Qxf.
Import Qxk.
Import Qbk Qaw.
Import Qc7.
Import Qba.
Import QaS Qcv.
Import Qaz.
Import Qfp.
Import QeA QZ QfV QfN.
Import Qdx Qah Qce Qd9 Qeo Qch Qc8 QaN QcK Qcl ProtectedGlobal Qbv QbY.
Import Qbb Qbr Qfa Qbm QbN QeG Qau Qa1 Qaj.
Import QbI QaV Qcz Qew Qfc QcI QdX Qbq QaZ Qan QbR.
Import QcH QdF Qa3 Qbw Qdl QaJ QaD QcF Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import lemmas.
Import QdZ Qap Qdc.
Import QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp.
Import QfR Qfo QfO QfD Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV.
Import Qgc Qge.
Import Qf7 Qgf Qcg.
Import Qax Qgn Qgl Qgm Qfr Qek.
Import Qgp Qgi Qc1 QfW QcT.
Import Qgq Qgj QfP QfI QfJ Qdz.
Import Qgs.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QdM.
Import QeH.
Import Qet Qa2 Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import Qey Qgx QbG Qam.
Import QbT Qbd QeL Qdp.
Import Qbe Qfk Qb8.
Import Qhj.
Import Qfx Qbn QHn Ql6 Qhk QmV QmX QC0.
Import QqO QqB Qr4 Qb6.
Import QY3 QYK Qfy QsV.
Import QZx QLt QGs QJV QKY Qvy QcU.
Import Qk3 QFk Q86 Q2h Qr6 QmE QuB.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QrP QYv QzI Qh0 Qd3 QGr Qe2 QbA.
Import QPJ.
Import Q9M QiI QtC Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW QaK.
Import Q6f.
Import QaiZ QajE QgK Qct.
Import Q7z Qaav Qabu QdN QN5 Qd6.
Import Qaje.
Import Qaim.
Import Q9N.
Import QakL.
Import QGS Qcu.
Import Qajf Qna.
Import QajF.
Import Qaq QRH.
Import Qad5.

Import QER Q2K.

Import Qmz QaiK QRT Qco Q2g QfC QUw.
Import Qakf.
Import QsI Qai4 Qk4 QbL QbS.
Import Qakl QB7.
Import Qakm QkY.
Import QadI.
Import option.
Import QaF QaO QgT QmZ.
Import QaG QbH Qbo.
Import Q7A Qcm Qbl Q4w QRK Qh1 Qeu Qpw.
Import QoG.
Import QZ8 Q6v Qact.
Import QadZ Qxc Qcf.
Import QadJ.
Import Qa9 QaI QgN QhE Q8z QaC.
Import asm.
Import list.
Import alist.
Import Qdn Qdb QdO Qvd Qjy Qee Qlu QfH QsO Qfd QrT QWK.
Import Qaam Qef.
Import Qb0 Qd1 Qh3 Qht QtD Q1C.
Import Q55 QadK Q06.

Import Q5m.
Import QagH.
Import QrJ Qrj.
Import QajV.
Import Q1b.
Import QbX QeX.
Import Qck.
Import QgH QeQ.
Import QkN.
Import QbD Qa6 Qfe QgO Qlq Qm3 Qa8 Qnb.
Import Qk7 Qdj QhX Qda.
Import QcD Qk0 Qjb QeZ.
Import Qn3.
Import Qej.
Import Qaju.
Import QaiW Qod Qgd.
Import QNo.

Import QoS Qdk Qfb.
Import Q6P.

Import QaB QbQ QaT QfG Qci QgZ.
Import QnC.
Import Qkk Qih.
Import QSw.
Import QSF Qcc.
Import Qem Qer.
Import QwJ Qcs.
Import Qada.
Import Qu0 QUl Qv5 QR0 Qjo Qyr Qev.
Import Qg8.
Import QbE Qi7 QdT.
Import QajT.
Import Qft.
Import Qbs QpO.
Import Q1o Q8x.

Import Qvx.
Import Q56.
Import Qqd.
Import Qfn QG1.
Import QP5 QdG QgF.
Import QoL.
Import Qu1 Qns.
Import QagW Qajt QsU.
Import QakG Qajc QNU QN6.
Import QMp QW1.
Import Qpd.
Import Qc6 Q7x.

Import Qafb.
Import QAn QTX.
Import QEk QadF.
Import QhT.
Import Qaij Qoj.
Import Qakn QIR QaiY QakM QakN QakO QFp.
Import QsP QhN.
Import QrZ Qrv Qnq QkS.
Import QJa Qcb QhY Qhe.
Import QLs.
Import QWD.
Import Q7j.
Import QaeF.
Import QEt Qa0 Qnt.
Import QIt Qahe QagV.
Import Qf1 QGp QfE.
Import Qoi.
Import ffi.
Import QiQ.
Import QzO QadU.
Import Qajd.
Import Q84 QJ2 Qaau.
Import Qe4.
Import QabS.
Import Qabb.
Import Qadp.
Import Qs2 Qqk.
Import Qahf Q3T.
Import QaiI Qad4 QIE.
Import Qw0 Qaah Qly QafU.
Import Qh8 QjB.
Import QaiX.
Import Qake QU9.
Import QakF.
Import QXm.
Import QeU QkU QgP QbP QdS QbV.

Import Qhn QjG Qiv Qig.
Import Qkn Qhc QkQ QgJ Qk2 QjO Qi5 Qje Qhg QcG.
Import Qg7.
Import Qj6.
Import QiY QlD Qkp QeR QdQ.
Import QkV.
Import Ql5 Qmv.
Import Qgt Qd0 Qld QjD Qjh.
Import QlZ QlT.
Import Qk5 Qmj Qmi QmW Qml.
Import Qmr.
Import QlO Qmn QhJ.
Import QmI.
Import Ql8 Qj0 Qeh.
Import Qmo QlJ QhA.
Import QkZ Qlz QmC QlW QjY Qmq.
Import Qny QlE Qnm QnD.
Import QnE QnH QmL QkM.
Import Qie QbU Qit Qkr.
Import Qjl Qjs.
Import QhL QcB Qcx.
Import Qe9 QgY.
Import Qnd Ql4 QnQ.
Import Qrs QhO Qgg QuT Qn2.
Import QmK.
Import Qq4 QrI.

Import Qj7 QcX Qes.
Import QEB Qy9 QiT QpF.
Import QGd QDm QvY.
Import QFR QFa Qkf.
Import QF3.

Import Qi6.
Import QvU.
Import QWM.
Import QfZ Qdg.
Import Qjc.

Import QjC Qj9 Qka QhF Qe7 QcE QcS.
Import QjE Qg4 Qib.
Import Qfq.
Import Qg3 QeN.
Import Qkb Qg2.
Import QjQ.
Import Qkg Qeb Qgh.
Import QiK QjN.
Import Qkh Qki.
Import QjS Qei.
Import QcQ Qdt.
Import QkR Qdw QiU QfX Qh7 QjW QkE Qju Qh9 Qjj QhM.
Import Qg5 QQi QPZ.
Import Qjq QCZ.
Import QVA.

Import Qi8.


Import Qnj.
Import QzE.
Import Qahj Qay0.
Import QFj.
Import Qil Qe3 Qff Qia.
Import Qajw Qakc.
Import Qakd.

Import QFO.
Import QK0.

Import QaH Qg6 Qh2 QpH.
Import Q1G.
Import Qalm.
Import Qlg QboO QiM Qby.

Import Qcw QhU Qdf Qds QjV Qp4 Qho QJH QEP Qdy QcM Qpt Qi9 QHm.
Import Qdu QfL QnA.
Import QCg.
Import QbGq.

Import Qa2L.
Import QbW QbK.
Import QaJj.


Import QpL.
Import QlA Ql7.
Import QDA.
Import QDv.
Import QlS Qru QEr.
Import QjK.
Import QEj.
Import QEM.
Import QrH Qhb.
Import QyZ QGI.
Import Qc2.
Import QwC QlY QcY Qne.
Import Qxm Qsg.
Import Qj4 QKI QjA.
Import QbM Qbf QoB.
Import QmT Qg1.
Import Qc5 QGK Qmk QiO QjL QaU.

Import QbO Qcn.
Import Q2F.
Import Q93 QE9.

Import QLZ QL0 QQt QwZ Qkc.
Import QDe Qa0l QaY0.
Import Qa37 QazP Q6M QRS.
Import QaNg Qa38 QaSG QapE Qao6 QaXG QSQ Qa2Y.
Import Q2Y.

Import QcOd Qxf QbZ Qbp QeY Quk QcR Qyn QG3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 




Definition prefix_readers:=map strlit ["tx_chain_id";"validate_transaction";"calculate_total_blob_gas";"fee_mul";"min";"u256_sub";"tx_has_access_list";"tx_is_blob";"tx_is_setcode"].
Definition prefix_reader f:=existsb(fun k=>bool_decide(f=k))prefix_readers.
Example prefix_readers_checked:forallb(arithmetic_reader 8)prefix_readers=true.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_read_env {F}:@read_env F prefix_reader.
Proof.
intros f R;apply(arithmetic_reader_sound 8);unfold prefix_reader in R;apply existsb_exists in R as(k & In & E).
apply bool_decide_spec in E;subst k;pose proof prefix_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition prefix_writers:=map strlit ["encode_transaction";"alloc";"recover_sender_with_chain_id";"check_transaction";"get_account";
"calculate_blob_gas_price";"increment_nonce";"set_account_balance";"te_new";"msg_new";"htab_new";"keccak256";"htab_set";"memcpy";"compute_contract_address"].
Definition prefix_writer f:=existsb(fun k=>bool_decide(f=k))prefix_writers.
Definition residual_leaf(p:prog 64):=match p with panLang.Store _ _|panLang.StoreByte _ _|Assign Global _ _=>true|_=>false end.
Definition prefix_leaf p:=arithmetic_read_only prefix_reader p || residual_leaf p.
Definition prefix_callee f:=prefix_reader f || prefix_writer f.

Fixpoint spine_pieces(mark:prog 64->bool)(p:prog 64):list(prog 64+prog 64):=
if mark p then [] else match p with
|Seq a b=>inl a::spine_pieces mark b |Dec _ _ _ b=>spine_pieces mark b |DecCall _ _ _ _ q=>inr p::spine_pieces mark q |_=>[] end.
Definition piece_ok leaf callee(x:prog 64+prog 64):=match x with
|inl a=>invariant_check leaf callee a |inr(DecCall _ _ f _ _)=>callee f |inr _=>true end.
Definition piece_sites leaf(x:prog 64+prog 64):=match x with inl a=>invariant_sites leaf a |inr q=>[q] end.
Definition spine_sites leaf mark p:=flat_map(piece_sites leaf)(spine_pieces mark p).

Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Variables (leaf:prog 64->bool)(callee:funname->bool)(mark:prog 64->bool).
Theorem spine_check_sound p:
forallb(piece_ok leaf callee)(spine_pieces mark p)=true ->
(forall q,List.In q(spine_sites leaf mark p) ->leaf q=true ->preserves_phrase root start P q) ->
(forall q f args,List.In q(spine_sites leaf mark p) ->callee f=true ->calls_here q f args ->preserves_invocation root start P q f args) ->
spine_ok root start P mark p.
Proof.
induction p;intros Ck L C;unfold spine_sites in L,C;cbn[spine_ok spine_pieces]in Ck,L,C|-*;
destruct(mark _)eqn:Mk;try exact I;cbn[forallb flat_map piece_ok piece_sites]in Ck,L,C|-*;try exact I.
- exact(IHp Ck L C).
- apply andb_true_iff in Ck as(A & B);split.
+ apply(checked_sites_sound root start P same leaf callee p1 A);intros;[eapply L|eapply C];try eassumption;apply in_or_app;left;assumption.
+ apply IHp2;[exact B|intros;eapply L;[apply in_or_app;right;eassumption|assumption]|intros;eapply C;[apply in_or_app;right;eassumption|assumption|assumption]].
- apply andb_true_iff in Ck as(A & B);split.
+ apply C with(f:=m0);[left;reflexivity|exact A|split;reflexivity].
+ apply IHp;[exact B|intros;eapply L;[right;eassumption|assumption]|intros;eapply C;[right;eassumption|assumption|assumption]].
Qed.
End Sound.

Import Qqa QmD QlR.



Section Ordinary.
Context {F:Type}.
Variables (start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(fun s:state 64 F=>transaction_request_invariant bo arr pl rows n bs cells s).
Definition prefix_core(s:state 64 F):=inv s /\mapped s /\be s=be start.
 
Definition prefix_inv(s:state 64 F):=exists t,memory_globals t=memory_globals s /\prefix_core t.







Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding(transaction_after_fresh false)).
 


End Ordinary.
End QaAM.
