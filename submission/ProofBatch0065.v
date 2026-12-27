From Candidate Require Import ProofBatch0059 ProofBatch0063 ProofBatch0013 ProofBatch0012 ProofBatch0000 ProofBatch0004 ProofBatch0014 ProofBatch0022 ProofBatch0005 ProofBatch0064 ProofBatch0055 ProofBatch0043 ProofBatch0047 ProofBatch0054 ProofBatch0023 ProofBatch0015 ProofBatch0024 ProofBatch0018 ProofBatch0042 ProofBatch0034 ProofBatch0045 ProofBatch0026 ProofBatch0060 ProofBatch0052 ProofBatch0035 ProofBatch0061 ProofBatch0056 ProofBatch0009 ProofBatch0044 ProofBatch0030 ProofBatch0038 ProofBatch0046 ProofBatch0001 ProofBatch0053 ProofBatch0039 ProofBatch0051 ProofBatch0036 ProofBatch0027 ProofBatch0007 ProofBatch0033 ProofBatch0019 ProofBatch0006 ProofBatch0049 ProofBatch0037 ProofBatch0029 ProofBatch0050 ProofBatch0011 ProofBatch0003 ProofBatch0016 ProofBatch0040 ProofBatch0028 ProofBatch0058 ProofBatch0057 ProofBatch0025 ProofBatch0008 ProofBatch0032 ProofBatch0041 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qbmm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbbP Qbjx Qbya QaXI QbX QJd Qdv QdO.
Local Abbreviation block:=(function_body guestFn_execute_block).
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition shape(p:prog 64):bool:=match p with
DecCall _ _ f _ (DecCall _ _ g _ _)=>bool_decide(f=strlit "htab_copy") &&bool_decide(g=strlit "htab_new")|_=>false end.
Local Definition named(f:funname):=bool_decide(f=strlit "compute_state_root").
Local Example origin_checked:
forallb(declaration_origin shape named)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent shape(fun _=>false))(fun _=>true))(functions guestAst)=true /\
guest_callers(strlit "compute_state_root")=[strlit "execute_block"].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Transparent guest_table.
Local Opaque guestAst.
Theorem reached_replay_block_caller {F}(start entry:state 64 F):
code start=guest_table ->reached QG.entry_call start replay entry ->
exists en site caller args ls rt,reached QG.entry_call start block en /\lreach block en site caller /\
calls_here site(strlit "compute_state_root")args /\QJ.entry_call caller(strlit "compute_state_root")args replay ls rt /\entry=set_locals ls(dec_clock caller).
Proof.
intros C At;destruct origin_checked as(D & Parents & Names).
destruct(reached_incoming shape(fun _=>false)named D Parents QG.entry_call start entry replay C eq_refl eq_refl At eq_refl)
as(q & u & Path & _ & [Bad|(f & args & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(activation_split _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _(allcalls_reach _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP guest_table name)as[[params [pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Earlier Call Act)as Visited.
pose proof(allcalls_reach _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold guest_table in DF.
pose proof(calling_declaration(functions guestAst)name params pc r(strlit "compute_state_root")args DF A)as Owner.
change(List.In name(guest_callers(strlit "compute_state_root")))in Owner;rewrite Names in Owner;destruct Owner as[<-|[]].
rewrite(proj2 ProofBatch0059.QJd.declarations)in Decl;injection Decl as _ <- _.
exists(set_locals bindings(dec_clock s)),q,u,args,ls,sh;auto.
Qed.
End Qbmm.

Module QcvA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qbjx Q15 Qau6 QdR Qdv Qmp Qcj QaQF QbR QQ Qlw QbP.
Import QcU.
Import Qub QaKt Qbfl Qb1 QL3 Qbmm QKr QaL QgS QkI QbbP.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Theorem reached_replay_layout_origin {F}(start entry:state 64 F)(P:state 64 F->Prop):
mapped start ->reached QG.entry_call start replay entry ->
(forall b sys,reached QG.entry_call start beacon_call_site b ->reached beacon_call_site b system sys ->P(state_frame b)) ->
(forall b,reached QG.entry_call start beacon_call_site b ->forall p,block_index_assignment p=true ->
lexical_frame beacon_call_site b P p) ->
(forall b,reached QG.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b P replay_block_calls) ->
exists before upper,P(state_frame before) /\heap_ptr_at before upper /\has_word entry(strlit "out")upper /\
heap_ptr_at entry(heap_next upper(n2w 32)) /\memory entry=memory before /\memaddrs entry=memaddrs before /\be entry=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n heap_limit ->w2n upper+32<=w2n(heap_next upper(n2w 32))) /\w2n(heap_next upper(n2w 32))<=w2n heap_limit.
Proof.
intros M Visit Seed Index Calls.
destruct(reached_replay_block_caller start entry(proj1 M)Visit)as(en & p & caller & args & ls & rt & Block & At & Here & Enter & ->).
destruct(block_replay_beacon_prefix en caller p args(path_mapped _ _ _ _ M Block)At Here)as(b & sys & before & Beacon & First & Prefix & End).
pose proof(reached_trans _ _ _ _ _ _ Block Beacon)as Global.
pose proof(caller_path_lexical _ _ _ _ _ Prefix)as Path.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Path)))as Before.
assert(Checked:contextual_prefix_check block_index_assignment root_alloc_mark replay_block_calls beacon_call_site=true)by(vm_compute;reflexivity).
pose proof(lexical_prefix_state_frame beacon_call_site b P block_index_assignment root_alloc_mark replay_block_calls _ _ _ _
(path_code _ _ (proj1 M)_ _ Global)(Index b Global)(Calls b Global)Prefix Checked(lr0 _ _)(Seed b sys Global First))as Held.
destruct(replay_allocation_transfer before caller p args replay ls rt Before End Here Enter)as(upper & Hp & _ & Facts).
exists before,upper;exact(conj Held(conj Hp Facts)).
Qed.
End QcvA.

Module Qazu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qac Qae Qap QaH Qgo QqA Qar.
Open Scope N_scope.
Definition block_before_output {F}(start before:state 64 F)upper ws lo hi bs storage:Prop:=
w2n upper<=w2n heap_limit /\w2n sponge_frontier<=lo /\w2n sponge_frontier+16<=hi /\hi<=w2n ws /\w2n ws+8<=w2n upper /\
FLOOKUP(globals before)(strlit "ws")=Some(ValWord ws) /\registered_witness_layout start before ws lo hi /\
FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=w2n upper /\linked_block_index before bs /\
leaf_table_slot before bs 32(table_address storage) /\reusable_instance_ready before upper storage /\table_bytes storage=20 /\hi<=w2n(table_address storage).
End Qazu.

Module Qbu3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qac Qae Qap QaH Qgo QqA Qar Qbmm QbbP QT QJ Qaf QU QG QQ Qb0 Qbhn QaoD QY Qad Qau6.
Import Qazu.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem prepared_entry_from_allocation {F}(start s entry:state 64 F)upper:
heap_ptr_at s upper ->has_word entry(strlit "out")upper ->heap_ptr_at entry(heap_next upper(n2w 32)) ->
memory entry=memory s ->memaddrs entry=memaddrs s ->be entry=be s ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals entry)k=FLOOKUP(globals s)k) ->
(w2n upper<=w2n heap_limit ->w2n upper+32<=w2n(heap_next upper(n2w 32))) ->w2n(heap_next upper(n2w 32))<=w2n heap_limit ->
(exists ws lo hi bs storage,block_before_output start s upper ws lo hi bs storage) ->
exists ws lo hi bs storage upper cache,heap_ptr_at entry cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
has_word entry(strlit "out")upper /\placed_lexical_buffer entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\block_before_output start entry upper ws lo hi bs storage.
Proof.
intros H Out Hp Mem D Byte Globals Grow Cap (ws & lo & hi & bs & storage & Lim & Floor & Room & Hi & Fit & Ws & Layout & Bs & BsFit & Index & Slot & Ready & Width & Low).
specialize(Grow Lim);set(cache:=heap_next upper(n2w 32))in *.
exists ws,lo,hi,bs,storage,upper,cache;split;[exact Hp|split;[apply aligned_align|split;[exact Cap|split;[exact Out|split;[exists upper;split;[exact Out|lia]|split;[exact Grow|]]]]]].
unfold block_before_output;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite Globals by discriminate;exact Ws|split;[exact(registered_witness_layout_frame start s entry ws lo hi Layout D Byte ltac:(now rewrite Mem)ltac:(intros;now rewrite Mem))|]].
split;[rewrite Globals by discriminate;exact Bs|split;[exact BsFit|]].
assert(Slots:forall off tab,leaf_table_slot s bs off tab ->leaf_table_slot entry bs off tab).
{ intros off tab(Dom & V);split;[now rewrite D|unfold gas_cell in *;now rewrite Mem]. }
split.
- destruct Index as(old & row & Old & Field & Row & Size);unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
exists cache,row;split;[exact Hp|split;[exact(Slots _ _ Field)|split;[|exact Size]]].
exact(cache_heap_advance entry upper cache row(truncate_row_data s entry upper row Mem D Byte Row)ltac:(lia)).
- exact(conj(Slots _ _ Slot)(conj(ready_same_memory s entry upper storage Ready D Byte Mem)(conj Width Low))).
Qed.
End Qbu3.

Module QaAK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qac Qae Qap QaH Qgo QqA Qar.
Open Scope N_scope.
Import Qazu Qjd Qb0 Qad QY QU.
Definition live_replay_block {F}(start s:state 64 F):Prop:=exists hp ws lo hi bs storage,
heap_ptr_at s hp /\block_before_output start s hp ws lo hi bs storage.
Lemma live_replay_block_transfer {F}(start s t:state 64 F):
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
(forall key,key<>strlit "bal_index" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
live_replay_block start s ->live_replay_block start t.
Proof.
intros M D B G(hp & ws & lo & hi & bs & storage & H & Limit & Floor & Room & Hi & Fit & Ws & Layout & Bs & BsFit & Index & Slot & Ready & Width & Bound).
assert(Heap:forall top,heap_ptr_at s top ->heap_ptr_at t top)by(intros top;unfold heap_ptr_at;rewrite G by discriminate;auto).
assert(Slots:forall off tab,leaf_table_slot s bs off tab ->leaf_table_slot t bs off tab).
{ intros off tab(Dom & V);split;[now rewrite D|unfold gas_cell in *;now rewrite M]. }
exists hp,ws,lo,hi,bs,storage;split;[exact(Heap _ H)|].
unfold block_before_output;split;[exact Limit|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[rewrite G by discriminate;exact Ws|split;[exact(registered_witness_layout_frame start s t ws lo hi Layout D B ltac:(now rewrite M)ltac:(intros;now rewrite M))|]].
assert(NewReady:reusable_instance_ready t hp storage).
{ destruct Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes storage) _ Content (N.le_refl _) W eq_refl D B);intros;now rewrite M. }
split;[rewrite G by discriminate;exact Bs|split;[exact BsFit|split;[|exact(conj(Slots _ _ Slot)(conj NewReady(conj Width Bound)))]]].
destruct Index as(top & row & Old & Field & Rep & Size);exists top,row;exact(conj(Heap _ Old)(conj(Slots _ _ Field)(conj(truncate_row_data s t top row M D B Rep)Size))).
Qed.
Lemma bal_index_replay_layout {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->live_replay_block start s ->live_replay_block start t.
Proof.
intros E Own;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;try exact Own.
lazymatch goal with |- live_replay_block _ ?fin=>apply(live_replay_block_transfer start s fin eq_refl eq_refl eq_refl);[|exact Own] end.
intros key Ne;cbn[set_kvar set_global set_var set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma live_replay_block_frame {F}(start s t:state 64 F):
state_frame t=state_frame s ->live_replay_block start s ->live_replay_block start t.
Proof.
intros E;apply(live_replay_block_transfer start s t (f_equal (@memory 64 F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)).
intros key _;change(FLOOKUP(globals(state_frame t))key=FLOOKUP(globals(state_frame s))key);now rewrite E.
Qed.
End QaAK.

Module Qbyi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qac Qae Qap QaH Qgo QqA Qar.
Open Scope N_scope.
Import Qazu Qjd Qb0 Qad QY QU.
Import Qbi Qh3 QaAK Qd1 QaX Qam QZ.
Lemma replay_old_row_words {F}(s t:state 64 F)hp row:
reusable_instance_ready s hp row ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
forall b n a,instance_segments row b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros(Base & Width & Wide & Content) Old b n a Seg Cell.
destruct(reusable_table_contents_segments s hp _ _ _ _ Content Base Wide b n Seg)as(_ & _ & Top).
apply Old;unfold contained_word in Cell;lia.
Qed.
Theorem live_replay_block_older {F}(start s t:state 64 F)old next:
heap_ptr_at s old ->heap_ptr_at t next ->w2n old<=w2n next ->w2n next<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n old ->memory t a=memory s a) ->
live_replay_block start s ->live_replay_block start t.
Proof.
intros H N Grow Max D Byte W B Old(hp & ws & lo & hi & bs & storage & Ptr & Lim & Floor & Room & Hi & Fit & Ws & Layout & Bs & BsFit & Index & Slot & Ready & Width & Low).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Slots:forall off tab,off+8<=80 ->leaf_table_slot s bs off tab ->leaf_table_slot t bs off tab).
{ intros off tab Bound(Dom & V);split;[now rewrite D|unfold gas_cell in *;rewrite Old;[exact V|rewrite frame_slot_offset by(pose proof(w2n_lt old);lia);lia]]. }
assert(Rows:forall row,truncate_row s old row ->truncate_row t next row).
{ intros row R;apply(widen_truncate_row t old next row Grow);apply(truncate_row_segments s t old row R D Byte);exact(replay_old_row_words s t old row(proj1 R)Old). }
exists next,ws,lo,hi,bs,storage;split;[exact N|]. unfold block_before_output.
split;[exact Max|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[lia|]]]]].
split;[now rewrite W|split;[exact(registered_witness_layout_frame start s t ws lo hi Layout D Byte (Old ws Fit)ltac:(intros a L U;apply Old;lia))|]].
split;[now rewrite B|split;[lia|split]].
- destruct Index as(top & row & Hp & Field & Rep & Size);unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
exists next,row;exact(conj N(conj(Slots 72 _ ltac:(lia) Field)(conj(Rows row Rep) Size))).
- split;[exact(Slots 32 _ ltac:(lia) Slot)|split;[|exact(conj Width Low)]].
pose proof(replay_old_row_words s t old storage Ready Old)as Equal.
destruct Ready as(Base & Wd & Wide & Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
exact(reusable_contents_frame s t old next _ _ _ (table_lanes storage)_ Content Grow Wd eq_refl D Byte Equal).
Qed.
End Qbyi.

Module Qb9b.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6K QaVq Qb1 QG QN QT QJ Qaf Qan Qa9 Qab QQ Qdk Qfb Qai Qdy Qjb QaN QaG Qad Qce Qcl Qdx Qay QdK Qac Qap QcC Qao Qav Qak QbN QiC QgZ Qax Qae Qch.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbyi QaAK Qah Qlf QavU Qbb Qjb Qbyb.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Import Qjr QhL QcK QgV Qgh Qfo Qjs QcB QbR Qa8d Qcu2 QkP Qcx.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Lemma checked_returning_heap_floor {F}(p:prog 64)(s t:state 64 F)low ret:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->excludes_site mem_init_mark after_memory_init p=true ->
allocated_through low(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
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
Theorem decoder_replay_layout {F}(start s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->
live_replay_block start s ->live_replay_block start t.
Proof.
intros M(hp & fp & sp & Ptr & Ord)Run Own.
assert(Cap:w2n hp<=w2n heap_limit)by exact(proj1(proj2 Ord)).
destruct(checked_returning_heap_floor decode s t(w2n hp)ret(proj1 M) eq_refl eq_refl eq_refl
ltac:(exists hp;exact(conj(proj1 Ptr)(conj(N.le_refl _)Cap))) Run)as(next & Pn & Grow & Max).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exact(live_replay_block_older start s t hp next(proj1 Ptr)Pn Grow Max D Byte
(run_keeps_key (strlit "ws")outside_state_init (proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)
(run_keeps_key (strlit "bs")after_init_name (proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)
(fun a Low=>transaction_decoder_old_word s t hp fp sp a ret M Ptr Ord Low Run)Own).
Qed.
End Qb9b.

Module Qb1o.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6K QaVq Qb1 QG QN QT QJ Qaf Qan Qa9 Qab QQ Qdk Qfb Qai Qdy Qjb QaN QaG Qad Qce Qcl Qdx Qay QdK Qac Qap QcC Qao Qav Qak QbN QiC QgZ Qax Qae Qch.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbyi QaAK Qah Qlf QavU Qbb Qjb Qbyb.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Lemma fresh_replay_layout {F}(start s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->
live_replay_block start s ->live_replay_block start t.
Proof.
intros M(hp & fp & sp & Ptr & Ord)Run Own.
pose proof(fresh_transaction_preserves s t ret(n2w 0)M Run hp fp sp Ptr Ord ltac:(pose proof(proj1 Ord);change(w2n(n2w 0:word 64))with 0;assert(8<=sourceBase)by(vm_compute;discriminate);lia))as(next & Pn & On & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(live_replay_block_older start s t hp next(proj1 Ptr)(proj1 Pn) Grow ltac:(change(w2n heap_limit)with 2952790016;exact(proj1(proj2 On))) D Byte);[| | |exact Own].
- exact(run_keeps_key (strlit "ws")outside_state_init (proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(run_keeps_key (strlit "bs")after_init_name (proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(fresh_transaction_preserves s t ret a M Run hp fp sp Ptr Ord Low)as(q & _ & _ & _ & Equal);exact Equal.
Qed.
End Qb1o.

Module QbbQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdK QeT Qac Q2u Qjg QN QJ QaKt QgS.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint returning_frame_reader(depth:nat) f:bool:=
if bool_decide(f=strlit "trap_with") then true else match depth with
| O=>false | S d=>match FLOOKUP guest_table f with
|Some(_, (p,_))=>checked_frame_control fee_primitive (returning_frame_reader d)p | None=>false end end.
Lemma returning_frame_reader_sound {F} root(start:state 64 F)P depth:
code start=guest_table ->returning_frame_calls root start P(returning_frame_reader depth).
Proof.
intros C;induction depth as[|d IH];intros f vs p ls rt Safe L;cbn[returning_frame_reader]in Safe;
destruct(bool_decide(f=strlit "trap_with"))eqn:Leaf.
1,3:apply bool_decide_spec in Leaf;subst f;unfold lookup_code in L;rewrite trap_lookup in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];intros s t ret R Run;exact(False_rect _ (trap_excludes_return _ _ _ Run)).
- discriminate Safe.
- destruct(FLOOKUP guest_table f)as[[args [b sh]]|]eqn:D;[|discriminate Safe].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
intros s t ret R Run;exact(checked_normal_frame_control root start P C fee_primitive (returning_frame_reader d) IH (primitive_frame_control root start P) b Safe s t _ R Run Logic.I).
Qed.
Definition replay_block_writer f:=replay_block_calls f && negb(returning_frame_reader 8 f).
Example validation_preserves_block_state:returning_frame_reader 8(strlit "validate_block_access_list_gas_limit")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem replay_block_writer_frames {F} root(start:state 64 F)P:
code start=guest_table ->lexical_frame_calls root start P replay_block_writer ->lexical_frame_calls root start P replay_block_calls.
Proof.
intros C Other site caller f args body ls rt At Here Mark Enter.
destruct(returning_frame_reader 8 f)eqn:Pure.
- exact(call_at_lexical_site root start P _ site caller f args body ls rt C(returning_frame_reader_sound root start P 8 C)At Here Pure Enter).
- exact(Other site caller f args body ls rt At Here ltac:(unfold replay_block_writer;now rewrite Mark,Pure) Enter).
Qed.
End QbbQ.

Module Qbmn.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6K QaVq Qb1 QG QN QT QJ Qaf Qan Qa9 Qab QQ Qdk Qfb Qai Qdy Qjb QaN QaG Qad Qce Qcl Qdx Qay QdK Qac Qap QcC Qao Qav Qak QbN QiC QgZ Qax Qae Qch.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbyi QaAK Qah Qlf QavU Qbb Qjb Qbyb.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Import QdO Qb1o QbbQ QgS QaKt QAw.


Definition replay_mutating_block_call f:=replay_block_writer f && negb(bool_decide(f=strlit "state_fresh_tx")).
End Qbmn.

Module Qbjy.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6K QaVq Qb1 QG QN QT QJ Qaf Qan Qa9 Qab QQ Qdk Qfb Qai Qdy Qjb QaN QaG Qad Qce Qcl Qdx Qay QdK Qac Qap QcC Qao Qav Qak QbN QiC QgZ Qax Qae Qch.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbyi QaAK Qah Qlf QavU Qbb Qjb Qbyb.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import Qb9b Qbmn Qa8d QdO Qb1o QbbQ QgS QaKt QAw.


Definition remaining_replay_block_call f:=replay_mutating_block_call f && negb(bool_decide(f=strlit "decode_transaction")).
End Qbjy.

Module Qaak.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qac Qae Qap QaH Qgo QqA Qar.
Open Scope N_scope.
Definition ordered_replay_block {F}(s:state 64 F)(ws bs:word 64)storage:Prop:=
w2n ws+8<=w2n bs /\w2n bs+80<=w2n(table_address storage) /\
forall tab,leaf_table_slot s bs 72 tab ->w2n bs+80<=w2n tab.
End Qaak.

Module Qb9c.
Import QhL QgZ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma replay_pair_frame {F} primary secondary protect(s t:state 64 F):
state_frame t=state_frame s ->replay_table_pair primary secondary protect s ->replay_table_pair primary secondary protect t.
Proof.
intros Frame(hp & a & b & H & L & A & B & X & Y & R & Q & Apart & P).
exists hp,a,b;split;[unfold heap_ptr_at;rewrite(f_equal (@globals 64 F) Frame : globals t=globals s);exact H|].
exact(conj L(conj A(conj B(conj X(conj Y(conj(truncate_row_frame s t hp a Frame R)(conj(truncate_row_frame s t hp b Frame Q)(conj Apart P)))))))).
Qed.
Lemma replay_pair_alloc {F}(s t:state 64 F)primary secondary protect f args pc ls rt ret:
mapped s ->replay_allocators f=true ->replay_table_pair primary secondary protect s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->replay_table_pair primary secondary protect t.
Proof.
intros M A(hp & a & b & H & L & X & Y & Sa & Sb & R & Q & Apart & P)(vs & _ & Lookup & _) Run;rewrite(proj1 M)in Lookup.
destruct(returning_replay_allocation s t f vs pc ls rt hp ret A M H L Lookup Run)as((top & Ptr & Grow & Limit) & Old).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact X|split;[exact Y|split;[exact Sa|split;[exact Sb|split;[exact(replay_older_cache_frame s t hp a top R Grow D Byte Old)|split;[exact(replay_older_cache_frame s t hp b top Q Grow D Byte Old)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply separated_word_later;eassumption.
Qed.
Definition roots_write(p:prog 64):=match p with Call _ f(Var Local m::_)=>
bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "new_roots")|_=>false end.
Local Example roots_heap_checked:forallb(excluded_entry roots_write writer_family)(functions guestAst)=true /\
forallb(excluded_entry roots_write init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition table_set_call name k v:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;k;v].
Lemma replay_pair_set_call {F}(start caller t:state 64 F)primary secondary protect name k v pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(table_set_call name k v)caller ->
(name=strlit "cache" \/name=strlit "new_roots") ->has_word caller name primary ->replay_table_pair primary secondary protect caller ->
(forall key,eval caller k=Some(ValWord key) ->w2n key+20+7<=w2n primary) ->
QJ.entry_call caller(strlit "htab_set")[Var Local name;k;v]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
replay_table_pair primary secondary protect t /\forall a,protect a ->memory t a=memory caller a.
Proof.
intros M B At Names Table Pair Fit Enter Run.
pose proof(path_mapped _ _ _ _ M At)as Mc.
assert(Al:forall hp,heap_ptr_at caller hp ->aligned 3 hp).
{ intros hp H;destruct Names as[->| ->].
- destruct ProofBatch0064.QaoQ.cache_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller (table_set_call(strlit "cache")k v) M B eq_refl At)as(old & Ptr & _ & _ & A).
unfold heap_ptr_at in H;rewrite H in Ptr;now injection Ptr as <-.
- destruct roots_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller (table_set_call(strlit "new_roots")k v) M B eq_refl At)as(old & Ptr & _ & _ & A).
unfold heap_ptr_at in H;rewrite H in Ptr;now injection Ptr as <-. }
set(args:=[Var Local name;k;v]:list(exp 64))in *.
destruct(checked_scalar_call_argument caller _ args pc ls rt _ _ _ 0%nat _ _ (proj1 Mc)Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)
as(tab & -> & Eq & T);change(has_word caller name tab)in Eq;unfold has_word in Eq,Table;rewrite Table in Eq;injection Eq as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 1%nat _ _ (proj1 Mc)Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(key & _ & Ev & K).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ (proj1 Mc)Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(value & _ & _ & V).
set(en:=set_locals ls(dec_clock caller))in *.
exact(replay_pair_set en t primary secondary protect key value ret(replay_pair_frame _ _ _ caller en eq_refl Pair)Al(Fit key Ev)Mc T K V Run).
Qed.
End Qb9c.

Module QcvB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qajv QaB Qag Qaf QJ Qan0 Qaa QN Qa2V Qao.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation cached_root:=(function_body guestFn_cache_get_root).

Local Definition read_cached_root:prog 64:=
DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=
Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.

Local Example storage_root_frame_shape:
storage_root_body=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]storage_root_tail.
Proof. reflexivity. Qed.

Local Example cache_root_frame_shape:
cached_root=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.

Local Example storage_frame_decls:
FLOOKUP guest_table(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(optional_account_body,One)) /\
FLOOKUP guest_table(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(storage_root_body,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma memory_globals_read_only {F}(s t:state 64 F)p r:
read_only(fun _=>false)p=true ->code s=guest_table ->
evaluate(p,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Checked Code Run.
exact(read_only_sound (fun _=>false)ltac:(intros f No;discriminate No)p Checked s t r Code Run).
Qed.

Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=
forall en fin ret,reached root start optional_account_body en ->
evaluate(optional_account_body,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.

Theorem returning_storage_root_frame {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=guest_table ->
(forall a b,memory_globals b=memory_globals a ->P a ->P b) ->
optional_account_frame storage_root_body s P ->
P s ->evaluate(storage_root_body,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(returning_binding_state _ _ _ _ _ storage_root_body s s t ret
ltac:(rewrite <-storage_root_frame_shape;apply reached_root) Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body (Frame s (set_locals ls(dec_clock s)) eq_refl Own))as Keep.
pose proof(path_code _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in * end.
pose proof(memory_globals_read_only z last storage_root_tail _ eq_refl C Tail)as Pure.
exact(Frame mid (leave_local s last(strlit "a")) Pure Keep).
Qed.

Theorem returning_cache_root_frame {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=guest_table ->
(forall a b,memory_globals b=memory_globals a ->P a ->P b) ->
optional_account_frame cached_root s P ->
P s ->evaluate(cached_root,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(returning_binding_state _ _ _ _ _ cached_root s s t ret
ltac:(rewrite <-cache_root_frame_shape;apply reached_root) Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in *.
pose proof(replay_reader_memory_globals s mid(strlit "htab_has")vs body ls rt (Some(panSem.Return value))
Code eq_refl Lookup Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=guest_table)by exact(path_code _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>
set(q:=If guard left right)in * end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z (leave_local s u(strlit "has"))
(memory_globals_read_only z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached cached_root s read_cached_root u).
{ change(reached cached_root s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later (seq_right_run _ _ _ _ Guard)). }
pose proof(memory_globals_read_only z u q _ eq_refl CodeZ Guard)as G.
pose proof(path_code _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(returning_binding_state _ _ _ _ _ cached_root s u last ret Next Tail)
as(vs' & callee & ls' & rt' & result & post & fin & _ & L & At & Body' & Later' & Tail' & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in *.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame storage_root_body inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v (reached_trans _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(returning_storage_root_frame inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in * end.
pose proof(path_code _ _ Code _ _ Later')as CodeNext.
exact(Frame post (leave_local s (leave_local u fin(strlit "r"))(strlit "has"))
(memory_globals_read_only next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End QcvB.

Module QbU0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QdO Qa4 QeJ QeL Qaf Qan QJ Qmf QcvB QajU Qaa QN Qa9 Qa2V Qao.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_witness_reader f:bool:=
bool_decide(f=strlit "ws_get_account_optional") ||
bool_decide(f=strlit "ws_storage_root_of") ||
bool_decide(f=strlit "cache_get_root").

Local Example replay_optional_decl:
FLOOKUP guest_table(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(optional_account_body,One)) /\
evm_quiet_fn(strlit "ws_get_account_optional")=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_storage_root_decl:
FLOOKUP guest_table(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(storage_root_body,One)) /\
evm_quiet_fn(strlit "ws_storage_root_of")=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_cache_root_decl:
FLOOKUP guest_table(strlit "cache_get_root")=
Some([(strlit "cache",One);(strlit "addr",One)],(function_body guestFn_cache_get_root,One)) /\
evm_quiet_fn(strlit "cache_get_root")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem replay_witness_read_keeps_registry {F}(en:state 64 F) ws hi p f args:
code en=guest_table ->replay_witness_reader f=true ->calls_here p f args ->
optional_account_frame replay_body en (replay_registry_interval en ws hi) ->
preserves_lexical_invocation replay_body en (replay_registry_interval en ws hi)p f args.
Proof.
intros Code Reader Here Optional s body ls rt r t At Own Enter Run Flow.
pose proof(lreach_code _ _ _ _ Code At)as C.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ At)Here Enter)as Visit.
destruct Enter as(vs & Args & Lookup & Time).
assert(Enter:QJ.entry_call s f args body ls rt)by(exists vs;auto).
set(ready:=set_locals ls(dec_clock s))in *.
set(P:=replay_registry_interval en ws hi)in *.
assert(In:P ready)by exact Own.
assert(Frame:forall a b,Qag.memory_globals b=Qag.memory_globals a ->P a ->P b)
by(intros a b Change Preserve;exact(replay_registry_interval_frame en a b ws hi Change Preserve)).
unfold replay_witness_reader in Reader;repeat rewrite orb_true_iff in Reader.
destruct Reader as[[Op|Storage]|Cache];apply bool_decide_spec in Op || apply bool_decide_spec in Storage || apply bool_decide_spec in Cache.
- subst f.
destruct(quiet_call_finishes_as_return s t _ _ _ _ _ r C(proj2 replay_optional_decl)Enter Run Flow)as(ret & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret Visit Run In).
- subst f.
destruct(quiet_call_finishes_as_return s t _ _ _ _ _ r C(proj2 replay_storage_root_decl)Enter Run Flow)as(ret & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 replay_storage_root_decl)Lookup)as ->.
refine(returning_storage_root_frame ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(reached_trans _ _ _ _ _ _ Visit Reached)).
- subst f.
destruct(quiet_call_finishes_as_return s t _ _ _ _ _ r C(proj2 replay_cache_root_decl)Enter Run Flow)as(ret & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 replay_cache_root_decl)Lookup)as ->.
refine(returning_cache_root_frame ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(reached_trans _ _ _ _ _ _ Visit Reached)).
Qed.
End QbU0.

Module QaJc.
Import QaX.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb9c QbUZ Qbdu QqA Qa2V QpG QbS QbN Qai Qap QcJ QcX.
Lemma replay_segment_interval {F}(s:state 64 F)hp row b n a:
reusable_instance_ready s hp row ->instance_segments row b n ->contained_word b n a ->
w2n(table_address row)<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _) Seg Cell.
unfold contained_word in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity in *;lia.
Qed.
Lemma replay_pair_interval {F}(s t:state 64 F)cache roots protect:
w2n cache<=w2n roots ->replay_table_pair cache roots protect s ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n cache<=w2n hp ->
replay_registry_interval s hp (w2n cache)t) ->replay_table_pair cache roots protect t.
Proof.
intros Order(hp & a & b & H & L & A & B & X & Y & R & Q & Apart & P) D Byte Preserve.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);rewrite <-A;lia. }
destruct(Preserve hp H L End)as((top & Ptr & Grow & Limit) & Words).
assert(Keep:forall row,truncate_row s hp row ->w2n cache<=w2n(table_address row) ->truncate_row t top row).
{ intros row Row Lo;apply(replay_cache_segment_frame s t hp row top Row Grow D Byte).
intros base bytes addr Seg Cell;destruct(replay_segment_interval s hp row base bytes addr(proj1 Row)Seg Cell);apply Words;lia. }
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[apply Keep;[exact R|rewrite A;lia]|split;[apply Keep;[exact Q|now rewrite B]|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply separated_word_later;eassumption.
Qed.
Theorem optional_account_pair {F}(start s t:state 64 F)cache roots protect ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start optional_account_body s ->w2n sponge_frontier<=w2n cache ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
w2n cache<=w2n roots ->replay_table_pair cache roots protect s ->
evaluate(optional_account_body,s)=(Some(panSem.Return ret),t) ->replay_table_pair cache roots protect t.
Proof.
intros M B Constants P S At Floor Scratch Order Own Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(replay_pair_interval s t cache roots protect Order Own D Byte).
intros hp H Lim End.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|split;lia]).
exact(scoped_optional_account_frame_on_return true start s t hp (w2n cache) 0 (Some(panSem.Return ret))
M B Constants P S At Run (N.le_0_l _) Floor Scratch End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl))).
Qed.
Import QbU0 QdO Qao.
Theorem replay_pair_witness_read {F}(start s t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
w2n sponge_frontier<=w2n cache ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
w2n cache<=w2n roots ->replay_witness_reader f=true ->reached QG.entry_call start p s ->
calls_here p f args ->replay_table_pair cache roots protect s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->replay_table_pair cache roots protect t.
Proof.
intros M B Constants P S Floor Nib Order Read At Here Own Enter Run.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Enter as(vs & _ & Lookup & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
set(ready:=set_locals ls(dec_clock s))in *.
pose proof(replay_pair_frame cache roots protect s ready eq_refl Own)as Initial.
assert(Optional:optional_account_frame pc ready(replay_table_pair cache roots protect)).
{ intros a b v V E OwnA;exact(optional_account_pair start a b cache roots protect v M B Constants P S
(reached_trans _ _ _ _ _ _ Visit V)Floor Nib Order OwnA E). }
unfold replay_witness_reader in Read;repeat rewrite orb_true_iff in Read.
destruct Read as[[N|N]|N];apply bool_decide_spec in N;subst f.
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 QbU0.replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret(reached_root _ _)Run Initial).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 QbU0.replay_storage_root_decl)Lookup)as ->.
exact(storage_root_state_frame ready t ret _ Code(replay_pair_frame _ _ _)Optional Initial Run).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 QbU0.replay_cache_root_decl)Lookup)as ->.
exact(cache_root_state_frame ready t ret _ Code(replay_pair_frame _ _ _)Optional Initial Run).
Qed.
End QaJc.

Module Qsm.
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
Import QT QN QZ QaC QaI QaZ QaA Qpt QU Q6L Qi9 Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import QMb.
Definition ancestor_word_frame (p:prog 64):=forall F(s t:state 64 F) bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")offset ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma ancestor_word_store off e:56<=off<=64 ->
(forall F(s:state 64 F)offset,has_word s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
ancestor_word_frame(panLang.Store(ancestor_addr off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Limit Room Run.
assert(A:eval s(ancestor_addr off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[ancestor_addr eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(store_keeps_bindings _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite frame_slot_offset in E by lia;lia.
Qed.
Lemma ancestor_word_if g p q:ancestor_word_frame p ->ancestor_word_frame q ->ancestor_word_frame(If g p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma ancestor_word_seq p q:ancestor_word_frame p ->ancestor_word_frame q ->ancestor_word_frame(Seq p q).
Proof.
intros P Q F s t bs off a B O Limit Room Run;destruct(seq_done _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Limit Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B) ltac:(unfold has_word;rewrite L;exact O) Limit Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.
Lemma ancestor_prefix_word_frame:ancestor_word_frame ancestor_prefix.
Proof.
apply ancestor_word_if;[apply ancestor_word_seq|apply ancestor_word_if].
- apply(ancestor_word_store 56);[lia|intros;eexists;reflexivity].
- apply(ancestor_word_store 64);[lia|intros;eexists;eassumption].
- apply(ancestor_word_store 64);[lia|intros;eexists;eassumption].
- intros F s t bs offset a B O Limit Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma ancestor_return_word_frame {F}(s t:state 64 F) bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->has_word s(strlit "offset")off ->w2n bs+80<dimword 64 ->
(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Limit Room Run.
destruct(returning_sequence ancestor_prefix (panLang.Return(panLang.Const(n2w 0))) s t v eq_refl Run)as(u & Stores & Tail).
destruct(ancestor_prefix_word_frame _ s u bs off a B O Limit Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.
End Qsm.

Module QcvC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qac Qae Qap QaH Qgo QqA Qar.
Open Scope N_scope.
Import Qazu Qjd Qb0 Qad QY QU.
Import Qbi Qh3 QaAK Qd1 QaX Qam QZ.
Import QaJc Qsm QT.
Import Qaak.
Theorem ancestor_replay_block {F}(start s t:state 64 F)hp ws lo hi bs storage off ret:
heap_ptr_at s hp ->block_before_output start s hp ws lo hi bs storage ->ordered_replay_block s ws bs storage ->
has_word s(strlit "offset")off ->evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\block_before_output start t hp ws lo hi bs storage /\ordered_replay_block t ws bs storage.
Proof.
intros Hp (Lim & Floor & Room & Hi & Fit & Ws & Layout & Bs & BsFit & Index & Slot & Ready & Width & Low)(Earlier & Storage & Idx) Offset Run.
assert(Extent:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
set(away:=fun a:word 64=>w2n a<w2n bs+56 \/w2n bs+72<=w2n a).
assert(Word:forall a,away a ->memory t a=memory s a)by(intros a Good;exact(proj2(ancestor_return_word_frame s t bs off a ret Bs Offset Extent Good Run))).
assert(G:globals t=globals s)by(exact(proj1(ancestor_return_word_frame s t bs off bs ret Bs Offset Extent ltac:(left;lia) Run))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Slots:forall i,i=32 \/i=72 ->forall tab,leaf_table_slot t bs i tab <->leaf_table_slot s bs i tab).
{ intros i Is tab;unfold leaf_table_slot,gas_cell;rewrite D,Word;[reflexivity|unfold away;rewrite frame_slot_offset by(destruct Is as[->| ->];lia);destruct Is as[->| ->];lia]. }
assert(Rows:forall row,reusable_instance_ready s hp row ->w2n bs+80<=w2n(table_address row) ->
forall b n a,instance_segments row b n ->contained_word b n a ->memory t a=memory s a).
{ intros row R Bg b n a Seg Cell;apply Word;right;destruct(replay_segment_interval s hp row b n a R Seg Cell);lia. }
assert(Heap:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
split;[exact Heap|split].
- unfold block_before_output;split;[exact Lim|split;[exact Floor|split;[exact Room|split;[exact Hi|split;[exact Fit|]]]]].
split;[now rewrite G|split;[apply(registered_witness_layout_frame start s t ws lo hi Layout D Byte);[apply Word;left;lia|intros a _ End;apply Word;left;lia]|]].
split;[now rewrite G|split;[exact BsFit|split]].
+ destruct Index as(top & row & Old & Field & Rep & Size);unfold heap_ptr_at in Hp,Old;rewrite Hp in Old;injection Old as <-.
exists hp,row;split;[exact Heap|split;[now apply(Slots 72 (or_intror eq_refl) _)|split;[|exact Size]]].
exact(truncate_row_segments s t hp row Rep D Byte(Rows row(proj1 Rep)(Idx _ Field))).
+ split;[now apply(Slots 32 (or_introl eq_refl) _)|split;[|exact(conj Width Low)]].
pose proof(Rows storage Ready Storage)as Equal;destruct Ready as(Base & W & Wide & Content).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp hp _ _ _ (table_lanes storage)_ Content (N.le_refl _) W eq_refl D Byte Equal).
- split;[exact Earlier|split;[exact Storage|intros tab Ts;apply Idx;now apply(Slots 72 (or_intror eq_refl) tab)]].
Qed.
End QcvC.

Module QoB.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qac Qae Qap QaH Qgo QqA Qar.
Open Scope N_scope.
Import Qazu Qjd Qb0 Qad QY QU.
Import Qbi Qh3 QaAK Qd1 QaX Qam QZ.
Import Qaak QcvC QT.
Definition block_slot_order {F}(s:state 64 F):Prop:=forall ws bs storage,
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot s bs 32(table_address storage) ->ordered_replay_block s ws bs storage.
Definition ordered_live_replay_block {F}(start s:state 64 F):=live_replay_block start s /\block_slot_order s.
Lemma slot_order_from_layout {F}(s:state 64 F)ws bs storage:
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot s bs 32(table_address storage) ->ordered_replay_block s ws bs storage ->block_slot_order s.
Proof.
intros W B (_ & S)(Early & St & Index) ws' bs' r W' B' (_ & S').
rewrite W in W';injection W' as <-;rewrite B in B';injection B' as <-.
rewrite S in S';injection S' as Eq;unfold ordered_replay_block;now rewrite <-Eq.
Qed.
Lemma ordered_block_from_layout {F}(start s:state 64 F)hp ws lo hi bs storage:
heap_ptr_at s hp ->block_before_output start s hp ws lo hi bs storage ->ordered_replay_block s ws bs storage ->ordered_live_replay_block start s.
Proof.
intros H Layout O;split;[exists hp,ws,lo,hi,bs,storage;exact(conj H Layout)|].
destruct Layout as(_ & _ & _ & _ & _ & Ws & _ & Bs & _ & _ & Slot & _).
exact(slot_order_from_layout s ws bs storage Ws Bs Slot O).
Qed.
Theorem ancestor_ordered_replay_layout {F}(start s t:state 64 F)off ret:
ordered_live_replay_block start s ->has_word s(strlit "offset")off ->
evaluate(function_body guestFn_track_ancestor_access,s)=(Some(panSem.Return ret),t) ->ordered_live_replay_block start t.
Proof.
intros((hp & ws & lo & hi & bs & r & H & Layout) & O) Arg E.
pose proof Layout as(_ & _ & _ & _ & _ & Ws & _ & Bs & _ & _ & Slot & _).
destruct(ancestor_replay_block start s t hp ws lo hi bs r off ret H Layout (O _ _ _ Ws Bs Slot) Arg E)as(Ht & L & Order).
exact(ordered_block_from_layout start t hp ws lo hi bs r Ht L Order).
Qed.
End QoB.

Module QayW.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qac Qae Qap QaH Qgo QqA Qar.
Open Scope N_scope.
Import Qazu Qjd Qb0 Qad QY QU.
Import Qbi Qh3 QaAK Qd1 QaX Qam QZ.
Import Qaak QcvC QT.
Import QoB Qbyi.
Lemma slot_order_transfer {F}(s t:state 64 F):
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall bs off tab,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->(off=32 \/off=72) ->
leaf_table_slot t bs off tab ->leaf_table_slot s bs off tab) ->block_slot_order s ->block_slot_order t.
Proof.
intros W B Slots O ws bs storage Ws Bs S;rewrite W in Ws;rewrite B in Bs.
destruct(O ws bs storage Ws Bs(Slots _ _ _ Bs(or_introl eq_refl)S))as(Early & St & Idx).
split;[exact Early|split;[exact St|intros tab T;exact(Idx tab(Slots _ _ _ Bs(or_intror eq_refl) T))]].
Qed.
Lemma ordered_replay_layout_older {F}(start s t:state 64 F)hp:
heap_ptr_at s hp ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
ordered_live_replay_block start s ->live_replay_block start t ->ordered_live_replay_block start t.
Proof.
intros H D W B Old ((p & ws & lo & hi & bs & r & Ptr & L) & O) Final;split;[exact Final|].
destruct L as(_ & _ & _ & _ & _ & _ & _ & Bs & Fit & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
apply(slot_order_transfer s t W B);[|exact O].
intros base off tab K Off(Dom & V);rewrite Bs in K;injection K as <-.
split;[now rewrite <-D|unfold gas_cell in *;rewrite Old in V;[exact V|rewrite frame_slot_offset by(destruct Off as[->| ->];pose proof(w2n_lt hp);lia);destruct Off as[->| ->];lia]].
Qed.
Lemma ordered_replay_frame {F}(start s t:state 64 F):
state_frame t=state_frame s ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros E (L & O);split;[exact(live_replay_block_frame start s t E L)|].
apply(slot_order_transfer s t);[rewrite (f_equal (@globals 64 F)E : globals t=globals s);reflexivity|
rewrite (f_equal (@globals 64 F)E : globals t=globals s);reflexivity| |exact O].
intros bs off tab _ _ T;change(leaf_table_slot(state_frame s)bs off tab);rewrite <-E;exact T.
Qed.

Lemma bal_index_ordered_layout {F}(start s t:state 64 F)e r:
evaluate(Assign Global(strlit "bal_index")e,s)=(r,t) ->ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros E (L & O);split;[exact(bal_index_replay_layout start s t e r E L)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);try destruct(is_valid_value _ _ _ _);injection E as <- <-;try exact O.
Qed.
End QayW.

Module Qci2.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6K QaVq Qb1 QG QN QT QJ Qaf Qan Qa9 Qab QQ Qdk Qfb Qai Qdy Qjb QaN QaG Qad Qce Qcl Qdx Qay QdK Qac Qap QcC Qao Qav Qak QbN QiC QgZ Qax Qae Qch.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbyi QaAK Qah Qlf QavU Qbb Qjb Qbyb.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Import Qjr QhL QcK QgV Qgh Qfo Qjs QcB QbR Qa8d Qcu2 QkP Qcx.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import QoB QayW Qb9b Qb1o.
Theorem decoder_ordered_layout {F}(start s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(decode,s)=(Some(panSem.Return ret),t) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros M A Run Own;pose proof(decoder_replay_layout start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp & fp & sp & Ptr & Ord).
apply(ordered_replay_layout_older start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(run_keeps_key (strlit "ws")outside_state_init (proj1 decoder_keeps_ws)(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(run_keeps_key (strlit "bs")after_init_name (proj2(proj2 fresh_call_visible))(decode,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(fun a Low=>transaction_decoder_old_word s t hp fp sp a ret M Ptr Ord Low Run).
Qed.
Theorem fresh_ordered_layout {F}(start s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(fresh,s)=(Some(panSem.Return ret),t) ->
ordered_live_replay_block start s ->ordered_live_replay_block start t.
Proof.
intros M A Run Own;pose proof(fresh_replay_layout start s t ret M A Run(proj1 Own))as Live.
destruct A as(hp & fp & sp & Ptr & Ord).
apply(ordered_replay_layout_older start s t hp(proj1 Ptr)(proj1(evaluate_invariants _ _ _ _ Run)));[| | |exact Own|exact Live].
- exact(run_keeps_key (strlit "ws")outside_state_init (proj1 decoder_keeps_ws)(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- exact(run_keeps_key (strlit "bs")after_init_name (proj2(proj2 fresh_call_visible))(fresh,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Low;destruct(fresh_transaction_preserves s t ret a M Run hp fp sp Ptr Ord Low)as(q & _ & _ & _ & Equal);exact Equal.
Qed.
End Qci2.

Module QyO.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa6K QaVq Qb1 QG QN QT QJ Qaf Qan Qa9 Qab QQ Qdk Qfb Qai Qdy Qjb QaN QaG Qad Qce Qcl Qdx Qay QdK Qac Qap QcC Qao Qav Qak QbN QiC QgZ Qax Qae Qch.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qbyi QaAK Qah Qlf QavU Qbb Qjb Qbyb.
Local Abbreviation decode:=(function_body guestFn_decode_transaction).
Import Qb9b Qbmn Qa8d QdO Qb1o QbbQ QgS QaKt QAw.
Import Qbjy Qci2 QoB QayW QbP.
Local Abbreviation fresh:=(function_body guestFn_state_fresh_tx).
Local Abbreviation ancestor:=(function_body guestFn_track_ancestor_access).
Definition other_ordered_block_call f:=Qbjy.remaining_replay_block_call f && negb(bool_decide(f=strlit "track_ancestor_access")).
Lemma ordered_block_frames {F}(start b:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->reached QG.entry_call start beacon_call_site b ->
lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call ->
lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)replay_block_calls.
Proof.
intros M Base Prior Saved Outer Other;pose proof(path_code _ _ (proj1 M)_ _ Outer)as C.
apply(replay_block_writer_frames _ _ _ C).
intros p caller f args body ls rt At Here Mark Enter t ret Run Own.
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Act.
pose proof(path_code _ _ (proj1 M)_ _ Site)as Code.
assert(Pre:ordered_live_replay_block start(set_locals ls(dec_clock caller)))by exact(ordered_replay_frame start(state_frame caller)(set_locals ls(dec_clock caller)) eq_refl Own).
destruct(bool_decide(f=strlit "state_fresh_tx"))eqn:freshTest.
{ apply bool_decide_spec in freshTest;subst f;destruct Enter as(vs & _ & Found & _).
assert(Decl:FLOOKUP guest_table(strlit "state_fresh_tx")=Some([],(fresh,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(ordered_replay_frame start t(state_frame t) eq_refl).
apply(fresh_ordered_layout start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0060.Qbyb.fresh_tx_exclusions as(A & I & W).
refine(paired_source_arena ProofBatch0060.Qbyb.fresh_tx_body_mark start _ fresh 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "decode_transaction"))eqn:decodeTest.
{ apply bool_decide_spec in decodeTest;subst f;destruct Enter as(vs & _ & Found & _).
assert(Decl:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decode,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Decl Found)as ->.
apply(ordered_replay_frame start t(state_frame t) eq_refl).
apply(decoder_ordered_layout start _ t ret(path_mapped _ _ _ _ M Act));[|exact Run|exact Pre].
destruct ProofBatch0060.Qa8d.tx_decode_exclusions as(A & I & W).
refine(paired_source_arena ProofBatch0060.Qa8d.tx_decode_body_mark start _ decode 0 A I eq_refl eq_refl _ _ _ M Base Prior Saved eq_refl Act (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(bool_decide(f=strlit "track_ancestor_access"))eqn:Anc.
{ apply bool_decide_spec in Anc;subst f;destruct Enter as(vs & _ & Found & _).
assert(Decl:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(ancestor,One)))by(vm_compute;reflexivity).
rewrite Code in Found.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Found)as(off & _ & Arg & ->).
apply(ordered_replay_frame start t(state_frame t) eq_refl).
exact(ancestor_ordered_replay_layout start _ t off ret Pre Arg Run). }
exact(Other p caller f args body ls rt At Here ltac:(unfold other_ordered_block_call,remaining_replay_block_call,replay_mutating_block_call;now rewrite Mark,freshTest,decodeTest,Anc) Enter t ret Run Own).
Qed.
End QyO.

Module Qa6P.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdn QdF QaFq Qwq Qlf Qa9Z Qb7 Qbu QaL Qem QjB QaA QbV Qax Qae Qad QbU QaN Qb76 Qbxx Qeu QiS QaD QJ Qac QQ QN QT Qah QZ Qar QaX Qab Qbg Qag QaI Qaa QY Qbj.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation root:=(function_body guestFn_state_init).

Definition world_initializer_tail :=
match root with Seq _ tail=>tail|_=>Skip end.

Lemma world_initializer_tail_checked :
root=Seq(allocate_global_bytes(strlit "ws")40)world_initializer_tail /\
prefix_target public_root_mark [] world_initializer_tail=Some root_binding.
Proof. split;reflexivity. Qed.

Local Lemma block_creation_uses_frontier {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(block_creation,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord hp).
Proof.
intros M H Limit Run.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields
s t ret eq_refl Run)as(mid & Alloc & Fields).
destruct(allocate_global_layout s mid (strlit "bs")80 hp (proj1 M) H Limit eq_refl Alloc)
as(_ & _ & _ & Globals).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
rewrite(run_keeps_key _ _ block_state_unchanged_by_tables (block_state_fields,mid)(proj1 Mm)
ltac:(vm_compute;reflexivity) _ _ Fields).
change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord hp)).
rewrite Globals,FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem state_init_witness_cache_at_frontier {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
exists hp ws bs item,heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\
sourceBase<=w2n ws /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
heap_ptr_at s ws /\witness_storage_cache t hp ws item.
Proof.
intros M A Run;pose proof A as(ws & fp & sp & Ptr & Geo).
pose proof Geo as(Low & Limit & _).
destruct(returning_sequence (allocate_global_bytes(strlit "ws")40) world_initializer_tail
s t ret eq_refl Run)as(mid & Alloc & Tail).
destruct(allocate_global_layout s mid (strlit "ws")40 ws (proj1 M)(proj1 Ptr) Limit eq_refl Alloc)
as(Room & Top & Al & Globals).
set(next:=heap_next ws(n2w 40))in *.
assert(H:heap_ptr_at mid next)by(unfold heap_ptr_at;rewrite Globals,!FLOOKUP_UPDATE;reflexivity).
assert(Ws:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws))by(rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mm.
pose proof(Qbxx.allocate_world_state s mid M A Alloc)as Am.
destruct(checked_prefix_path _ _ _ _ (proj2 world_initializer_tail_checked) _ mid mid t ret
(reached_root _ _) Tail)as(pre & last & Path & At & _ & Decode).
destruct(before_mark_state _ _ _ _ _ Path)as(cut & Cut & Data).
set(prefix:=before_mark public_root_mark world_initializer_tail)in Cut.
pose proof(f_equal snd Data)as G;change(globals cut=globals pre)in G.
assert(Ar:guest_arenas pre).
{ destruct(arena_check_sound _ block_setup_env_sound prefix ltac:(vm_compute;reflexivity)
mid cut _ Mm Am Cut Logic.I)as(h & f & p & Ps & O).
exists h,f,p;split;[unfold arena_pointers in *;now rewrite <-G|exact O]. }
assert(Funded:allocated_through(w2n ws+40)(globals pre)).
{ rewrite <-G.
exact(table_run_floor mid cut prefix _ _ ltac:(vm_compute;reflexivity) Mm
(ex_intro _ next(conj H(conj Room Top))) Cut (or_introl eq_refl)). }
assert(Placed:FLOOKUP(globals pre)(strlit "ws")=Some(ValWord ws)).
{ rewrite <-G, (run_keeps_key _ _ world_state_unchanged_by_tables
(before_mark public_root_mark world_initializer_tail,mid)(proj1 Mm) ltac:(vm_compute;reflexivity) _ _ Cut).
exact Ws. }
pose proof(path_mapped _ _ _ _ Mm At)as Mp.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Decode)
as(vs & body & ls & rt & rv & fin & end_ & Args & Lookup & Enter & Get & Post & Initialise & End & _).
rewrite(proj1 Mp)in Lookup.
pose proof(block_setup_env_sound (strlit "decode_witness_to_mpt") eq_refl
vs body ls rt Lookup (dec_clock pre) fin rv Mp Ar Get)as Af.
assert(Decl:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=
Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct Ar as(h & f & p & Arenas & Order).
destruct Funded as(h' & P & Bound & Max).
rewrite(proj1 Arenas)in P;injection P as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(public_decoder_heap_floor entry fin h f p rv Mp Arenas Order Get)as (upper & U & Ug & Um).
destruct Af as(tab & f' & p' & AP & O).
unfold heap_ptr_at in U;rewrite(proj1 AP)in U;injection U as <-.
destruct O as(TabLow & TabMax & _ & _ & _ & TabAl & _).
lazymatch type of Initialise with evaluate(_,?st)=_=>set(fields:=st) in * end.
change(evaluate(world_state_fields,fields)=(Some(panSem.Return ret),end_))in Initialise.
rewrite witness_cache_initializer_shape in Initialise.
set(install_root:=Store(global_field(strlit "ws")(n2w 24))(Var Local(strlit "root")))in Initialise.
destruct(returning_sequence install_root witness_cache_initializer fields end_ ret eq_refl Initialise)
as(cache & Store & RunCache).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & StoreG).
assert(CacheWs:FLOOKUP(globals cache)(strlit "ws")=Some(ValWord ws)).
{ destruct decoder_keeps_ws as(C & Checked).
rewrite StoreG;change(FLOOKUP(globals fin)(strlit "ws")=Some(ValWord ws)).
rewrite(run_keeps_key _ _ C (function_body guestFn_decode_witness_to_mpt,entry)(proj1 Mp) Checked _ _ Get).
exact Placed. }
assert(Mcache:mapped cache).
{ exact(mapped_preserved _ _ _ _ Store (mapped_preserved _ _ _ _ Get Mp)). }
destruct(witness_cache_installed_before_block cache end_ ws tab ret Mcache
ltac:(unfold heap_ptr_at;rewrite StoreG;exact(proj1 AP)) TabAl TabLow TabMax CacheWs ltac:(lia) RunCache)
as(z & heap & item & Where & (final & Block & Efinal) & HZ & AZ & Span & Zws & Slot & Address & Size & Ready).
pose proof(path_mapped _ _ _ _ Mcache Where)as Mz.
assert(Witness:witness_storage_cache z heap ws item).
{ unfold witness_storage_cache;rewrite Address.
split;[exact Zws|split;[exact Slot|split;[exact Size|split;[|exact Ready]]]].
eapply N.le_trans;[exact Bound|exact Ug]. }
destruct(block_creation_retains_witness_cache z final heap ws item ret Mz HZ (proj2 Span) Witness Block)
as(hp & Hf & Hg & Cache).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Decode)as(done & Whole & Last).
rewrite Tail in Whole;injection Whole as <-.
assert(Transfer:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact Last|].
change(memory_globals(state_frame last)=memory_globals(state_frame final)).
rewrite End,Efinal;reflexivity. }
assert(Dom:memaddrs t=memaddrs final).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as At0.
pose proof(proj1(evaluate_invariants _ _ _ _ Block))as At1.
rewrite At0,At1,(proj2 Mz),(proj2 M);reflexivity. }
assert(Byte:be t=be final).
{ pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as WholeByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Alloc))))as AllocByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Get))))as DecodeByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Store))))as StoreByte.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Block))))as BlockByte.
change(be cache=be fin)in StoreByte;change(be fin=be pre)in DecodeByte.
rewrite WholeByte,BlockByte,(reached_byte_order _ _ _ _ Where),StoreByte,DecodeByte,
(reached_byte_order _ _ _ _ At),AllocByte;reflexivity. }
pose proof(f_equal fst Transfer)as Mem;change(memory t=memory final)in Mem.
pose proof(f_equal snd Transfer)as Gl;change(globals t=globals final)in Gl.
pose proof(block_creation_uses_frontier z final heap ret Mz HZ (proj2 Span) Block)as Bs.
destruct Cache as(Fws & (D & W) & Width & Older & Base & Key & Wide & Layout).
exists hp,ws,heap,item;split;[unfold heap_ptr_at;now rewrite Gl|split;[exact(proj2 Hg)|]].
split;[exact Low|split;[now rewrite Gl|split;[|]]].
{ intros b len Seg;exact(proj2(instance_span z heap item b len Ready Seg)). }
split;[exact(proj1 Ptr)|].
split;[now rewrite Gl|split;[split;[now rewrite Dom|unfold gas_cell;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(table_contents_frame final t hp hp _ _ _ (table_lanes item) _ Layout (N.le_refl _) Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qa6P.

Module QrP.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcT QhN QcJ QgV Qjr QcB Qay Qbc QG QJ Qaf QN QT Qa1 QcH Qie QQ Qkt Qax Qae Qad QaN Qao Qiu QhY QhL Qan.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition digit_startup_calls (f:funname):=
before_database_calls f || bool_decide(f=strlit "u256_ws_init").

Definition digit_startup_prefix:=
[first_initializer;sha_start;sponge_start;mpt_ssz_start;mpt_start;workspace_start].

Fixpoint digit_startup_prefix_checked observer prefix:=
match prefix with
| []=>true
| p::tail=>negb(observer(List.fold_right Seq after_workspace prefix)) &&
excludes_site observer digit_startup_calls p && digit_startup_prefix_checked observer tail
end.

Definition digit_observer_checked observer:=
negb(observer QG.entry_call) &&
List.forallb(excluded_entry observer digit_startup_calls)(functions guestAst) &&
digit_startup_prefix_checked observer digit_startup_prefix &&
List.forallb(excluded_entry observer writer_family)(functions guestAst).

Local Lemma split_digit_startup {F} mark a b(s u:state 64 F)p:
List.forallb(excluded_entry mark digit_startup_calls)(functions guestAst)=true ->
code s=guest_table ->mark(Seq a b)=false ->
excludes_site mark digit_startup_calls a=true ->mark p=true ->
reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\ reached b t p u.
Proof.
intros Closed C Off Excluded At Visit.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed _ _ _ _ C Excluded Rest);congruence.
- eauto.
Qed.

Theorem reached_digit_workspace {F}(start u:state 64 F) observer p:
mapped start ->base_addr start=n2w sourceBase ->
FLOOKUP(globals start)workspace_key=Some(ValWord(n2w 0)) ->
digit_observer_checked observer=true ->observer p=true ->
reached QG.entry_call start p u ->
exists digits,heap_ptr_at(startup_mpt_state start)digits /\
FLOOKUP(globals u)workspace_key=Some(ValWord digits) /\
allocated_through(w2n digits+640)(globals u).
Proof.
intros M Base Zero Checked Mark Visit.
unfold digit_observer_checked in Checked.
repeat rewrite andb_true_iff in Checked.
destruct Checked as(((Entry & Early) & Prefix) & Writers).
apply negb_true_iff in Entry.
destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(List.fold_right Seq after_workspace digit_startup_prefix)entry p u)in Tail.
cbn[List.fold_right digit_startup_prefix]in Tail.
cbn[digit_startup_prefix_checked digit_startup_prefix List.fold_right]in Prefix.
repeat rewrite andb_true_iff in Prefix.
destruct Prefix as((O1 & X1) & (O2 & X2) & (O3 & X3) & (O4 & X4) & (O5 & X5) & (O6 & X6) & _).
apply negb_true_iff in O1,O2,O3,O4,O5,O6.
assert(Me:mapped entry)by exact M.
destruct(split_digit_startup observer first_initializer _ entry u p Early (proj1 Me) O1 X1 Mark Tail)
as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem Me)as Ma.
destruct(split_digit_startup observer sha_start _ a u p Early (proj1 Ma) O2 X2 Mark T1)
as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(split_digit_startup observer sponge_start _ b u p Early (proj1 Mb) O3 X3 Mark T2)
as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb)as Mc.
destruct(split_digit_startup observer mpt_ssz_start _ c u p Early (proj1 Mc) O4 X4 Mark T3)
as(d & Ssz & T4).
pose proof(mapped_preserved _ _ _ _ Ssz Mc)as Md.
destruct(split_digit_startup observer mpt_start _ d u p Early (proj1 Md) O5 X5 Mark T4)
as(e & Mpt & T5).
pose proof(mapped_preserved _ _ _ _ Mpt Md)as Mm.
destruct(split_digit_startup observer workspace_start _ e u p Early (proj1 Mm) O6 X6 Mark T5)
as(f & Init & Rest).
assert(Before:evaluate(before_workspace,a)=(None,e)).
{ unfold before_workspace;eapply normal_sequence;[exact Sha|].
eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption. }
destruct(before_workspace_arenas _ _ None Ma (first_initializer_arenas entry a Me Base Mem) Before Logic.I)
as(digits & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)workspace_key=Some(ValWord(n2w 0))).
{ rewrite(startup_preserves_workspace before_workspace _ _ (proj1 Ma) eq_refl Before),
(startup_preserves_workspace first_initializer entry a (proj1 Me) eq_refl Mem);exact Zero. }
destruct(install_workspace e f digits (proj1 Mm) H Hi Ze Init)as(Room & Max & Ptr & Stable).
exists digits;split.
- unfold startup_mpt_state;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];
rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u Rest)|].
pose proof(mapped_preserved _ _ _ _ Init Mm)as Mf.
refine(runtime_heap_floor after_workspace f (w2n digits+640)(proj1 Mf) _ observer Writers
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(exists(heap_next digits(n2w 640));auto) p u Rest Mark).
intros q y args Path Call.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_workspace f _ _ (proj1 Mf)
ltac:(vm_compute;reflexivity) Path)as Bad.
destruct q;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate Bad.
Qed.

Example state_init_digit_observer : digit_observer_checked state_init_mark=true.
Proof. vm_compute;reflexivity. Qed.
End QrP.

Module Qde.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qa6P Qdn QeG Qfl QBt QQ Qax Qad Qae Qar QJ QN QT Qbx QaB Qbdg Qa1 Qau Qbb Qcz QcH QbN Qbm QG Qaf Qab Qak Qao QaON QfV Qa0 Qdz Qb7 QeK Qcc Qag Qac Qbg QaX QaD QY QZS QcJ Qap Qav QrP QhN Qay Qcb QaUr QaNQ QamJ Qatd QqA.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.





Definition witness_cache_after_workspaces {F}(start:state 64 F)(ws:word 64):=
w2n sponge_frontier<=w2n ws /\
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n ws) /\
(exists digits,heap_ptr_at(startup_mpt_state start)digits /\w2n digits+640<=w2n ws) /\
(exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\w2n nib+64<=w2n ws).

Theorem initialized_attempt_witness_cache input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start initialized_attempt_tail st ->
exists hp ws bs item,heap_ptr_at st hp /\w2n hp<=w2n heap_limit /\sourceBase<=w2n ws /\
FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache st hp ws item /\
(forall nib digits,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->
heap_ptr_at(startup_mpt_state start)digits ->w2n nib+64<=w2n digits).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D). }
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:initialized_attempt_tail<>discard "state_init" state_setup_args)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
pose proof(path_code _ _ (proj1 M) _ _ P)as C.
assert(Fn:FLOOKUP guest_table(strlit "state_init")=
Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Returned). }
destruct(state_init_witness_cache_at_frontier (set_locals ls(dec_clock pre)) last v
(path_mapped _ _ _ _ M At) (installed_initializer_arenas input ctxt s0 k D _ At) Run)
as(hp & ws & bs & item & Ptr & Bound & Low & Named & Older & Incoming & Own).
destruct(state_init_cache_workspace_order_with_startup_nibble start (set_locals ls(dec_clock pre)) M
(declaration_base _ _ _ D) At)as(base & Frame & Sponge & Key & (nib & StartupNib & _ & NibRoom & NibBeforeDigits)).
unfold heap_ptr_at in Frame,Incoming;rewrite Incoming in Frame;injection Frame as <-.
destruct(reached_digit_workspace start (set_locals ls(dec_clock pre)) state_init_mark
(function_body guestFn_state_init) M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) state_init_digit_observer state_init_signature At)
as(digits & Origin & _ & (ptr & Here & Room & _)).
rewrite Incoming in Here;injection Here as <-.
assert(Workspace:witness_cache_after_workspaces start ws).
{ split;[exact Sponge|split;[exact Key|split]].
- exists digits;exact(conj Origin Room).
- exists nib;exact(conj StartupNib NibRoom). }
exists hp,ws,bs,item;split;[exact Ptr|split;[exact Bound|split;[exact Low|split;[exact Named|split;[exact Older|]]]]].
split;[exact Workspace|split;[exact Own|]].
intros buf first Binding First;rewrite StartupNib in Binding;injection Binding as <-.
exact(NibBeforeDigits first First).
Qed.


Lemma witness_cache_frame_data {F}(s t:state 64 F)hp ws item:
memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->globals t=globals s ->
witness_storage_cache s hp ws item ->witness_storage_cache t hp ws item.
Proof.
intros Dom Byte Mem Globals (Ws & (Domain & Pointer) & Width & Older & Base & Key & Wide & Layout).
split;[now rewrite Globals|split;[split;[now rewrite Dom|unfold gas_cell;now rewrite Mem]|]].
split;[exact Width|split;[exact Older|split;[exact Base|split;[exact Key|split;[exact Wide|]]]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Layout (N.le_refl _) Key eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.
End Qde.

Module QcvD.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qdn Qboz Qcg Qc9 QcN Qd5 Qfv QcJ Qa2X Qap Qai QJ Qaf Qab Qac QN QT QU Qad Qae QaD QY Qar QaX Qam Qbj Qah Qlf Qay QG Qak QamJ QaN QZ Qdd.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example payload_header_keeps_witness_pointer :
keeps_key(strlit "ws")outside_state_init payload_header_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_payload_header_keeps_witness_cache input ctxt s0 k en fin hdr si pl arr n ret lower floor ws (bs:word 64) item lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start payload_header_body en ->
heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->witness_storage_cache en hdr ws item ->
block_witness_forest en ws bs lo hi ->
w2n sponge_frontier<=floor ->floor<=w2n ws ->
(forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=floor) ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->w2n bs+8<=w2n hdr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists hp,heap_ptr_at fin hp /\w2n hdr<=w2n hp<=w2n heap_limit /\witness_storage_cache fin hp ws item /\
block_witness_forest fin ws bs lo hi /\
(forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
Proof.
intros D start Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed
(Ws & (Domain & Pointer) & Size & Older & Ready) Forest Floor WsFloor KeyFloor SegBelow Below Prior Saved Run Time.
assert(Code:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ Code _ _ Site)as C.
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(SegBelow _ _ Header)as End.
assert(Pair:forall a first second,floor<=w2n a ->w2n a+16<=w2n hdr ->
remembered_pair en a first second ->remembered_pair fin a first second).
{ intros a first second Lo Hi Values.
assert(Placement:descriptor_order start hdr a)
by(right;intros key H;specialize(KeyFloor key H);lia).
exact(returning_header_pair input ctxt s0 k en fin hdr si pl arr n ret lower a first second
D Site Hp Limit Table Si Obj PlLo PlHi Arr Count Bound Order Room Indexed
Values ltac:(lia) Hi Placement Prior Saved Run Time). }
assert(Keep:forall a,floor<=w2n a ->w2n a+8<=w2n hdr ->memory fin a=memory en a).
{ intros a Lo Hi;destruct(N.leb_spec(w2n a+16)(w2n hdr))as[Fits|Last].
- destruct(memory en a)as[first]eqn:A;destruct(memory en(a+n2w 8)%w)as[second]eqn:B.
exact(proj1(Pair a first second Lo Fits(conj A B))).
- set(prev:=(a-n2w 8)%w).
assert(Offset:w2n prev=w2n a-8).
{ unfold prev;rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(8<=w2n a);lia]. }
assert(Next:(prev+n2w 8)%w=a).
{ apply w2n_11;rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia. }
destruct(memory en prev)as[first]eqn:A;destruct(memory en a)as[second]eqn:B.
assert(Values:remembered_pair en prev first second).
{ split;[exact A|rewrite Next;exact B]. }
pose proof(proj2(Pair prev first second ltac:(lia) ltac:(lia) Values))as LastWord.
change(memory fin(prev+n2w 8)%w=Word second)in LastWord.
rewrite Next in LastWord;exact LastWord. }
destruct(returning_payload_header_floor en fin (w2n hdr) ret C
(ex_intro _ hdr(conj Hp(conj(N.le_refl _)Limit))) Run)as(hp & Ptr & Grow & Max).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (payload_header_body,en) C
payload_header_keeps_witness_pointer _ _ Run)as Key.
exists hp;split;[exact Ptr|split;[exact(conj Grow Max)|split;[|]]].
2:{ split;[|exact Keep].
pose proof(run_keeps_key _ _ (proj1 block_pointer_after_init) (payload_header_body,en) C
eq_refl _ _ Run)as KeepBlock.
exact(block_witness_forest_frame en fin ws bs hdr lo hi Forest Hp
(ex_intro _ hp(conj Ptr(conj Grow Max)))KeepBlock Key (fun a Lower Upper=>Keep a ltac:(lia) Upper)). }
split;[now rewrite Key|].
split.
- split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Pointer| |]].
+ rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame en fin hdr hp _ _ _ (table_lanes item) _
Contents Grow Width eq_refl Dom Byte _).
intros b len a Part Cell.
pose proof(proj1(instance_span en hdr item b len Ready Part))as L.
pose proof(SegBelow b len Part)as R.
unfold contained_word in Cell;apply Keep;lia.
Qed.
End QcvD.

Module QcvE.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qa30 Qa1q QaNK QaSv Qa31 QaK5.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahw Qafz QlN Qabm Qaf9 QAw Qo7.
Import QaEf QaiS QahO QahN QafM Qahv Qlm Qly Qm3 Qnt.
Import Qbdj Qamv Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc QasE Qata Qah QaW QaZ.
Import Qbfc Qbfd Qatn QBt QaK5 Qato Qaqu QauM QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg6 Qand QanC QamX.
Import Qbg7 QbU Qap Qax.
Import Qbjf QhY Qah QaA.
Import Qbg8 QaY1 QaWk Qbg9 Qbr QcJ QaKo QbBF QbuH QhN.
Theorem setup_attempt_descriptors_above_sponge input ctxt s0 k d c p u:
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
(exists lo arr count,w2n sponge_frontier+16<=lo /\valid_input_witness_rows b si arr count lo /\w2n arr+16*count<=w2n fin).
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
{ lia. }
split;[|lia].
apply(valid_input_witness_rows_frame c b si arr fin count (w2n base) ltac:(lia) ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End QcvE.

Module QcM0.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbp Qgt QSn QRa QQg QTC QRk Qd0 QcR QbQ QaZ Qgu Qg7 Qa0 Qa5 QSb QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q9d Qag QaOI Qabp QaOJ QaL QgY Qau QaT QaB.
Import Qat Q9e Qaaf Qab QaA Qgt QAw Qae QaI Qad.
Import Qci QY Qabo Q79 Q9c Qaf QZ Qe6 Q4C QQM.
Import QbQ QSb.
Import QaQz Qa30 Qa1q QaNK QaSv Qa31 QaK5.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa6F Qahw Qafz QlN Qabm Qaf9 QAw Qo7.
Import QaEf QaiS QahO QahN QafM Qahv Qlm Qly Qm3 Qnt.
Import Qbdj Qamv Qajr QajQ Qad1 Qaif Qahc Qak Qav QNZ Qxl QMu Qbc QasE Qata Qah QaW QaZ.
Import Qbfc Qbfd Qatn QBt QaK5 Qato Qaqu QauM QbV QaN.
Local Opaque guestAst evaluate_decls.
Import Qbg6 Qand QanC QamX.
Import Qbg7 QbU Qap Qax.
Import Qbjf QhY Qah QaA.
Import Qbg8 QaY1 QaWk Qbg9 Qbr QcJ QaKo.
Import QbFJ Qbox Qbl6 Qbrn Qbha Qboy QeG Qbb Qa2M QbBF Qb0T QaFt Qbhc QarZ Qln Qawe QamJ.
Import QcvE.
Theorem initialized_witness_registry_floor input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start initialized_attempt_tail u ->
exists si pl fin key,has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_through(w2n fin)(globals u) /\decoded_tx_descriptors u pl fin /\
(exists lo ws bs,w2n sponge_frontier+16<=lo /\block_witness_forest u ws bs lo(w2n si) /\
exists tab arr count,memory u ws=panSem.Word tab /\owned_witness_database u tab arr count lo(w2n si) /\
w2n arr+16*count<=w2n ws /\sourceBase<=w2n tab /\(0<count ->sourceBase<=w2n arr) /\
protected_registered_database u ws tab arr (w2n si)count lo(w2n si) /\
(forall digits,heap_ptr_at(startup_mpt_state start)digits ->w2n digits+640<=w2n si) /\
(forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si)).
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors_above_sponge input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
pose proof(valid_input_witness_rows_frame b db si arr fin count lo ltac:(lia) Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(setup_decodes_registered_witness db u si arr sponge_state_address sponge_pad_address out
count m lo (w2n si) (w2n fin) initialized_attempt_tail
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia) Extent RowOrder
As Ap ltac:(lia) ltac:(lia) ltac:(lia) SiSpan Rdb Mk)
as(tab & z0 & finish & en & last0 & hash & decoded & _ & Route & Code & _ & _ & _ & _ & _ & _ &
ws & bs & Forest & Pointer & Registry & RegistryRange & RegistryLow & RowsLow & Protect).
pose proof(setup_tail_state finish u Code Route)as Equal;subst finish.
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(transport_decoded_descriptors b u pl fin fin Desc (N.le_refl _));intros;apply Keep;lia.
- exists lo,ws,bs;split;[exact Lo|split;[exact Forest|]].
exists tab,arr,count.
assert(HashFit:forall hash,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord hash) ->w2n hash+40<=w2n si).
{ intros hash_ptr Binding.
change(FLOOKUP(globals(startup_mpt_state(set_clock k s0)))(strlit "mpt_hash_scratch")=Some(ValWord hash_ptr))in Binding.
rewrite OutStart in Binding;injection Binding as <-;exact OutRoom. }
exact(conj Pointer(conj Registry(conj RegistryRange(conj RegistryLow(conj RowsLow(conj Protect(conj DigitFit HashFit))))))).
Qed.
End QcM0.

Module QcvF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qa6P Qdn QeG Qfl QBt QQ Qax Qad Qae Qar QJ QN QT Qbx QaB Qbdg Qa1 Qau Qbb Qcz QcH QbN Qbm QG Qaf Qab Qak Qao QaON QfV Qa0 Qdz Qb7 QeK Qcc Qag Qac Qbg QaX QaD QY QZS QcJ Qap Qav QrP QhN Qay Qcb QaUr QaNQ QamJ Qatd QqA.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Import Qde QcM0.
Theorem reached_header_witness_workspace input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start header_binding h ->
exists hp ws bs item,heap_ptr_at h hp /\w2n hp<=w2n heap_limit /\sourceBase<=w2n ws /\
FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache h hp ws item /\
(exists lo hi,w2n sponge_frontier+16<=lo /\w2n sponge_frontier+16<=hi /\block_witness_forest h ws bs lo hi /\registered_witness_layout start h ws lo hi).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D). }
destruct header_scan_checked as(U & Check & Read).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Site)as(st & Origin & Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Origin)as(hp & ws & bs & item & Ptr & Bound & Low & Bs & Older & Workspaces & Own & NibOrder).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ U Check (proj1 Ms) Route))as(t & Run & Mg).
pose proof(read_only_sound _ (@no_reads_sound _) _ Read _ _ _ (proj1 Ms) Run)as Same.
assert(Gl:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite <-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
assert(Dom:memaddrs h=memaddrs st)by(rewrite(proj2(path_mapped _ _ _ _ M Site)),(proj2 Ms);reflexivity).
assert(Byte:be h=be st)by(rewrite(reached_byte_order _ _ _ _ Site),(reached_byte_order _ _ _ _ Origin);reflexivity).
exists hp,ws,bs,item;split;[unfold heap_ptr_at;now rewrite Gl|split;[exact Bound|split;[exact Low|]]].
split;[now rewrite Gl|split;[exact Older|split;[exact Workspaces|]]].
split;[exact(witness_cache_frame_data st h hp ws item Dom Byte Mem Gl Own)|].
destruct(initialized_witness_registry_floor input ctxt s0 k st D Origin)
as(si & pl & fin & key & _ & _ & _ & _ & StartKey & Sponge & KeyEnd & _ & _ & lo & world & block & Lo & Forest &
tab & arr & count & Db & _ & Extent & _ & _ & Registry & DigitFit & HashFit).
assert(Where:FLOOKUP(globals st)(strlit "ws")=Some(ValWord world)).
{ destruct(block_witness_forest_at_state st world block lo(w2n si)Forest)
as(bound & kinds & live & root & W & _);exact W. }
rewrite(proj1 Own)in Where;injection Where as <-.
assert(Block:FLOOKUP(globals st)(strlit "bs")=Some(ValWord block))by exact(proj1 Forest).
rewrite Bs in Block;injection Block as <-.
exists lo,(w2n si);split;[exact Lo|split;[lia|split]].
- unfold block_witness_forest,protected_witness_forest in *;rewrite Mem,Gl;exact Forest.
- assert(Layout:registered_witness_layout start st ws lo(w2n si)).
{ split;[lia|split].
- intros ptr Named.
change(FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key))in StartKey.
change(FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord ptr))in Named.
rewrite StartKey in Named;injection Named as <-;exact KeyEnd.
- split;[exact DigitFit|split].
+ intros nib Binding;destruct(proj1(proj2(proj2 Workspaces)))as(digits & StartupDigits & _).
pose proof(NibOrder nib digits Binding StartupDigits);pose proof(DigitFit digits StartupDigits);lia.
+ split;[exact HashFit|exists tab,arr,count;exact(conj Db(conj Extent Registry))]. }
exact(registered_witness_layout_frame start st h ws lo(w2n si) Layout Dom Byte
ltac:(now rewrite Mem) (fun a _ _=>ltac:(now rewrite Mem))).
Qed.
End QcvF.

Module QaCF.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qde QcvD Qdn Qf8 QdW QeK Qc9 Qfj QcN Qdd Qah Qgg Qai QaP Qay Qbc Qaf QJ QN QT QU Qad Qae Qar Qao QG QamJ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Import QqA Qar QcvF Qap.

Definition initialized_witness_bounds (lo hi:N):Prop:=
w2n sponge_frontier+16<=lo /\w2n sponge_frontier+16<=hi.




Theorem initialized_header_witness_cache_return_with_registry input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists out hp ws bs item,reached QG.entry_call start constructor_tail out /\
reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at out hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache out hp ws item /\sponge_block_table out hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest out ws bs lo hi /\registered_witness_layout start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(initialized_header_descriptor_binding input ctxt s0 k sys D Sys)
as(h & hdr & si & pl & arr & n & Site & Route & H & Max & Table & Si & Obj &
PlLo & PlHi & Arr & Count & Bound & Order & Room & Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)
as(heap & ws & bs & item & Ptr & _ & _ & Bs & Older & Workspaces & Cache & lo & hi & Low & High & Forest & Registry).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Table as(bs' & read & Block & _ & _ & Below & Fit & _).
rewrite Bs in Block;injection Block as <-.
assert(C:code h=guest_table)by exact(path_code _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)
h (function_body guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(reach_first _ _ _ _ Route)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=
Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body
(set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction)
sys C (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;
destruct E as(vs & Args & Lookup & _) end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_ && _)%bool in Lookup;
[injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(payload_header_body,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>
set(en:=entry)in *;set(ret:=rv)in *;set(last:=fin)in *;rename Run into Main
end.
assert(At:reached QG.entry_call start payload_header_body en)
by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:has_word en(strlit "si")si)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(returning_payload_header_keeps_witness_cache input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest
(proj1 Registry) RegistryCeiling (proj1(proj2 Registry)) Older ltac:(lia) Prior Saved Main ltac:(lia))
as(hp & Hp & Span & New & Graph & Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+ change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(payload_header_body,en)C eq_refl _ _ Main);exact Bs.
+ split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(returning_validated_header_table input ctxt s0 k en last hdr si pl arr n ret lower
D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
* change(sponge_block_table last hp).
exact(sponge_block_table_frame last last hdr hp BlockTable (proj1 Span)
eq_refl eq_refl (fun _ _ _=>eq_refl)).
* exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_ & _ & _ & Record & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain & _ & Endian & _).
change(registered_witness_layout start last ws lo hi).
exact(registered_witness_layout_frame start en last ws lo hi Registry Domain Endian
(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End QaCF.

Module QI1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaCF Qde Qdn Qgl Qgm QaA QaDb QfP Qfj QcN Qai QaN QQ QG QJ Qaf Qbc Qab Qaa Qad Qae Qar QaX Qam Qbj QZ QaD QY Qbg Qak Qav Qah Qdd Qay Qlf Qap QN QT Qax Qfs Q1F Qbb QamJ.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Lemma witness_cache_word_frame {F}(s t:state 64 F)hp stop ws item:
witness_storage_cache s hp ws item ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
witness_storage_cache t stop ws item.
Proof.
intros(Ws & (D & W) & Size & Older & Ready) Grow Dom Byte Same Keep.
assert(Header:instance_segments item(table_address item)88)by(left;auto).
pose proof(proj2(instance_span s hp item _ _ Ready Header))as End.
split;[now rewrite Same|split].
- split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact W| |]].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
pose proof Ready as(B & K & S & R).
split;[exact B|split;[exact K|split;[exact S|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes item) _ R Grow K eq_refl Dom Byte _).
intros b len a Part Cell;pose proof(instance_span s hp item b len Ready Part)as Span.
unfold contained_word in Cell;apply Keep;lia.
Qed.

Local Example constructor_hash_shape :
Qfj.constructor_tail=Seq Skip block_hash_allocation.
Proof. vm_compute;reflexivity. Qed.

Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):
reached Qfj.constructor_tail s (function_body guestFn_process_unchecked_system_transaction)sys ->
reached block_hash_allocation s (function_body guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p & u & SkipStep & _)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_ =>
rewrite evaluate_eqn in Run;injection Run as <-;exact Tail
end.
Qed.

Local Example hash_prefix_retains_witness_pointer:
keeps_key(strlit "ws")outside_state_init block_hash_allocation=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:
keeps_key(strlit "bs")after_init_name block_hash_allocation=true.
Proof. vm_compute;reflexivity. Qed.

Import QqA.

Theorem initialized_witness_cache_at_versioned input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start vvh_site t /\
reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache t hp ws item /\sponge_block_table t hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(initialized_header_witness_cache_return_with_registry input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(out & hp & ws & bs & item & Ctor & Desc & H & Max & Bs & Older & Workspace & Cache & Read & lo & hi & SourceLow & Forest & Registry).
assert(At:reached QG.entry_call start block_hash_allocation out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(system_versioned_table_frame_with_route start out sys hp lower M (declaration_base _ _ _ D)
At Route (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Read Prior Saved Cut)
as(t & Vvh & Prefix & End & Arenas & (stop & Ptr & Grow & Limit) & _ & Keep & Table).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ C
hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C
hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(witness_cache_word_frame out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+ exact(sponge_block_table_frame t t hp stop Table Grow eq_refl eq_refl (fun _ _ _=>eq_refl)).
+ exists lo,hi;split;[exact SourceLow|split].
* refine(block_witness_forest_frame out t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(registered_witness_layout_frame start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.


Local Example versioned_prefix_retains_witness_pointer:
keeps_key(strlit "ws")outside_state_init vvh_site=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:
keeps_key(strlit "bs")after_init_name vvh_site=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_witness_cache_at_validation input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start validation_site t /\
reached validation_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache t hp ws item /\sponge_block_table t hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(initialized_witness_cache_at_versioned input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b & hp & ws & bs & item & Vvh & End & Ab & H & Max & Bs & Older & Workspace & Cache & Read & lo & hi & SourceLow & Forest & Registry).
destruct(system_validation_table_frame_with_route start b sys hp M Vvh End Ab
(ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Read)
as(t & At & Prefix & Rest & Arenas & (stop & Ptr & Grow & Limit) & _ & Keep & Table).
pose proof(path_code _ _ (proj1 M) _ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ C
versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C
versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(witness_cache_word_frame b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+ exact(sponge_block_table_frame t t hp stop Table Grow eq_refl eq_refl (fun _ _ _=>eq_refl)).
+ exists lo,hi;split;[exact SourceLow|split].
* refine(block_witness_forest_frame b t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(registered_witness_layout_frame start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End QI1.

Module QcvG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QI1 Qgi Qdn Qlf QaA QcLI QcN Qdd Qah Qay QdF QQ Qax Qad Qae QaN QbU Qap QN QT QU Qar Qam QamJ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Example validation_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init header_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_validation_keeps_witness_cache {F}(en out:state 64 F) hp fp sp digits ws bs item lo hi rv:
mapped en ->arena_pointers en hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier ->
w2n sponge_frontier<=w2n ws ->w2n digits+640<=w2n ws ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
witness_storage_cache en hp ws item ->sponge_block_table en hp ->block_witness_forest en ws bs lo hi ->
header_digit_words en digits ->evaluate(header_body,en)=(Some(panSem.Return rv),out) ->
exists stop,heap_ptr_at out stop /\ w2n hp<=w2n stop /\ w2n stop<=w2n heap_limit /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
witness_storage_cache out stop ws item /\ sponge_block_table out stop /\block_witness_forest out ws bs lo hi /\
(forall a,w2n digits+640<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory out a=memory en a).
Proof.
intros M Ptr Ord Scratch Sponge Digit Bs Older Cache Tab Forest Writes Run.
destruct(returning_validation_words en out hp digits hp fp sp rv M Ptr Ord
(N.le_refl _) Scratch Writes Run)as((stop & Stop & Grow & Max) & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(W:w2n ws<=w2n bs).
{ pose proof Cache as(_ & _ & _ & Low & _).
pose proof(Older (table_address item) 88 (or_introl (conj eq_refl eq_refl)))as End.
lia. }
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (header_body,en)
(proj1 M) validation_keeps_witness_pointer _ _ Run)as RetWs.
pose proof(run_keeps_key _ _ (proj1 block_pointer_after_init) (header_body,en)
(proj1 M) eq_refl _ _ Run)as RetBs.
exists stop;split;[exact Stop|split;[exact Grow|split;[exact Max|split;[now rewrite RetBs|]]]].
split.
- refine(witness_cache_word_frame en out hp stop ws item Cache Grow Dom Byte RetWs _).
intros a A B;apply Keep;lia.
- split.
+ refine(sponge_block_table_owner_frame en out bs hp stop Tab Bs Grow RetBs Dom _).
intros a A B;apply Keep;lia.
+ split;[|exact Keep].
refine(block_witness_forest_frame en out ws bs hp lo hi Forest (proj1 Ptr)
(ex_intro _ stop(conj Stop(conj Grow Max)))RetBs RetWs _).
intros a Low High;apply Keep;lia.
Qed.
End QcvG.

Module QdcJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcvG QI1 Qde QrP QcT QhN Qgi QbuM QfX Qdn QaA QeK QcN Qfj Qbb Qay QaDb QQ QG QJ Qaf QN QT Qbc Qab Qaa Qak Qav Qad Qax Qae QaN Qai QaP Qgg Qar Qau Qao QdW Qcz QamJ.
Import QaCF.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example validation_digit_observer:
digit_observer_checked(before_call "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example validation_digit_mark:before_call "validate_header" validation_site=true.
Proof. vm_compute;reflexivity. Qed.

Import QqA.

Theorem initialized_environment_witness_cache input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists out hp ws bs item,reached QG.entry_call start environment_setup out /\
reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at out hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache out hp ws item /\ sponge_block_table out hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest out ws bs lo hi /\registered_witness_layout start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(initialized_witness_cache_at_validation input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & (h & fp & sp & P & O) & H & Max & Bs & Older & Workspace & Cache & Tab & lo & hi & SourceLow & Forest & Registry).
unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
destruct(reached_digit_workspace start s (before_call "validate_header") validation_site M Base
(declared_workspace_zero _ _ D) validation_digit_observer validation_digit_mark Visit)
as(digits & DigitOrigin & W & _).
pose proof Workspace as(Sponge & _ & (d & Orig & Below) & _).
unfold heap_ptr_at in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as <-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M Base Visit)as Scratch.
change(reached(Seq validation_call environment_setup)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) validation_call _ _ sys
(proj1 Ms) eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(validation_call,s)=(None,_) |- _=>pose proof E as Normal;
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Run & _ & ->)end.
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=
Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Normal). }
pose proof(validator_division_frame start en digits M At W)as Writes.
destruct(returning_validation_keeps_witness_cache en mid _ fp sp digits ws bs item lo hi rv
Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)
as(stop & Ptr & Grow & Limit & Record & Own & Read & Graph & Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry)) digits DigitOrigin)as DigitsHi.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
change(registered_witness_layout start mid ws lo hi).
refine(registered_witness_layout_frame start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End QdcJ.

Module QdcK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdcJ QI1 Qde Qdn Qlf QaA QfI Qgj QfJ Qbu Qdz Qb7 Qa0 Qbq QbJ Qb4 QdW Qdd Qah Qay QeK QQ QG QJ Qaf QN QT Qbc Qab Qaa Qak Qav Qad Qax Qae QaN Qai QaP Qgg Qar Qau Qao Qbg QcN QdS Qhn QkT QamJ.
Import QaCF.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example environment_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init (before_mark(before_call "execute_block")environment_setup)=true.
Proof. vm_compute;reflexivity. Qed.

Import QqA.

Theorem initialized_execute_suffix_witness_cache input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists t hp ws bs item,reached QG.entry_call start execute_suffix t /\
reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at t hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache t hp ws item /\ sponge_block_table t hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(initialized_environment_witness_cache input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & lo & hi & SourceLow & Forest & Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(environment_arenas start s lower M Base Prior Saved Visit
ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as(h & fp & sp & P & O).
unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
destruct(environment_crosses_execute _ s sys (proj1 Ms) Next)as(t & Path & Rest).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Check & _).
destruct(before_mark_state _ _ _ _ _
(lexical_prefix _ _ _ _ _ _ _ U Check (proj1 Ms) Path))as(last & Run & Mg).
pose proof(f_equal snd Mg : globals last=globals t)as G.
pose proof(f_equal fst Mg : memory last=memory t)as Data.
assert(Credit:allocated_through(w2n h)(globals t)).
{ rewrite <-G;refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _)
(before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop & Ptr & Grow & Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite <-G;exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (_,s)(proj1 Ms)
environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-G;exact(run_keeps_key _ _ (proj1 block_pointer_after_init) (before_mark(before_call "execute_block")environment_setup,s)(proj1 Ms)
eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite <-Data;exact(before_execute_words s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(witness_cache_word_frame s t h stop ws item Cache Grow Dom Byte WsKeep (fun a _ Low=>Keep a Low)).
- split.
+ exact(sponge_block_table_frame s t h stop Tab Grow BsKeep Dom (fun a _ Low=>Keep a Low)).
+ exists lo,hi;split;[exact SourceLow|split].
* exact(block_witness_forest_frame s t ws bs h lo hi Forest (proj1 P)
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep (fun a _ Low=>Keep a Low)).
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s t ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.

Theorem initialized_execute_body_witness_cache_with_registry input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists en hp ws bs item,reached QG.entry_call start block_body en /\
reached block_body en (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at en hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache en hp ws item /\ sponge_block_table en hp /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest en ws bs lo hi /\registered_witness_layout start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_execute_suffix_witness_cache input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & Facts).
assert(Cs:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p & en & Call & Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys
(child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QdcK.

Module QdcL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdcK QI1 Qde Qdn Qlf Qb4 QbF QbBK Qfz Qa6I Qf9 Qgw Qgj Qdy Qai QaP QaN QdW Qah Qay QeK Qbq QQ QG QJ Qaf QN QT Qbc Qab Qaa Qak Qav Qad Qax Qae Qar Qao Qbg QcN QamJ.
Import QaCF.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example execute_block_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init block_body=true.
Proof. vm_compute;reflexivity. Qed.

Import QqA.

Theorem initialized_builder_witness_cache input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists b hp ws bs bo item,reached QG.entry_call start bal_initialization_site b /\
reached bal_initialization_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache b hp ws item /\ block_output_layout b bo bo /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest b ws bs lo hi /\registered_witness_layout start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(initialized_execute_body_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(en & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & lo & hi & SourceLow & Forest & Registry).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(q & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
change(heap_ptr_at s hp)in H.
change(witness_storage_cache s hp ws item)in Cache.
change(sponge_block_table s hp)in Tab.
change(registered_witness_layout start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached block_body en output_init s)
by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(reached_trans _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O).
unfold heap_ptr_at in H;rewrite(proj1 P)in H;injection H as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(q & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(q & out & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(allocate_output,s)=(None,?mid),
Clear:evaluate(clear_output,?mid)=(None,?out) |- _=>
set(output:=out)in *;
destruct(initialize_output_table s mid output bo bo fp sp Ms P O (N.le_refl _) Tab Alloc Clear)
as(Out & Room & Pa & Oa & KeepTable);
destruct(initialized_output_prefix_frame s mid output bo bo fp sp Ms P O (N.le_refl _) Alloc Clear)
as(_ & BsClear & KeepClear)
end.
assert(Ready:block_output_layout output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(heap_next bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached block_body en output_tail output)
by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(prefix_crosses_factories _ output sys bo bo Mo Ready R4)
as(b & Path & Tail & Layout & (_ & BsFactory & KeepFactory)).
pose proof(reached_trans _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_ & _ & (stop & Ptr & Grow & Limit) & _).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Men) execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)
by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(witness_cache_word_frame s b bo stop ws item Cache ltac:(lia) Dom Byte WsKeep (fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
exists lo,hi;split;[exact SourceLow|split].
+ assert(Frontier:allocated_through(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(now rewrite BsFactory,BsClear).
exact(block_witness_forest_frame s b ws bs bo lo hi Forest (proj1 P)
Frontier Key WsKeep (fun a _ Low=>Keep a Low)).
+ pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s b ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End QdcL.

Module QcvH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdcL QI1 Qde Qdn Qlf Qc4 QcV Qb1 Qf9 Qfz QeQ Qd3 Qgw Qai QaP QaN QdW Qah Qay QeK Qbq QQ QG QJ Qaf QN QT Qbc Qab Qaa Qak Qav Qad Qax Qae Qar Qao Qbg QamJ Qatd.
Import QaCF.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table) lo buf:
initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop & _ & Room & _ & Rest);specialize(IH stop Rest);lia.
Qed.

Local Example builder_prefix_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init bal_initialization_site=true.
Proof. vm_compute;reflexivity. Qed.

Import QqA.

Theorem initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists b hp ws bs bo item,reached QG.entry_call start beacon_call_site b /\
reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache b hp ws item /\ block_output_layout b bo bo /\
installed_builder_regions b (w2n bo+88) /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest b ws bs lo hi /\registered_witness_layout start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(initialized_builder_witness_cache input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & bo & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Layout & fLo & fHi & WitnessLow & Forest & Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(bal_site_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Visit
ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & ret & E & Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Ms) eq_refl Tail)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & out & Sk & Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _
(child_code _ _ _ _ (proj1 Ms) E) eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as <- end.
match goal with Run:evaluate(bal_call,s)=(None,?st)|-_=>
set(b:=st)in *;pose proof(returning_bal_table s b bo bo Ms A Layout Run)as Out;
destruct(returning_builder_regions s b (w2n hp) Ms A (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Run)
as(Regions & lo & Low & _ & BsKeep & Keep);
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte
end.
pose proof Regions as(origin & buf & stop & Front & Ptr & Align & (Room & Limit) & Key & Tables).
pose proof(builder_rows_before_buffer b builder_rows origin buf Tables)as Grow.
assert(At:reached bal_initialization_site s beacon_call_site b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms)
builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_ & _ & (cursor & Current & End & _) & _).
unfold heap_ptr_at in H;rewrite H in Current;injection Current as <-.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(witness_cache_word_frame s b hp stop ws item Cache ltac:(lia) Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+ exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+ exists fLo,fHi;split;[exact WitnessLow|split].
* assert(Frontier:allocated_through(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(block_witness_forest_frame s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s b ws fLo fHi Registry Dom Byte
(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End QcvH.

Module QatK.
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
Import QbK Qkq Qj3 QIE Qs3 Qd1.
Import QamZ.
Import Qh3.
Import Qa3 QbT Qa2 Qdi Qdl QDC Qgo QeI Qef.
Lemma ordered_linked_row {F}(s:state 64 F)owner lo hi hp rows row:
sourceBase<=w2n lo ->w2n hi<=w2n hp ->row_compatible row ->List.In row rows ->
records_in_order s owner lo hi rows ->exists item,leaf_table_slot s owner(record_offset row)(table_address item) /\
truncate_row s hp item /\table_bytes item=record_key_size row /\w2n lo<=w2n(table_address item).
Proof.
intros Base Top Compat In Rs.
destruct(ordered_row_member s owner lo hi rows row In Rs)as(tab & stop & Low & (Slot & Span & Empty) & Bound).
destruct(empty_row_instance s tab stop row ltac:(lia) Compat Empty)as(item & Addr & Size & Str & B & W & Wide & Contents).
exists item;rewrite Addr;split;[exact Slot|split;[|auto]].
apply(widen_truncate_row s stop hp item ltac:(lia)).
split;[split;[exact B|split;[exact W|split;[exact Wide|now apply fresh_contents_reusable]]]|].
left;rewrite Addr;destruct Empty as(ks & ns & ord & half & _ & _ & Root & _);exact Root.
Qed.


Theorem fresh_block_lookup_row {F}(s:state 64 F)bs hp:
sourceBase<=w2n(heap_next bs(n2w 80)) ->w2n(block_key_address bs)<=w2n hp ->heap_ptr_at s hp ->
initial_block_tables s bs ->linked_block_index s bs.
Proof.
intros Base Top Ptr (_ & _ & Rs).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(ordered_linked_row s bs _ _ hp _ _ Base Top (block_row_compatible _ In) In Rs)as(a & Slot & R & Width & Low).
exists hp,a;exact(conj Ptr(conj Slot(conj R Width))).
Qed.
End QatK.

Module Qakf.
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
Import Qad QN Qaf QJ QG QT Qae Qat Qap QqA Qgo QbN Qai Qa3 Qa2 QaD Qb1 QaA Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import SourceSemantics.
Import Qazu QcvH Qgr QaCF QamJ Qkv QatK Qaz QeI QaJ Qbw QpG Qfz Qdn Qax QfV Qao Qav QdY.
Import Qaak QY.
Theorem initialized_ordered_replay_block input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b hp ws lo hi bs storage,reached QG.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\block_before_output start b hp ws lo hi bs storage /\ordered_replay_block b ws bs storage.
Proof.
intros D start Sys Cut U P.
destruct(initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut U P)
as(b & hp & ws & bs & bo & item & At & Path & H & Limit & Bs & Older & Work & Cache & Layout & Builder & lo & hi & (Floor & High) & Forest & Reg).
destruct(initialized_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b' & hdr & bo' & arr & pl & rows & n & bs' & At' & _ & (_ & Head & (top & Ptr & Amt) & _) & _ & _ & (_ & Bs' & _ & _ & Low & End & _) & Key & Initial & _).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(unique_beacon_call_state start b b' C At At')as ->.
rewrite Bs in Bs';injection Bs' as <-. unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
pose proof Initial as(Base & KeyLow & Rs).
assert(Member:List.In(Build_record_table 32 20 24 32)(block_rows++[account_index_table]))by(cbn[block_rows List.app List.In];tauto).
destruct(ordered_linked_row b' bs (heap_next bs(n2w 80))(block_key_address bs) hp (block_rows++[account_index_table])(Build_record_table 32 20 24 32) ltac:(pose proof Base;lia) ltac:(lia) (block_row_compatible _ Member) Member Rs)
as(storage & Slot & Row & Width & Bound).
pose proof(proj2(proj2(proj2 Forest)))as Hi.
pose proof Cache as(Ws & _ & _ & Gap & _).
assert(WsBs:w2n ws+40<=w2n bs)by(specialize(Older _ _ (or_introl(conj eq_refl eq_refl)));lia).
assert(StorageLow:hi<=w2n(table_address storage))by lia.
exists b',hp,ws,lo,hi,bs,storage;split;[exact At'|split;[exact Path|split;[exact H|]]].
split.
2:{ split;[lia|split;[lia|]].
assert(Ix:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(ordered_linked_row b' bs (heap_next bs(n2w 80))(block_key_address bs) hp _ _ ltac:(lia) ltac:(lia)(block_row_compatible _ Ix)Ix Rs)as(index & Index & _ & _ & Order).
intros tab (_ & Word);destruct Index as(_ & Val);change(gas_cell b' bs 72=panSem.Word(table_address index))in Val;rewrite Word in Val;injection Val as ->;lia. }
unfold block_before_output;split;[exact Limit|split;[lia|split;[exact High|split;[exact Hi|split;[lia|split;[exact Ws|split;[exact Reg|split;[exact Bs|split;[lia|split;[|exact(conj Slot(conj(proj1 Row)(conj Width StorageLow)))]]]]]]]]]].
exact(fresh_block_lookup_row b' bs hp ltac:(lia) ltac:(lia) H Initial).
Qed.
End Qakf.

Module QbU1.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import QdR QT QJ Qa9 QaoD Qauv.
Local Opaque evaluate.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Lemma fixed_binding_tail {F} k sh f args tail (en u caller:state 64 F) target:
lchild(DecCall k sh f args tail)en tail u ->
target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)en target caller ->
lreach tail u target caller.
Proof.
intros Edge Ne At;destruct(lreach_first _ _ _ _ At)as[(Eq & _)|(q & v & Step & Rest)];[contradiction|].
inversion Edge;subst;inversion Step;subst.
repeat match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(? & ? & ? & ?) end.
match goal with R:lreach ?p ?x ?t ?c |- lreach ?p ?y ?t ?c =>replace y with x by congruence;exact R end.
Qed.
Theorem replay_suffix_at {F}(en copied gate site:state 64 F)p:
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
p<>replay ->p<>after_cache_copy ->lreach replay en p site ->lreach after_root_table gate p site.
Proof.
intros Copy New D1 D2 At.
apply(fixed_binding_tail _ _ _ _ _ copied gate site p New D2).
exact(fixed_binding_tail _ _ _ _ _ en copied site p Copy D1 At).
Qed.
Import Qdb.
Local Lemma child_length {F} p(s:state 64 F)q u:lchild p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof.
destruct 1;cbn[subs List.length]; try rewrite List.length_app;try lia.
destruct(negb _);lia.
Qed.
Local Lemma reach_length {F} p(s:state 64 F)q u:lreach p s q u ->
(List.length(subs q)<=List.length(subs p))%nat.
Proof. induction 1;[lia|eapply Nat.le_trans;[eapply child_length;eassumption|assumption]]. Qed.
Local Lemma replay_prefix_root {F} p(s t:state 64 F):
(p=after_cache_copy \/p=after_root_table) ->lreach p s p t ->s=t.
Proof.
intros Is At;destruct(lreach_first _ _ _ _ At)as[(_ & Eq)|(q & u & Edge & Tail)];[congruence|].
pose proof(reach_length _ _ _ _ Tail)as Le.
assert(Lt:(List.length(subs q)<List.length(subs p))%nat)by(destruct Is as[->| ->];inversion Edge;subst;apply Nat.lt_succ_diag_r);lia.
Qed.
Theorem replay_prefix_edges {F}(en copied gate:state 64 F):
lreach replay en after_cache_copy copied ->lreach after_cache_copy copied after_root_table gate ->
lchild replay en after_cache_copy copied /\lchild after_cache_copy copied after_root_table gate.
Proof.
intros First Second;split.
- destruct(lreach_first _ _ _ _ First)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(E:q=after_cache_copy)by(inversion Edge;reflexivity);subst q.
rewrite <-(replay_prefix_root _ u copied(or_introl eq_refl)Tail);exact Edge.
- destruct(lreach_first _ _ _ _ Second)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(E:q=after_root_table)by(inversion Edge;reflexivity);subst q.
rewrite <-(replay_prefix_root _ u gate(or_intror eq_refl)Tail);exact Edge.
Qed.
End QbU1.

Module QcM1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import extra.
Import Qls QZ QaJc Qao Qcvo Qjd QaX Qlw QbP Qaj QdR QY Qauu Qauv QaW ProtectedGlobal Qah Qcj Qdv Quu Qci QiS Qmp QHL.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition sw_tail:=match after_root_table with Dec _ _ _ p=>p|_=>Skip end.
Local Example read_checks:call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(function_body guestFn_htab_copy)=true /\
call_global_check(strlit "bs")(preserves_key(strlit "bs")6)(function_body guestFn_htab_new)=true /\
keeps_local(strlit "sw")sw_tail &&nobind(strlit "sw")sw_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem replay_item_storage_pointer {F}(en caller:state 64 F)cache row bs tab p:
mapped en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->reusable_instance_ready en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->
w2n bs+40<=w2n cache ->leaf_table_slot en bs 32 tab ->
(p=account_cache_item \/p=storage_cache_item) ->lreach replay en p caller ->has_word caller(strlit "sw")tab.
Proof.
intros M H Al L Row Bs [Dom Slot] Fit [D32 V32] Item Visit.
assert(Diff:p<>replay /\p<>after_cache_copy /\p<>after_root_table)by(destruct Item as[->| ->];repeat split;discriminate).
destruct Diff as(D1 & D2 & D3).
assert(Arg:eval en(gas_load(strlit "bs")72)=Some(ValWord(table_address row))).
{ unfold gas_load;cbn[eval];rewrite(gas_address_eval _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold gas_cell in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(ProofBatch0063.QaoD.binding_path _ _ _ _ after_cache_copy en caller p D1 Visit)as(body & ls & rt & val & z & (vs & Args & Lookup & _) & Run & Step & Tail).
change(OPT_MMAP(eval en)[gas_load(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ ProofBatch0063.QaoD.copy_decl Lookup)as(q & [= <-] & T & ->).
set(entry:=set_locals ls(dec_clock en))in *.
destruct(returned_cache_ownership false entry z cache row val M (ready_same_memory en entry cache row Row eq_refl eq_refl eq_refl) H Al L T Run Logic.I)
as(keys & nodes & ord & stop & -> & Hz & Az & Limit & Rc & J & Old).
set(copied:=set_var(strlit "cache")(ValWord cache)(set_locals(locals en)z))in *.
assert(Mc:mapped copied)by exact(mapped_preserved _ _ _ _ Run M).
pose proof(full_globals_sound (strlit "bs") _ (preserves_key_sound _ 6) _ (proj1 read_checks) entry z _ (proj1 M)Run)as Bs1.
destruct(ProofBatch0063.QaoD.binding_path _ _ _ _ after_root_table copied caller p D2 Tail)as(body & ls2 & rt2 & v & last & Enter & Body & Step2 & Rest).
pose proof Enter as(vs & _ & Lookup2 & _);rewrite(proj1 Mc)in Lookup2.
destruct(returning_replay_allocation copied last (strlit "htab_new")vs body ls2 rt2 _ v eq_refl Mc Hz Limit Lookup2 Body)as(_ & Older).
pose proof(mapped_body copied _ vs _ _ _ body ls2 rt2 (proj1 Mc)ProofBatch0064.Qauv.new_decl ltac:(rewrite(proj1 Mc);exact Lookup2))as ->.
set(gate:=set_var(strlit "new_roots")v(set_locals(locals copied)last))in *.
pose proof(full_globals_sound(strlit "bs") _ (preserves_key_sound _ 6) _ (proj1(proj2 read_checks)) (set_locals ls2(dec_clock copied))last _ (proj1 Mc) Body)as Bs2.
assert(Global:FLOOKUP(globals gate)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs));rewrite Bs2;change(FLOOKUP(globals z)(strlit "bs")=Some(ValWord bs));rewrite Bs1;exact Bs).
assert(Top:w2n cache<=w2n stop).
{ pose proof(replay_segment_interval z stop (copied_cache_row row cache keys nodes ord) cache 88 cache Rc
(or_introl(conj eq_refl eq_refl))ltac:(unfold contained_word;lia))as(_ & Bound);lia. }
assert(Adr:w2n(bs+n2w 32)%w=w2n bs+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt cache);lia);reflexivity).
assert(Cell:memory gate(bs+n2w 32)%w=panSem.Word tab).
{ change(memory last(bs+n2w 32)%w=panSem.Word tab);rewrite Older by lia;change(memory z(bs+n2w 32)%w=panSem.Word tab);rewrite Old by lia;exact V32. }
change(lreach(Dec(strlit "sw")One(gas_load(strlit "bs")32)sw_tail)gate p caller)in Rest.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Eq & _)|(value & Read & Path)];[contradiction D3|].
destruct(load_scalar_word _ _ _ _ (gas_address_eval _ _ _ _ Global) Read)as(w & -> & Word).
rewrite Cell in Word;injection Word as <-.
unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2(proj2 read_checks))Path);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcM1.

Module Qb9d.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcM1 QHL Qjd QaX Qbs QaJc.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem replay_item_from_interval {F}(en site:state 64 F)cache upper bs row storage hi p:
mapped en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
reusable_instance_ready en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->hi<=w2n(table_address storage) ->
(p=account_cache_item \/p=storage_cache_item) ->lreach replay en p site ->replay_registry_interval en upper hi site ->
has_word site(strlit "sw")(table_address storage) /\reusable_instance_ready site cache storage.
Proof.
intros M H Al L Row Bs Slot Fit Sw Upper Ready Floor It At (_ & Frame).
split;[exact(replay_item_storage_pointer en site cache row bs _ p M H Al L Row Bs Slot Fit Sw It At)|].
pose proof Ready as(Base & Key & Wide & Content);split;[exact Base|split;[exact Key|split;[exact Wide|]]].
pose proof(lreach_reached _ _ _ _ At)as Reach.
apply(reusable_contents_frame en site upper cache _ _ _ (table_lanes storage) _ Content Upper Key eq_refl
(reached_domain _ _ _ _ Reach)(QHL.reached_byte_order _ _ _ _ Reach)).
intros b n w Seg C;destruct(replay_segment_interval en upper storage b n w Ready Seg C)as(Lo & Top).
exact(Frame w ltac:(lia) Top).
Qed.
End Qb9d.

Module QdcM.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa9 QJ QcR QfG Qac QaB QaZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QR1.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis monotone:forall s t,state_frame t=state_frame s ->clock t<=clock s ->P s ->P t.
Local Abbreviation normal_region_phrase := (QR1.normal_region_phrase root en P).

Hypothesis atomic:forall p,leaf p=true ->normal_region_phrase p.
Hypothesis binding:forall key sh f args tail (s u:state 64 F),
bound f=true ->lreach root en(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail u ->P s ->P u.

Local Lemma bounded_region_while g b:ordinary_with_bytes b=true ->normal_region_phrase b ->normal_region_phrase(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(byte_flow_sound b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(monotone s (dec_clock s) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia) Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in *;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.

Theorem bounded_region_sound p:normal_region_check leaf bound p=true ->normal_region_phrase p.
Proof.
induction p;cbn[normal_region_check];match goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;
try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Ev & Body & ->).
lazymatch type of At with lreach _ _ (Dec _ ?sh _ _) _=>assert(Shape:sh=shape_of v) end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(monotone u (leave_local st u _) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia)(IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(monotone st (set_var _ v st) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia) Own)Body)).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;destruct(seq_done _ _ _ _ Run)as(u & Left & Right).
exact(IHp2 B _ _ (lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _ (lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O & B);apply bounded_region_while;auto.
- rewrite andb_true_iff;intros(C & B)st t At Own Run.
destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & v & Edge & Body & ->).
exact(monotone v (leave_local st v _) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia)(IHp B _ _ (lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem bounded_region_at_site q t:
normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true /\P t) \/
exists mark s,leaf mark=true /\lreach root en mark s /\P s /\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe & Own)|(m & u & Hit & Start & Entry & Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(monotone s (set_var x val s) eq_refl ltac:(cbn[clock set_clock dec_clock set_var set_locals leave_local];lia) Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(bounded_region_sound p (proj1 Safe) s u(lrs _ _ _ _ _ _ At(l_seql p q s)) Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia) Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+ exact(bounded_region_sound p Body (dec_clock s) u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(monotone s(dec_clock s)eq_refl ltac:(cbn[clock dec_clock set_clock];lia) Own)H2).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End QdcM.

Module QbU2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad QaA Qac Qat.
Import QR1 Qan QJ Qaf Qa9 Qer Qf3 QIt QbQ QdR.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QawH QdcM QaP.
Lemma monotone_returning_calls {F} root(en:state 64 F)(P:state 64 F->Prop) family:
normal_region_check(normal_call_leaf family)family root=true ->
(forall s t,state_frame t=state_frame s ->clock t<=clock s ->P s ->P t) ->
(forall p f args,family f=true ->calls_here p f args ->returning_site_frame root en P p f args) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,normal_call_leaf family p=true ->normal_region_phrase root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[normal_call_leaf]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
- destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);eapply (Same u);[reflexivity|apply N.le_refl|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+ destruct(assignment_call _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
eapply (Same z);[reflexivity|apply N.le_refl|];eapply(Calls (Call(Some(Some(Local,key),None))m l) m l Mark (conj eq_refl eq_refl) u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(assigned_call_clock _ _ _ _ _ Run)))|exact Body].
+ destruct(call_none _ _ _ _ Run)as(body & ls & rt & val & z & Enter & Body & ->).
eapply (Same z);[reflexivity|apply N.le_refl|];exact(Calls (Call(Some(None,None))m l) m l Mark(conj eq_refl eq_refl) u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail (st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|apply N.le_refl|]end;eapply(Calls (DecCall key (shape_of val) f args tail) f args Name(conj eq_refl eq_refl));eassumption. }
destruct(bounded_region_at_site root en P (normal_call_leaf family)family Same Atom Bind q s Check Initial Site)as[(_ & Done)|(p & u & Leaf & At & Own & Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_ & ->)|(? & ? & Edge & _)];[exact Own|].
inversion Edge;subst;cbn[normal_call_leaf]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.

 
Theorem returning_calls_with_history {F} root(en:state 64 F)(P:state 64 F->Prop) family:
normal_region_check(normal_call_leaf family)family root=true ->
(forall s t,state_frame t=state_frame s ->P s ->P t) ->
(forall p f args,family f=true ->calls_here p f args ->forall s pc ls rt ret t,
lreach root en p s ->P s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Frame Calls Init.
assert(Sweep:forall used q s,lreach root en q s ->clock en-clock s<=used ->P s).
{ induction used as[used IH]using(well_founded_induction N.lt_wf_0).
intros q s Route Bound.
set(Cut:=fun t:state 64 F=>clock en-clock t<=used ->P t).
enough (C:Cut s)by(exact(C Bound)).
eapply(monotone_returning_calls root en Cut family Check).
- intros x y Same Decl Own Limit;apply(Frame x y Same);apply Own;lia.
- intros p f args Family Here x pc ls rt ret t At Own Enter Run Limit.
pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le.
apply(Calls p f args Family Here x pc ls rt ret t At ltac:(apply Own;lia) Enter Run).
intros target prior Visit Strict;pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Visit))as Top.
eapply(IH (clock en-clock prior));[lia|exact Visit|lia].
- exact(fun _=>Init).
- exact Route. }
intros q s At;exact(Sweep _ q s At(N.le_refl _)).
Qed.
End QbU2.

Module QbrA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb9c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Local Example pair_sites_checked:
normal_region_check(normal_call_leaf replay_call_family)replay_call_family after_root_table=true /\
List.filter replay_setter_site(subs after_root_table)=[storage_cache_site;storage_root_write;account_table_site].
Proof. vm_compute;split;reflexivity. Qed.
Definition remaining_pair_writer f:=replay_call_family f &&negb(replay_readers f||replay_allocators f||bool_decide(f=strlit "htab_set")).
Import QbU2.
Definition history_site_frame {F} root (en:state 64 F)(P:state 64 F->Prop)p f args:=
forall s pc ls rt ret t,lreach root en p s ->P s ->QJ.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach root en q prior ->clock t<clock prior ->P prior) ->P t.
Theorem replay_pair_history {F}(start en copied u:state 64 F)cache roots protect:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en after_cache_copy copied ->lreach after_cache_copy copied after_root_table u ->
has_word copied(strlit "cache")cache ->has_word u(strlit "new_roots")roots ->w2n cache<=w2n roots ->
replay_table_pair cache roots protect u ->replay_item_inputs en cache ->
(forall p f args,remaining_pair_writer f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots protect)p f args) ->
forall q caller,lreach after_root_table u q caller ->replay_table_pair cache roots protect caller.
Proof.
intros M B Outer Copy Root Cache Roots Order Init Items Writers.
apply(returning_calls_with_history after_root_table u _ replay_call_family(proj1 pair_sites_checked));[exact(replay_pair_frame _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Body History.
pose proof(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Root At)as Tail.
pose proof(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Copy Tail)as Route.
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Route))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
pose proof(path_mapped _ _ _ _ M Outer)as Me.
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
apply(replay_pair_frame _ _ _ s t);[exact(ProofBatch0063.Qan0.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Body)|exact Own]. }
destruct(replay_allocators f)eqn:Alloc;[exact(replay_pair_alloc s t cache roots protect f args pc ls rt ret Ms Alloc Own Enter Body)|].
destruct(bool_decide(f=strlit "htab_set"))eqn:Test.
2:{ assert(W:remaining_pair_writer f=true)by(unfold remaining_pair_writer;rewrite Family,Read,Alloc,Test;reflexivity).
exact(Writers p f args W Here s pc ls rt ret t At Own Enter Body History). }
apply bool_decide_spec in Test;subst f.
assert(In:List.In p(List.filter replay_setter_site(subs after_root_table))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[E _];subst;reflexivity. }
rewrite(proj2 pair_sites_checked)in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_ <-].
- eapply proj1;eapply(replay_pair_set_call start s t cache roots protect (strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret M B Actual
(or_introl eq_refl)(replay_cache_local copied s cache _ Cache Tail) Own);[|exact Enter|exact Body].
intros key V;exact(storage_replay_item_key false en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site)).
- apply replay_pair_swap;eapply proj1;eapply(replay_pair_set_call start s t roots cache protect (strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret M B Actual
(or_intror eq_refl)(root_table_local u s roots _ Roots At)(replay_pair_swap _ _ _ _ Own));[|exact Enter|exact Body].
intros key V;pose proof(storage_replay_item_key true en s cache key Me Route V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia.
- eapply proj1;eapply(replay_pair_set_call start s t cache roots protect (strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret M B Actual
(or_introl eq_refl)(replay_cache_local copied s cache _ Cache Tail) Own);[|exact Enter|exact Body].
intros key V;exact(account_cache_item_key en s cache key Me Route V(fun x Site=>Items _ x(or_introl eq_refl)Site)).
Qed.
End QbrA.

Module Qci3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbrA Qb9c QaJc Qmf QeJ QeL.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Example replay_setter_sites:List.filter replay_setter_site(subs replay)=[storage_cache_site;storage_root_write;account_table_site].
Proof. vm_compute;reflexivity. Qed.
Definition replay_pair_at_setters {F}(en:state 64 F)cache:Prop:=
forall p caller args,lreach replay en p caller ->calls_here p(strlit "htab_set")args ->
exists roots,has_word caller(strlit "cache")cache /\has_word caller(strlit "new_roots")roots /\
w2n cache+88<=w2n roots /\replay_table_pair cache roots(old_cache_words cache)caller.
Local Lemma registry_after_table {F}(en caller last:state 64 F)ws hi cache roots:
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->replay_registry_interval en ws hi caller ->
replay_table_pair cache roots(old_cache_words cache)last ->
(forall a,old_cache_words cache a ->memory last a=memory caller a) ->
replay_registry_interval en ws hi last.
Proof.
intros Low Enough Old(_ & Saved)(hp & r & b & Ptr & Lim & A & _ & _ & _ & R & _) Writes.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);rewrite <-A;lia. }
split;[exists hp;split;[exact Ptr|split;lia]|].
intros a L U;rewrite Writes;[exact(Saved a L U)|].
exists(n2w 88),(w2n cache-88);change(w2n(n2w 88:word 64))with 88;unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Import Qa4.
Theorem replay_set_registry_step {F}(start en caller t:state 64 F)cache ws hi roots p args pc ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->
(forall q x,(q=account_cache_item \/ q=storage_cache_item) ->lreach replay en q x ->clock caller<=clock x ->
exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
has_word caller(strlit "cache")cache ->has_word caller(strlit "new_roots")roots ->
w2n cache+88<=w2n roots ->replay_table_pair cache roots(old_cache_words cache)caller ->
calls_here p(strlit "htab_set")args ->lreach replay en p caller ->replay_registry_interval en ws hi caller ->
QJ.entry_call caller(strlit "htab_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(r,t) ->finish_or_error r ->replay_table_pair cache roots(old_cache_words cache)t /\replay_registry_interval en ws hi t.
Proof.
intros M B Scope Low Enough Older Items Cache Roots Order Pair Here At Prior Enter Run Flow.
pose proof(path_mapped _ _ _ _ M Scope)as Me.
pose proof(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ At))as Actual.
destruct(quiet_call_finishes_as_return caller t (strlit "htab_set") args pc ls rt r (path_code _ _ (proj1 M) _ _ Actual)
ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
assert(In:List.In p(List.filter replay_setter_site(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
rewrite replay_setter_sites in In;destruct In as[<-|[<-|[<-|[]]]];destruct Here as[_ <-].
- destruct(replay_pair_set_call start caller t cache roots (old_cache_words cache)(strlit "cache")(Var Local(strlit "addr"))(Const(n2w 1))pc ls rt ret
M B Actual (or_introl eq_refl)Cache Pair
(fun key V=>storage_replay_item_key_history false en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site))Enter Run)as(New & Words).
exact(conj New(registry_after_table en caller t ws hi cache roots Low Enough Older Prior New Words)).
- destruct(replay_pair_set_call start caller t roots cache (old_cache_words cache)(strlit "new_roots")(Var Local(strlit "addr"))(Var Local(strlit "root"))pc ls rt ret
M B Actual (or_intror eq_refl)Roots (replay_pair_swap _ _ _ _ Pair)
ltac:(intros key V;pose proof(storage_replay_item_key_history true en caller cache key Me At V(fun x Site=>Items _ x(or_intror eq_refl)Site));lia)Enter Run)as(New & Words).
pose proof(replay_pair_swap _ _ _ _ New)as PairT;exact(conj PairT(registry_after_table en caller t ws hi cache roots Low Enough Older Prior PairT Words)).
- destruct(replay_pair_set_call start caller t cache roots (old_cache_words cache)(strlit "cache")(RField 1(Var Local(strlit "s2")))(Const(n2w 1))pc ls rt ret
M B Actual (or_introl eq_refl)Cache Pair
(fun key V=>account_cache_item_key_history en caller cache key Me At V(fun x Site=>Items _ x(or_introl eq_refl)Site))Enter Run)as(New & Words).
exact(conj New(registry_after_table en caller t ws hi cache roots Low Enough Older Prior New Words)).
Qed.

Theorem replay_set_registry {F}(start en:state 64 F)cache ws hi:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
88<=hi ->112<=w2n cache ->w2n ws<=w2n cache ->
replay_item_inputs en cache ->replay_pair_at_setters en cache ->
forall p args,calls_here p(strlit "htab_set")args ->
preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p(strlit "htab_set")args.
Proof.
intros M B Scope Low Enough Older Items Tables p args Here caller pc ls rt r t At Prior Enter Run Flow.
destruct(Tables p caller args At Here)as(roots & Cache & Roots & Order & Pair).
exact(proj2(replay_set_registry_step start en caller t cache ws hi roots p args pc ls rt r M B Scope Low Enough Older
(fun q x It Reach _=>Items q x It Reach) Cache Roots Order Pair Here At Prior Enter Run Flow)).
Qed.
End Qci3.

Module QboK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbU1 Qb9d Qci3 QbrA QbU2 QdR.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_tables_and_source {F}(en:state 64 F)cache roots upper hi(s:state 64 F):=
replay_table_pair cache roots(old_cache_words cache)s /\replay_registry_interval en upper hi s.
Theorem replay_table_step_from_history {F}(start en copied gate:state 64 F)cache roots upper bs row storage hi p args:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->reusable_instance_ready en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
88<=hi ->112<=w2n cache ->hi<=w2n(table_address storage) ->
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
has_word copied(strlit "cache")cache ->has_word gate(strlit "new_roots")roots ->w2n cache+88<=w2n roots ->
calls_here p(strlit "htab_set")args ->
history_site_frame after_root_table gate(replay_tables_and_source en cache roots upper hi)p(strlit "htab_set")args.
Proof.
intros M B Scope H Al Lim Row Bs Slot Fit Sw Upper Ready Width Hi Enough Floor Copy New Cache Roots Order Here
s pc ls rt ret t At (Pair & Interval) Enter Run History.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Second At)as Tail.
pose proof(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ First Tail)as All.
assert(Decl:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Lt;destruct Enter as(vs & _ & _ & Tick);cbn[set_locals dec_clock clock set_clock]in Lt;lia. }
refine(replay_set_registry_step start en s t cache upper hi roots p args pc ls rt (Some(panSem.Return ret)) M B Scope Hi Enough Upper
_ (replay_cache_local copied s cache p Cache Tail)(root_table_local gate s roots p Roots At) Order Pair Here All Interval Enter Run Logic.I).
intros q x Item Reach Old.
assert(Suffix:lreach after_root_table gate q x).
{ apply(replay_suffix_at en copied gate x q Copy New);[destruct Item as[->| ->];discriminate|destruct Item as[->| ->];discriminate|exact Reach]. }
pose proof(proj2(History q x Suffix ltac:(lia)))as Words.
destruct(replay_item_from_interval en x cache upper bs row storage hi q (path_mapped _ _ _ _ M Scope) H Al Lim Row Bs Slot Fit Sw Upper Ready Floor Item Reach Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)).
Qed.
End QboK.

Module Qb1p.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qb84 QjT QT QU Qdb QcJ Qa4 Qau6 QQ QcU QeJ Qab QeL Qaf Qan QJ QaN QqA Qb9a QbF4 QajU Qaa QN Qa9 QG Qae.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Local Definition account_output_call p:=
if invokes_name(strlit "encode_account")p
then replay_account_encoding(strlit "enc")p || replay_account_encoding(strlit "enc2")p
else true.

Local Example replay_account_calls_checked:
forallb account_output_call(Qdb.subs replay_body)=true.
Proof. vm_compute;reflexivity. Qed.

Local Lemma account_output_operand p key args:
replay_account_encoding key p=true ->calls_here p(strlit "encode_account")args ->
List.nth_error args 4=Some(Var Local key).
Proof.
destruct p;cbn[replay_account_encoding];try discriminate.
lazymatch goal with |-context[match ?ops with _=>_ end] =>
destruct ops as[|a[|b[|c[|d[|out[|extra more]]]]]] end;try discriminate.
destruct out;try discriminate;destruct v;try discriminate.
intros Check Here;cbn[calls_here]in Here;destruct Here as(_ & <-).
apply andb_true_iff in Check as(_ & Name);apply bool_decide_spec in Name;subst;reflexivity.
all:destruct out;intro Impossible;cbn in Impossible;try discriminate Impossible.
all:match goal with kind:varkind |- _=>destruct kind;discriminate Impossible end.
Qed.

Local Example account_encoder_decl:
FLOOKUP guest_table(strlit "encode_account")=Some(
[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);
(strlit "code_hash",One);(strlit "out",One)],
(function_body guestFn_encode_account,One)) /\evm_quiet_fn(strlit "encode_account")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem replay_account_encoding_interval {F}(start en s t:state 64 F) ws lo hi upper p args body ls rt r:
mapped start ->reached QG.entry_call start replay_body en ->
registered_witness_layout start en ws lo hi ->hi<=w2n upper ->
allocated_through(w2n upper)(globals en) ->
lreach replay_body en p s ->calls_here p(strlit "encode_account")args ->
QJ.entry_call s(strlit "encode_account")args body ls rt ->
replay_registry_interval en upper hi s ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
replay_registry_interval en upper hi t.
Proof.
intros Map Scope Layout Hi Alloc At Here Enter (Heap & Keep) Run Flow.
pose proof(path_code _ _ (proj1 Map) _ _ Scope)as EntryCode.
pose proof(lreach_reached _ _ _ _ At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Scope Reach)as Actual.
pose proof(path_code _ _ (proj1 Map) _ _ Actual)as Code.
pose proof(account_encoder_installed_scratch start s p args Map Actual Here)as HashBinding.
destruct(quiet_call_finishes_as_return s t(strlit "encode_account")args body ls rt r
Code(proj2 account_encoder_decl)Enter Run Flow)as(ret & ->).
assert(Mark:invokes_name(strlit "encode_account")p=true).
{ unfold invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(proj1(forallb_forall _ _)replay_account_calls_checked p(Qdb.lreach_sub _ _ _ _ At))as SiteCheck.
unfold account_output_call in SiteCheck;rewrite Mark in SiteCheck.
assert(Site:exists key,(key=strlit "enc" \/ key=strlit "enc2") /\replay_account_encoding key p=true).
{ apply orb_true_iff in SiteCheck as[First|Second];[exists(strlit "enc")|exists(strlit "enc2")];auto. }
destruct Site as(key & Key & Match).
destruct(replay_account_buffer en s(w2n upper)p key EntryCode Alloc At Key Match)as(out & Out & Low & Extent).
destruct(checked_scalar_call_argument s(strlit "encode_account")args body ls rt _ _ _
4%nat(strlit "out")(Var Local key)Code Enter(proj1 account_encoder_decl)eq_refl
(account_output_operand p key args Match Here))as(destination & -> & Eval & Bound).
change(eval s(Var Local key)=Some(ValWord out))in Out.
rewrite Out in Eval;injection Eval as <-.
destruct Layout as(_ & _ & _ & _ & HashRoom & _).
assert(Scratch:forall scratch,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch) ->
w2n scratch+32<=hi).
{ intros scratch Pointer;rewrite HashBinding in Pointer;pose proof(HashRoom scratch Pointer);lia. }
assert(Width:w2n heap_limit+134<dimword 64)by(vm_compute;reflexivity).
destruct(returning_account_encoder_frame (set_locals ls(dec_clock s))t out ret Code Bound ltac:(lia)
(fun scratch Pointer=>ltac:(pose proof(Scratch scratch Pointer);lia))Run)
as(scratch & Pointer & Globals & Words).
pose proof(Scratch scratch Pointer)as Below.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Words by(first[left;lia|right;lia]);exact(Keep a L U).
Qed.
End Qb1p.

Module QcvI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaJc Qa1D QbbO Qb1p Qb84 QqA QcJ Qap QhY Qb9a.
Local Example parents:forallb enc_parent(subs after_root_table)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma allocated_encoder_origin {F}(en caller:state 64 F)site xs:
lreach after_root_table en site caller ->calls_here site(strlit "encode_account")xs ->
exists s key a ls rt val t,
lreach after_root_table en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s /\
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt /\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:enc_args site=Some xs)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:enc_args after_root_table=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _) parents p (lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[enc_parent]in Check;unfold clear_enc in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply alloc128_spec in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply dst_key_spec.
Qed.

Theorem pair_account_encoding {F}(start en u caller t:state 64 F)cache roots protect ws lo hi p args pc ls rt ret:
mapped start ->reached QG.entry_call start(function_body guestFn_compute_state_root)en ->
registered_witness_layout start en ws lo hi ->hi<=w2n cache ->w2n cache<=w2n roots ->
lreach (function_body guestFn_compute_state_root)en after_root_table u ->
lreach after_root_table u p caller ->calls_here p(strlit "encode_account")args ->
QJ.entry_call caller(strlit "encode_account")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach after_root_table u q prior ->clock t<clock prior ->replay_table_pair cache roots protect prior) ->
replay_table_pair cache roots protect t.
Proof.
intros M Scope Layout Early Order Begin At Here Enter Run History.
pose proof(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Begin At)))as Actual.
pose proof(account_encoder_installed_scratch start caller p args M Actual Here)as Hash.
pose proof(path_code _ _ (proj1 M) _ _ Actual)as C.
destruct(allocated_encoder_origin u caller p args At Here)
as(s & key & a & als & art & val & mid & Parent & Alloc & Returns & -> & Operand).
pose proof(path_code _ _ (proj1 M) _ _(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Begin Parent))))as Cs.
pose proof Alloc as(_ & _ & _ & Time).
assert(Lt:clock t<clock s).
{ pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);
cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.QbbO.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s)) mid _ val Cs Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
set(bound:=set_var key (ValWord hp)(set_locals(locals s)mid))in *.
destruct(checked_scalar_call_argument bound _ args pc ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.QbbO.account_decl eq_refl Operand)
as(dst & -> & Ev & Dst).
change(FLOOKUP(locals s |+ (key,ValWord hp))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[injection Ev as <-|contradiction].
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & Byte2 & _).
apply(replay_pair_interval s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D]) ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold heap_ptr_at in H;change(heap_ptr_at s hp)in Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Layout as(_ & _ & _ & _ & HashRoom & _).
assert(Small:forall ptr,FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr) ->w2n ptr+32<=w2n cache).
{ intros ptr V;rewrite Hash in V;pose proof(HashRoom ptr V);lia. }
assert(Width:w2n heap_limit+134<dimword 64)by(vm_compute;reflexivity).
destruct(returning_account_encoder_frame(set_locals ls(dec_clock bound))t top ret C Dst ltac:(lia)
ltac:(intros ptr V;pose proof(Small ptr V);pose proof(w2n_lt cache);lia) Run)as(buf & Buf & Globals & Words).
split.
- exists(heap_next top(n2w 128));split.
+ unfold heap_ptr_at;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next top(n2w 128))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+ split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(first[left;lia|right;pose proof(Small buf Buf);lia]).
exact(f_equal(fun m=>m w)Mem).
Qed.
End QcvI.

Module Qci4.
Import Base Classical.
Import words.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qdv QT QU QcU Qa4 QjT QamF QlC Qdb QcP Qau6 QQ QeJ Qa8 Qab QeL Qan QJ QaN QbF4 QajU QN Qa9 Qnc Qae.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Local Lemma replay_copy_operands args:
In args(allcalls(strlit "memcpy")replay_body) ->
exists src len,args=[Var Local(strlit "enc");src;len].
Proof.
assert(Calls:allcalls(strlit "memcpy")replay_body=
[[Var Local(strlit "enc");Op asm.Add[Var Local(strlit "vbuf");Const(n2w 40)];Var Local(strlit "w")]])
by(vm_compute;reflexivity).
rewrite Calls;intros[<-|[]];do 2 eexists;reflexivity.
Qed.

Theorem replay_copy_keeps_registry {F}(en s t:state 64 F) ws hi p args body ls rt r:
mapped en ->allocated_through(w2n ws)(globals en) ->
lreach replay_body en p s ->calls_here p(strlit "memcpy")args ->
entry_call s(strlit "memcpy")args body ls rt ->
replay_registry_interval en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
replay_registry_interval en ws hi t.
Proof.
intros Map Alloc At Here Enter (Heap & Keep) Run Flow.
pose proof(path_mapped _ _ _ _ Map(lreach_reached _ _ _ _ At))as SiteMap.
destruct(quiet_call_finishes_as_return s t(strlit "memcpy")args body ls rt r
(proj1 SiteMap)ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret & ->).
destruct(replay_copy_operands args(allcalls_reach _ _ _ _ _ _ At Here))as(src & len & ->).
assert(Mark:replay_copy_encoding p=true).
{ unfold replay_copy_encoding,invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(replay_copy_buffer en s(w2n ws)p (proj1 Map)Alloc At Mark)as(base & Buffer & Low & Extent).
destruct(checked_scalar_call_argument s (strlit "memcpy")[Var Local(strlit "enc");src;len]
body ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "enc"))(proj1 SiteMap)Enter memcpy_table eq_refl eq_refl)
as(dst & -> & Addr & Destination).
change(eval s(Var Local(strlit "enc"))=Some(ValWord base))in Buffer.
rewrite Buffer in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument s (strlit "memcpy")[Var Local(strlit "enc");src;len]
_ ls rt _ _ _ 2%nat(strlit "n")len(proj1 SiteMap)Enter memcpy_table eq_refl eq_refl)
as(count & _ & _ & Length).
set(z:=set_locals ls(dec_clock s))in *.
change(mapped z)in SiteMap.
assert(Frontier:copy_frontier base+32<dimword 64).
{ unfold copy_frontier;pose proof(w2n_lt heap_limit).
assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Limit:w2n heap_limit+32<dimword 64)by(vm_compute;reflexivity).
lia. }
pose proof(completed_memcpy_length z t base count ret SiteMap Destination Length ltac:(lia) Run)as Fits.
assert(Length':has_word z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Length).
pose proof(copied_range z t base(w2n count)ret Destination Length' ltac:(lia)ltac:(lia)Run)as Outside.
pose proof(memcpy_globals z t _ (proj1 SiteMap)Run)as Globals.
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qci4.

Module QcM2.
Import Qnc QcP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaJc QaEi QcvI Q15 QdR QbbO QamF QlC Qci4 QcU Qa8 Qa4.
Local Definition invoke(f:funname)(p:prog 64):=match p with Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Local Definition allocate(p:prog 64):=match p with DecCall _ _ _ [Const n] _=>bool_decide(n=n2w 40)|_=>false end.
Local Example copy_shape:
inside_mark allocate(invoke(strlit "memcpy"))after_root_table=true /\
List.filter allocate(subs after_root_table)=[ProofBatch0064.QaEi.alloc_site].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma prior_copy_alloc {F}(en caller:state 64 F)site xs:
lreach after_root_table en site caller ->calls_here site(strlit "memcpy")xs ->
exists s a als art val mid,lreach after_root_table en ProofBatch0064.QaEi.alloc_site s /\
QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art /\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),mid) /\
caller=set_var(strlit "enc")val(set_locals(locals s)mid) /\xs=ProofBatch0064.QaEi.copy_args.
Proof.
intros Path Here.
assert(Mark:invoke(strlit "memcpy")site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(lexical_enclosing_site _ _ _ en caller site(proj1 copy_shape)Path Mark)as(q & s & M & Parent & Tail).
assert(In:List.In q(List.filter allocate(subs after_root_table)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Parent)|exact M]).
rewrite(proj2 copy_shape)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Tail)as[(-> & _)|(k & v & Edge & Route)];[discriminate(proj1 Here)|].
inversion Edge;subst;destruct(lreach_seq _ _ _ _ _ Route)as[(-> & _)|[At|(w & _ & At)]];[contradiction| |].
- destruct(lreach_plain2 _ _ _ _ _ _ At)as(-> & ->);destruct Here as[_ ->];do 6 eexists;repeat split;eassumption.
- pose proof(lreach_plain _ _ _ _ _ _ At)as ->;discriminate(proj1 Here).
Qed.
Theorem pair_copy_at_site {F}(u caller t:state 64 F)cache roots protect p args pc ls rt ret:
mapped u ->w2n cache<=w2n roots ->lreach after_root_table u p caller ->calls_here p(strlit "memcpy")args ->
QJ.entry_call caller(strlit "memcpy")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach after_root_table u q prior ->clock t<clock prior ->replay_table_pair cache roots protect prior) ->
replay_table_pair cache roots protect t.
Proof.
intros M Order At Here Enter Run History.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mc.
destruct(prior_copy_alloc u caller p args At Here)as(s & a & als & art & val & mid & Parent & Alloc & Returns & -> & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Parent))as Ms.
pose proof Alloc as(_ & _ & _ & Time).
assert(Lt:clock t<clock s)by(pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);
cbn[clock set_clock dec_clock set_var set_locals]in *;lia).
pose proof(History _ s Parent Lt)as Own.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ (proj1 Ms)Alloc ProofBatch0064.QbbO.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 40))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s))mid _ val (proj1 Ms) Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
set(bound:=set_var(strlit "enc")(ValWord hp)(set_locals(locals s)mid))in *.
destruct(checked_scalar_call_argument bound _ _ pc ls rt _ _ _ 0%nat _ _ (proj1 Mc) Enter memcpy_table eq_refl eq_refl)
as(dst & -> & Ev & Dst).
change(FLOOKUP(locals s |+ (strlit "enc",ValWord hp))(strlit "enc")=Some(ValWord dst))in Ev;rewrite FLOOKUP_UPDATE in Ev;cbn in Ev;injection Ev as <-.
destruct(checked_scalar_call_argument bound _ _ _ ls rt _ _ _ 2%nat _ _ (proj1 Mc) Enter memcpy_table eq_refl eq_refl)
as(count & _ & _ & Len).
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & Byte2 & _).
apply(replay_pair_interval s t cache roots protect Order Own ltac:(etransitivity;[exact D2|exact D]) ltac:(etransitivity;[exact Byte2|exact Byte])).
intros top H Lim Bound;unfold heap_ptr_at in H;change(heap_ptr_at s hp)in Ptr;unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
set(z:=set_locals ls(dec_clock bound))in *.
assert(Frontier:copy_frontier top+32<dimword 64).
{ unfold copy_frontier;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n heap_limit+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(completed_memcpy_length z t top count ret Mc Dst Len ltac:(lia) Run)as Fits.
assert(Length:has_word z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(copied_range z t top(w2n count)ret Dst Length ltac:(lia)ltac:(lia)Run)as Words.
pose proof(memcpy_globals z t _ (proj1 Mc)Run)as Globals.
split.
- exists(heap_next top(n2w 40));split.
+ unfold heap_ptr_at;rewrite Globals;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next top(n2w 40))));rewrite Glob,FLOOKUP_UPDATE;reflexivity.
+ split;[pose proof(Grow Lim);lia|exact Limit].
- intros w Above Below;rewrite Words by(left;lia);exact(f_equal(fun m=>m w)Mem).
Qed.
End QcM2.

Module QcvJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaJc QbrA QbU0 QqA QcJ QpG QbS QbN Qai Qap.
Import QcvI QcM2 Qa1F Qbrz Qao.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_buffer_or_trie f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["u256_to_be_min";"rlp_encode_bytes";"mpt_set";"mpt_root"]).
Local Lemma remaining_pair_cases f:remaining_pair_writer f=true ->replay_witness_reader f=true \/f=strlit "mpt_from_witness" \/f=strlit "encode_account" \/f=strlit "memcpy" \/replay_buffer_or_trie f=true.
Proof.
intros Check;pose proof Check as Family;unfold remaining_pair_writer in Family;apply Bool.andb_true_iff in Family as[Family _].
unfold replay_call_family in Family;apply existsb_exists in Family as(n & In & E);apply bool_decide_spec in E;subst f.
cbn[List.map]in In;repeat(destruct In as[<-|In];[vm_compute in Check |- *;intuition discriminate|]);contradiction.
Qed.
Theorem replay_other_pair_frames {F}(start en u:state 64 F)cache roots ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start replay en ->registered_witness_layout start en ws lo hi ->hi<=w2n cache ->
lreach replay en after_root_table u ->w2n cache+88<=w2n roots ->
forall p f args,replay_buffer_or_trie f=false ->remaining_pair_writer f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ Begin)))as Mu.
intros p f args Other Family Here;destruct(remaining_pair_cases f Family)as[Reader|[Constructor|[Encode|[MemCopy|Writer]]]].
5:congruence.
4:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(pair_copy_at_site u s t cache roots (old_cache_words cache)p args pc ls rt ret Mu ltac:(lia) Site Here Enter Run History). }
3:{ subst f;intros s pc ls rt ret t Site Own Enter Run History.
exact(pair_account_encoding start en u s t cache roots (old_cache_words cache)ws lo hi p args pc ls rt ret M En Layout Early ltac:(lia) Begin Site Here Enter Run History). }
2:{ subst f;intros s pc ls rt ret t Site Own Enter Run _.
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Begin Site)))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qa1F.reached_witness_constructor_arenas start s p args 0 M B P S Actual(N.le_0_l _)Here)as(hp & fp & sp & Ptr & Ord).
destruct Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qa1F.witness_constructor_decl)Lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(replay_pair_interval s t cache roots (old_cache_words cache)ltac:(lia) Own D Byte).
intros top Hp Cap Bound;unfold heap_ptr_at in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as <-.
destruct(returning_replay_preserves_older_words(set_locals ls(dec_clock s))t hp fp sp ret Ms Ptr Ord Run)as(Ht & Words).
split;[exact Ht|intros a Lo Hi;apply Words;[|exact Hi]].
destruct Layout as(Floor & _);change(w2n sponge_frontier)with 2701132496 in Floor;lia. }
intros s pc ls rt ret t Site Own Enter Run _.
destruct Layout as(Floor & _ & _ & Nib & _).
apply(replay_pair_witness_read start s t cache roots (old_cache_words cache)p f args pc ls rt ret M B Constants P S ltac:(lia)
ltac:(intros ptr Found;pose proof(Nib ptr Found);lia)ltac:(lia)Reader
(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Begin Site))) Here Own Enter Run).
Qed.

Theorem replay_remaining_pair_frames {F}(start en u:state 64 F)cache roots ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start replay en ->registered_witness_layout start en ws lo hi ->hi<=w2n cache ->
lreach replay en after_root_table u ->w2n cache+88<=w2n roots ->
(forall p f args,replay_buffer_or_trie f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args) ->
forall p f args,remaining_pair_writer f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args.
Proof.
intros M B Constants P S En Layout Early Begin Order Writers p f args Family Here.
destruct(replay_buffer_or_trie f)eqn:Kind;[exact(Writers p f args Kind Here)|exact(replay_other_pair_frames start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order p f args Kind Family Here)].
Qed.

Theorem initialized_replay_pair_at_site {F}(start en caller:state 64 F)cache row bs ws lo hi q:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start replay en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
truncate_row en cache row ->table_bytes row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot en bs 72(table_address row) ->registered_witness_layout start en ws lo hi ->hi<=w2n cache ->
replay_item_inputs en cache ->
(forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
replay_buffer_or_trie f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args) ->
q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->
exists roots,has_word caller(strlit "cache")cache /\has_word caller(strlit "new_roots")roots /\
w2n cache+88<=w2n roots /\replay_table_pair cache roots(old_cache_words cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Writers D1 D2 At.
destruct(initialized_replay_pair en caller cache row bs q(path_mapped _ _ _ _ M En)H Al Lim Row Size Bs Slot D1 D2 At)
as(copied & u & roots & Copy & Root & C & R & Order & Mu & Init & Tail).
pose proof(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Copy Root)as Begin.
exists roots;split;[exact(replay_cache_local copied caller cache _ C(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Root Tail))|split;[exact(root_table_local u caller roots _ R Tail)|split;[exact Order|]]].
eapply(replay_pair_history start en copied u cache roots(old_cache_words cache)M B En Copy Root C R ltac:(lia) Init Items);[|exact Tail].
exact(replay_remaining_pair_frames start en u cache roots ws lo hi M B Constants P S En Layout Early Begin Order
(fun p f args Mark Here=>Writers u roots p f args Begin R Mark Here)).
Qed.
End QcvJ.

Module Qb1q.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QbF4 Qau6 QajU Qa9 Qdv Qux QUa QGn Qa8 QcU Qan QJ Qaf Qab Qad Qae QaN QQ QT QN QU Qbn QZ QBP.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Local Definition vbuf_offset off:exp 64:=
Op asm.Add[Var Local(strlit "vbuf");Const(n2w off)].

Local Lemma vbuf_offset_eval {F}(s:state 64 F)base off:
has_word s(strlit "vbuf")base ->
eval s(vbuf_offset off)=Some(ValWord(base+n2w off)%w).
Proof.
intro Buffer;cbn[vbuf_offset eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Local Definition vbuf_rlp_destination:exp 64:=
Op asm.Add[Var Local(strlit "vbuf");Const(n2w 8);Const(n2w 32)].

Local Lemma vbuf_rlp_destination_eval {F}(s:state 64 F)base:
has_word s(strlit "vbuf")base ->
eval s vbuf_rlp_destination=Some(ValWord(base+n2w 40)%w).
Proof.
intro Buffer;cbn[vbuf_rlp_destination eval OPT_MMAP];rewrite Buffer.
change(Some(ValWord(base+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord(base+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.

Local Example replay_value_destinations:
(forall args,In args(allcalls(strlit "u256_to_be_min")replay_body) ->
exists v,args=[v;vbuf_offset 8]) /\
(forall args,In args(allcalls(strlit "rlp_encode_bytes")replay_body) ->
exists n,args=[vbuf_rlp_destination;vbuf_offset 8;n]).
Proof.
assert(Scalar:allcalls(strlit "u256_to_be_min")replay_body=[[Var Local(strlit "v");vbuf_offset 8]])by(vm_compute;reflexivity).
assert(String:allcalls(strlit "rlp_encode_bytes")replay_body=[[vbuf_rlp_destination;vbuf_offset 8;Var Local(strlit "n")]])by(vm_compute;reflexivity).
split;intros args Present.
- rewrite Scalar in Present;destruct Present as[<-|[]];eexists;reflexivity.
- rewrite String in Present;destruct Present as[<-|[]];eexists;reflexivity.
Qed.

Theorem replay_scalar_encoding_keeps_registry {F}(en s t:state 64 F) ws hi p args body ls sh ret:
mapped en ->allocated_through(w2n ws)(globals en) ->
lreach replay_body en p s ->calls_here p(strlit "u256_to_be_min")args ->
entry_call s(strlit "u256_to_be_min")args body ls sh ->
replay_registry_interval en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Alloc At Here (values & Values & Lookup & _) (Heap & Keep) Run.
pose proof(path_code _ _ (proj1 Map) _ _ (lreach_reached _ _ _ _ At))as Code.
destruct(proj1 replay_value_destinations args(allcalls_reach _ _ _ _ _ _ At Here))as(value & ->).
assert(Mark:replay_value_encoding p=true).
{ unfold replay_value_encoding;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(replay_value_buffer en s(w2n ws)p (proj1 Map)Alloc At Mark)as(base & Buffer & Low & Extent).
cbn[OPT_MMAP]in Values;rewrite(vbuf_offset_eval s base 8 Buffer)in Values.
destruct(eval s value)as[val|]in Values;[injection Values as <-|discriminate Values].
assert(Decl:FLOOKUP guest_table(strlit "u256_to_be_min")=
Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],
(function_body guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
set(dst:=(base+n2w 8)%w)in *.
assert(Destination:has_word(set_locals
(FEMPTY |+ (strlit "a",val) |+ (strlit "out",ValWord dst))(dec_clock s))(strlit "out")dst).
{ unfold has_word;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fit:w2n dst=w2n base+8).
{ unfold dst;apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia. }
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in * end.
destruct(scalar_bytes_output entry t dst ret Code Destination
ltac:(pose proof(w2n_lt heap_limit);lia) Run)as(length & Word & Bnd & Globals & Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.

Theorem replay_rlp_encoding_keeps_registry {F}(en s t:state 64 F) ws hi p args body ls sh ret:
mapped en ->allocated_through(w2n ws)(globals en) ->
lreach replay_body en p s ->calls_here p(strlit "rlp_encode_bytes")args ->
entry_call s(strlit "rlp_encode_bytes")args body ls sh ->
replay_registry_interval en ws hi s ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Alloc At Here (values & Values & Lookup & _) (Heap & Keep) Run.
pose proof(path_mapped _ _ _ _ Map (lreach_reached _ _ _ _ At))as M.
destruct(proj2 replay_value_destinations args(allcalls_reach _ _ _ _ _ _ At Here))as(n & ->).
assert(Mark:replay_value_encoding p=true).
{ unfold replay_value_encoding;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(replay_value_buffer en s(w2n ws)p (proj1 Map)Alloc At Mark)as(base & Buffer & Low & Extent).
cbn[OPT_MMAP]in Values;rewrite(vbuf_rlp_destination_eval s base Buffer),(vbuf_offset_eval s base 8 Buffer)in Values.
destruct(eval s n)as[val|]in Values;[injection Values as <-|discriminate Values].
assert(Decl:FLOOKUP guest_table(strlit "rlp_encode_bytes")=
Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(function_body guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_ && _)%bool eqn:Shape in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Tests);apply bool_decide_spec in Tests;cbn[List.map]in Tests.
destruct(rel_cons _ _ _ _ Tests)as(a & as0 & Eq & _ & Tail);injection Eq as <- <-.
destruct(rel_cons _ _ _ _ Tail)as(b & bs0 & Eq' & _ & Rest);injection Eq' as <- <-.
destruct(rel_cons _ _ _ _ Rest)as(c & cs0 & Eq'' & LengthShape & _);injection Eq'' as <- <-.
cbn[snd]in LengthShape;destruct(shaped_one val(eq_sym LengthShape))as(length & ->).
lazymatch type of Run with evaluate(_,?z)=_=>set(entry:=z)in * end.
set(dst:=(base+n2w 40)%w)in *.
assert(Destination:has_word entry(strlit "dst")dst).
{ unfold entry,has_word;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Length:has_word entry(strlit "n")length).
{ unfold entry,has_word;cbn[set_locals locals ZIP List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Fit:w2n dst=w2n base+40).
{ unfold dst;apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia. }
assert(Room:w2n heap_limit+128<dimword 64)by(vm_compute;reflexivity).
destruct(completed_bytes_output entry t dst length ret M Destination Length ltac:(lia) Run)
as(bytes & Positive & Width & Value & Globals & Outside).
split;[rewrite Globals;exact Heap|].
intros a L U;rewrite Outside by(left;lia);exact(Keep a L U).
Qed.
End Qb1q.

Module QbPu.
Import Qdv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb1q QbF4 Qcvu Qux QUa QZ.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition storage_buffer_writer f:=bool_decide(f=strlit "u256_to_be_min") ||bool_decide(f=strlit "rlp_encode_bytes").
Local Example scalar_decl:FLOOKUP guest_table(strlit "u256_to_be_min")=Some(
[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be_min,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example string_decl:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some(
[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem storage_buffer_writes_above {F}(en s t:state 64 F)base p f args pc ls rt ret:
mapped en ->lreach replay en p s ->storage_buffer_writer f=true ->calls_here p f args ->
has_word s(strlit "vbuf")base ->w2n base+96<=w2n heap_limit ->
QJ.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M At Writer Here Buf Room Enter Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Ms.
assert(Width:w2n heap_limit+168<dimword 64)by(vm_compute;reflexivity).
unfold storage_buffer_writer in Writer;apply orb_true_iff in Writer as[N|N];apply bool_decide_spec in N;subst f.
- destruct(proj1 Qb1q.replay_value_destinations args(allcalls_reach _ _ _ _ _ _ At Here))as(value & ->).
destruct(checked_scalar_call_argument s _ _ pc ls rt _ _ _ 1%nat _ _ (proj1 Ms)Enter scalar_decl eq_refl eq_refl)as(dst & -> & E & D).
rewrite(Qb1q.vbuf_offset_eval s base 8 Buf)in E;injection E as <-.
pose proof(frame_slot_offset base 8 ltac:(lia))as Fit.
destruct(scalar_bytes_output(set_locals ls(dec_clock s))t _ ret(proj1 Ms)D ltac:(lia) Run)
as(n & Val & Range & Globals & Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
- destruct(proj2 Qb1q.replay_value_destinations args(allcalls_reach _ _ _ _ _ _ At Here))as(n & ->).
destruct(checked_scalar_call_argument s _ _ pc ls rt _ _ _ 0%nat _ _ (proj1 Ms)Enter string_decl eq_refl eq_refl)as(dst & -> & E & D).
rewrite(Qb1q.vbuf_rlp_destination_eval s base Buf)in E;injection E as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 2%nat _ _ (proj1 Ms)Enter string_decl eq_refl eq_refl)as(count & _ & _ & Len).
pose proof(frame_slot_offset base 40 ltac:(lia))as Fit.
destruct(completed_bytes_output(set_locals ls(dec_clock s))t _ count ret Ms D Len ltac:(lia)Run)
as(bytes & Pos & End & Val & Globals & Words).
split;[exact Globals|intros a Bound;apply Words;left;lia].
Qed.
End QbPu.

Module Qbjz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaJc Qbhn.
 
Definition resident_tables {F} primary secondary (protect:word 64->Prop) fence(s:state 64 F):Prop:=
exists r peer,table_address r=primary /\table_address peer=secondary /\table_bytes r=20 /\table_bytes peer=20 /\
truncate_row s fence r /\truncate_row s fence peer /\apart_from(instance_segments peer)r /\
forall a,protect a ->separated_row_word fence r a /\separated_row_word fence peer a.
Definition bounded_replay_tables {F} primary secondary protect fence(s:state 64 F):=
allocated_through(w2n fence)(globals s) /\resident_tables primary secondary protect fence s.
Lemma bound_replay_tables {F} primary secondary protect fence(s:state 64 F):
heap_ptr_at s fence ->replay_table_pair primary secondary protect s ->bounded_replay_tables primary secondary protect fence s.
Proof.
intros Hp(hp & a & b & H & L & Rest);unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
split;[exists fence;exact(conj Hp(conj(N.le_refl _)L))|exists a,b;exact Rest].
Qed.
Lemma bounded_tables_owned {F} primary secondary protect fence(s:state 64 F):
bounded_replay_tables primary secondary protect fence s ->replay_table_pair primary secondary protect s.
Proof.
intros((top & H & Grow & Limit) & a & b & A & B & X & Y & R & Q & Apart & P).
exists top,a,b;split;[exact H|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[exact(cache_heap_advance _ fence top _ R Grow)|split;[exact(cache_heap_advance _ fence top _ Q Grow)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply separated_word_later;eassumption.
Qed.
Lemma resident_tables_frame {F} primary secondary protect fence(s t:state 64 F):
resident_tables primary secondary protect fence s ->memaddrs t=memaddrs s ->be t=be s ->
(forall r,truncate_row s fence r ->(table_address r=primary \/table_address r=secondary) ->
forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
resident_tables primary secondary protect fence t.
Proof.
intros(a & b & A & B & X & Y & R & Q & Apart & P) D Byte Frame.
exists a,b;split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(truncate_row_segments s t fence a R D Byte(Frame a R(or_introl A))).
- exact(truncate_row_segments s t fence b Q D Byte(Frame b Q(or_intror B))).
Qed.
Lemma bounded_older_frame {F} primary secondary protect fence(s t:state 64 F):
bounded_replay_tables primary secondary protect fence s ->allocated_through(w2n fence)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
bounded_replay_tables primary secondary protect fence t.
Proof.
intros(_ & R) H D B Keep;split;[exact H|apply(resident_tables_frame _ _ _ _ s t R D B)].
intros row Rdy Eq base size addr Seg Cell;apply Keep;exact(proj2(replay_segment_interval s fence row base size addr(proj1 Rdy)Seg Cell)).
Qed.
Lemma bounded_tables_frame {F} primary secondary protect fence(s t:state 64 F):
state_frame t=state_frame s ->bounded_replay_tables primary secondary protect fence s ->bounded_replay_tables primary secondary protect fence t.
Proof.
intros E Own;apply(bounded_older_frame _ _ _ _ s t Own).
- rewrite(f_equal (@globals 64 F)E : globals t=globals s);exact(proj1 Own).
- exact(f_equal (@memaddrs 64 F)E).
- exact(f_equal (@be 64 F)E).
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qbjz.

Module QcM3.
Import Qa9 Qae QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qay Qce Qcx Qjr QbR Qgh QgV Qan QaN QJ Qaf QN QT QcU.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import lemmas.
Import Parameters.
Import QapZ QaCE Qci4 Qau6 QbF4 Qdv Qdb Qnc QamF QcP QjT Qab QlC QQ.
Local Abbreviation replay_body:=storage_pass_loop.

Local Example pass_heap_checks:
check_marks [] replay_body=true /\writes_other_heap replay_body=true /\
excludes_site mem_init_mark after_memory_init replay_body=true /\
List.forallb(excluded_entry replay_writes_destination writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem storage_pass_heap_floor {F}(en s:state 64 F) floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached replay_body en p s ->replay_writes_destination p=true ->
allocated_through floor(globals s).
Proof.
intros Code Alloc Site Observer.
destruct pass_heap_checks as(Marks & Pure & NoInit & Table).
assert(NoReset:forall q y args,reached replay_body en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
exact(runtime_heap_floor replay_body en floor Code NoReset replay_writes_destination
Table Marks Pure Alloc p s Site Observer).
Qed.

Theorem storage_copy_above_buffer {F}(en caller t:state 64 F)(fence:word 64)p args pc ls rt ret:
mapped en ->allocated_through(w2n fence)(globals en) ->lreach storage_pass_loop en p caller ->
calls_here p(strlit "memcpy")args ->QJ.entry_call caller(strlit "memcpy")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
globals t=globals caller /\forall a,w2n a+8<=w2n fence ->memory t a=memory caller a.
Proof.
intros M H At Here Enter Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mc.
assert(Mark:replay_copy_encoding p=true)by(unfold replay_copy_encoding,invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Placed:placed_lexical_buffer caller(strlit "enc")40(w2n fence)).
{ apply(lexical_allocated_buffer storage_pass_loop en(strlit "enc")40(w2n fence)replay_copy_encoding p caller(proj1 M)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity));[|exact At|exact Mark].
intros q s Site;destruct q;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(storage_pass_heap_floor en s (w2n fence) _ (proj1 M) H(lreach_reached _ _ _ _ Site) _);vm_compute;reflexivity. }
destruct Placed as(base & Buf & Low & Extent).
assert(Args:List.nth_error args 0=Some(Var Local(strlit "enc"))).
{ pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in (allcalls(strlit "memcpy")storage_pass_loop)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]];reflexivity. }
destruct(checked_scalar_call_argument caller _ args pc ls rt _ _ _ 0%nat _ _ (proj1 Mc)Enter memcpy_table eq_refl Args)as(dst & -> & E & D).
change(has_word caller(strlit "enc")dst)in E;unfold has_word in E,Buf;rewrite Buf in E;injection E as <-.
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Seen.
let xs:=eval vm_compute in (allcalls(strlit "memcpy")storage_pass_loop)in change(List.In args xs)in Seen.
destruct Seen as[<-|[]].
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 2%nat _ _ (proj1 Mc)Enter memcpy_table eq_refl eq_refl)as(count & _ & _ & Len).
set(z:=set_locals ls(dec_clock caller))in *.
assert(Frontier:copy_frontier base+32<dimword 64).
{ unfold copy_frontier;assert(End:heapEnd+31+32<dimword 64)by(vm_compute;reflexivity).
assert(Max:w2n heap_limit+32<dimword 64)by(vm_compute;reflexivity);lia. }
pose proof(completed_memcpy_length z t base count ret Mc D Len ltac:(lia) Run)as Fits.
assert(Length:has_word z(strlit "n")(n2w(w2n count)))by(rewrite n2w_w2n;exact Len).
pose proof(copied_range z t base(w2n count)ret D Length ltac:(lia)ltac:(lia)Run)as Words.
split;[exact(memcpy_globals z t _ (proj1 Mc)Run)|intros a Bound;apply Words;left;lia].
Qed.
End QcM3.

Module Qci5.
Import Qdv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbPu QapZ Qbjz QcM3.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition storage_pass_calls f:=replay_readers f||storage_buffer_writer f||bool_decide(f=strlit "alloc")||
bool_decide(f=strlit "memcpy")||bool_decide(f=strlit "mpt_set").
Local Example checked_storage_calls:normal_region_check(normal_call_leaf storage_pass_calls)storage_pass_calls storage_pass_loop=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_tables_on_pass {F}(en u:state 64 F)cache roots protect buf:
mapped en ->lreach replay en storage_pass_loop u ->has_word u(strlit "vbuf")buf ->w2n buf+96<=w2n heap_limit ->
bounded_replay_tables cache roots protect buf u ->
(forall p args,calls_here p(strlit "mpt_set")args ->returning_site_frame storage_pass_loop u
(bounded_replay_tables cache roots protect buf)p(strlit "mpt_set")args) ->
forall q caller,lreach storage_pass_loop u q caller ->bounded_replay_tables cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Loop))as Mu.
apply(checked_returning_calls storage_pass_loop u _ storage_pass_calls checked_storage_calls);[exact(bounded_tables_frame _ _ _ _)| |exact Init].
intros p f args Family Here s pc ls rt ret t At Own Enter Run.
pose proof(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Ms.
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup;apply(bounded_tables_frame _ _ _ _ s t);
[exact(ProofBatch0063.Qan0.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(storage_buffer_writer f)eqn:Encoder.
{ assert(HereBuf:has_word s(strlit "vbuf")buf).
{ unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop u p s (proj1(proj2(proj2 ProofBatch0064.QapZ.pass_checked))) At);exact Buf. }
destruct(storage_buffer_writes_above en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G & Old).
apply(bounded_older_frame _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold storage_pass_calls in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp & H & Bound & Lim).
destruct(returning_replay_allocation s t (strlit "alloc") vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)
as((top & Ptr & Grow & Limit) & Words).
apply(bounded_older_frame _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(storage_copy_above_buffer u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G & Old).
apply(bounded_older_frame _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run).
Qed.
End Qci5.

Module QcM4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbPu QapZ QaSF Q15 QdR QbF4.
Local Definition buf_decl(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "vbuf") &&bool_decide(f=strlit "alloc")|_=>false end.
Local Example buffers_checked:inside_mark buf_decl replay_value_encoding after_root_table=true /\
List.filter buf_decl(subs after_root_table)=[storage_buf_binding] /\
List.filter replay_value_encoding(subs ProofBatch0064.QaSF.after_pass)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem storage_encoder_buffer_origin {F}(en caller:state 64 F)p:
lreach after_root_table en p caller ->replay_value_encoding p=true ->
exists s a als art val t,lreach after_root_table en storage_buf_binding s /\QJ.entry_call s(strlit "alloc")[Const(n2w 96)]a als art /\
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) /\
let loop_start:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals s)t))in
lreach after_root_table en storage_pass_loop loop_start /\lreach storage_pass_loop loop_start p caller.
Proof.
intros Site Target.
destruct(lexical_enclosing_site buf_decl replay_value_encoding after_root_table en caller p(proj1 buffers_checked)Site Target)
as(q & s & Mark & At & Path).
assert(Seen:List.In q(List.filter buf_decl(subs after_root_table)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 buffers_checked))in Seen;destruct Seen as[<-|[]].
destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q & v & Edge & From)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Pass;inversion Edge;subst.
do 6 eexists;split;[exact At|split;[eassumption|split;[eassumption|]]].
destruct(lreach_first _ _ _ _ From)as[(-> & _)|(q & st & E & Rest)];[discriminate Target|].
pose proof(lrs _ _ _ _ _ _ Pass E)as Pair;inversion E;subst.
match goal with Eq:eval _ (Const _) = Some _ |- _=>cbn[eval]in Eq;injection Eq as <- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> & _)|[Inside|(v & Done & Wrong)]];[discriminate Target| |].
- split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|exact Inside].
- assert(Absent:List.In p(List.filter replay_value_encoding(subs ProofBatch0064.QaSF.after_pass)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Wrong)|exact Target]).
rewrite(proj2(proj2 buffers_checked))in Absent;contradiction.
Qed.
End QcM4.

Module QcvK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbPu Qbjz Qci5 QapZ QaSF QcM4 QbbO QaP QbF4 QcU Qdv.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem pair_storage_encoding {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped en ->lreach replay en after_root_table u ->lreach after_root_table u p caller ->
storage_buffer_writer f=true ->calls_here p f args ->QJ.entry_call caller f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach after_root_table u q prior ->clock t<clock prior ->replay_table_pair cache roots protect prior) ->
(forall fence q args,calls_here q(strlit "mpt_set")args ->
returning_site_frame after_root_table u(bounded_replay_tables cache roots protect fence)q(strlit "mpt_set")args) ->
replay_table_pair cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Begin At)as Route.
assert(Mark:replay_value_encoding p=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Encoder. }
destruct(storage_encoder_buffer_origin u caller p At Mark)as(s & a & als & art & val & mid & Parent & Alloc & Returns & Visit & Tail).
pose proof(path_code _ _ (proj1 M) _ _(lreach_reached _ _ _ _(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_ & _ & _ & Nz).
assert(Lt:clock t<clock s).
{ pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);
pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.QbbO.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
change(heap_ptr_at s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in *.
pose proof(bound_replay_tables cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old & H & _ & Lim);unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:allocated_through(w2n hp)(globals beg)).
{ exists(heap_next hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
assert(Init:bounded_replay_tables cache roots protect hp beg)
by(exact(bounded_older_frame _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:has_word beg(strlit "vbuf")hp)by(unfold beg,has_word;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:bounded_replay_tables cache roots protect hp caller).
{ eapply(storage_tables_on_pass en beg cache roots protect hp M(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Begin Visit)Buf ltac:(lia) Init);[|exact Tail].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec;exact(Trie hp q as0 Call st b ls0 rt0 r z (ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Visit Path) Current In Exec). }
assert(Local:has_word caller(strlit "vbuf")hp)by(unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop beg p caller (proj1(proj2(proj2 ProofBatch0064.QapZ.pass_checked))) Tail);exact Buf).
destruct(storage_buffer_writes_above en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia) Enter Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & B2 & _).
apply(bounded_tables_owned _ _ _ hp).
apply(bounded_older_frame _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End QcvK.

Module QbU3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaJc QbrA QbU0 QqA QcJ QpG QbS QbN Qai Qap.
Import QcvI QcM2 Qa1F Qbrz Qao.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QcvJ QcvK Qbjz QbPu.
Theorem buffer_pair_from_trie_frames {F}(en:state 64 F)cache:
mapped en ->
(forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->calls_here p f args ->forall fence,
returning_site_frame after_root_table u(bounded_replay_tables cache roots(old_cache_words cache)fence)p f args) ->
forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
replay_buffer_or_trie f=true ->calls_here p f args ->
history_site_frame after_root_table u(replay_table_pair cache roots(old_cache_words cache))p f args.
Proof.
intros M Trie.
intros u roots p f args Begin R Family Here s pc ls rt ret t At Own Enter Run History.
assert(Cases:storage_buffer_writer f=true \/ f=strlit "mpt_set" \/ f=strlit "mpt_root").
{ unfold replay_buffer_or_trie in Family;apply existsb_exists in Family as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
repeat(destruct In as[<-|In];[vm_compute;tauto|]);contradiction. }
destruct Cases as[Encoder|Writer].
- apply(pair_storage_encoding en u s t cache roots (old_cache_words cache)p f args pc ls rt ret M
Begin At Encoder Here Enter Run History).
intros fence site operands Call;exact(Trie u roots site _ operands Begin R(or_introl eq_refl)Call fence).
- pose proof Own as(hp & a & b & Ptr & Rest).
apply(bounded_tables_owned _ _ _ hp).
exact(Trie u roots p f args Begin R Writer Here hp s pc ls rt ret t At(bound_replay_tables _ _ _ hp s Ptr Own)Enter Run).
Qed.

Theorem replay_pair_from_trie_frames {F}(start en caller:state 64 F)cache row bs ws lo hi q:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start replay en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
truncate_row en cache row ->table_bytes row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
leaf_table_slot en bs 72(table_address row) ->registered_witness_layout start en ws lo hi ->hi<=w2n cache ->
replay_item_inputs en cache ->
(forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
(f=strlit "mpt_set" \/f=strlit "mpt_root") ->calls_here p f args ->forall fence,
returning_site_frame after_root_table u(bounded_replay_tables cache roots(old_cache_words cache)fence)p f args) ->
q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->
exists roots,has_word caller(strlit "cache")cache /\has_word caller(strlit "new_roots")roots /\
w2n cache+88<=w2n roots /\replay_table_pair cache roots(old_cache_words cache)caller.
Proof.
intros M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items Trie.
apply(initialized_replay_pair_at_site start en caller cache row bs ws lo hi q M B Constants P S En H Al Lim Row Size Bs Slot Layout Early Items).
exact(buffer_pair_from_trie_frames en cache(path_mapped _ _ _ _ M En)Trie).
Qed.
End QbU3.

Module QbU4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QQ Qab QeJ Qai QeL Qan QJ QaN Qmf QqA Qb1p Qauu Qa1F Qci4 Qan0 QajU QcvB Qb1q QbU0 QbN QN Qa9 QG.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_registry_writers(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_set";"mpt_set";"mpt_root"]).

Definition replay_registry_writer_frames {F}(en:state 64 F) ws hi:Prop:=
forall p f args,replay_registry_writers f=true ->calls_here p f args ->
preserves_lexical_invocation replay_body en (replay_registry_interval en ws hi)p f args.

Local Lemma replay_registry_family f:
replay_call_family f=true ->
replay_readers f=true \/ replay_allocators f=true \/
f=strlit "mpt_from_witness" \/ f=strlit "u256_to_be_min" \/
f=strlit "rlp_encode_bytes" \/ f=strlit "memcpy" \/ f=strlit "encode_account" \/ replay_witness_reader f=true \/ replay_registry_writers f=true.
Proof.
unfold replay_call_family;intro Family.
apply existsb_exists in Family as(name & Seen & Equal);apply bool_decide_spec in Equal;subst f.
cbn[List.map]in Seen.
repeat(destruct Seen as[<-|Seen];[vm_compute;tauto|]);contradiction.
Qed.

Local Example replay_registry_encoders_quiet:
evm_quiet_fn(strlit "u256_to_be_min")=true /\evm_quiet_fn(strlit "rlp_encode_bytes")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem replay_interval_at_call {F}(start en fin:state 64 F)ws lo hi upper lower outcome p f args:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
registered_witness_layout start en ws lo hi ->hi<=w2n upper ->
allocated_through(w2n upper)(globals en) ->
optional_account_frame replay_body en (replay_registry_interval en upper hi) ->
replay_call_family f=true ->calls_here p f args ->
(replay_registry_writers f=true ->preserves_lexical_invocation replay_body en (replay_registry_interval en upper hi)p f args) ->
preserves_lexical_invocation replay_body en (replay_registry_interval en upper hi)p f args.
Proof.
intros Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Optional Family Here Writers.
pose proof(path_mapped _ _ _ _ Map Scope)as EntryMap.
destruct(replay_registry_family f Family)as[Reader|[Allocator|[Constructor|[Scalar|[Rlp|[Copy|[Account|[WitnessReader|Writer]]]]]]]].
- apply lexical_invocation_from_reached;exact(replay_reader_keeps_registry en upper hi p f args(proj1 EntryMap)Reader).
- apply lexical_invocation_from_reached;exact(replay_allocator_keeps_registry en upper hi p f args EntryMap Allocator).
- subst f;apply lexical_invocation_from_reached.
exact(replay_constructor_keeps_registry start en fin upper hi lower outcome p args
Map Base Standalone Saved Scope Whole Low Hi Here).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(quiet_call_finishes_as_return s t(strlit "u256_to_be_min")args body ls rt r
(lreach_code _ _ _ _ (proj1 EntryMap)At)(proj1 replay_registry_encoders_quiet)Enter Run Flow)as(ret & ->).
exact(replay_scalar_encoding_keeps_registry en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
destruct(quiet_call_finishes_as_return s t(strlit "rlp_encode_bytes")args body ls rt r
(lreach_code _ _ _ _ (proj1 EntryMap)At)(proj2 replay_registry_encoders_quiet)Enter Run Flow)as(ret & ->).
exact(replay_rlp_encoding_keeps_registry en s t upper hi p args body ls rt ret
EntryMap Alloc At Here Enter Own Run).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(replay_copy_keeps_registry en s t upper hi p args body ls rt r
EntryMap Alloc At Here Enter Own Run Flow).
- subst f;intros s body ls rt r t At Own Enter Run Flow.
exact(replay_account_encoding_interval start en s t ws lo hi upper p args body ls rt r
Map Scope Layout Ceiling Alloc At Here Enter Own Run Flow).
- exact(replay_witness_read_keeps_registry en upper hi p f args(proj1 EntryMap)WitnessReader Here Optional).
- exact(Writers Writer).
Qed.
Theorem replay_interval_from_writers {F}(start en fin:state 64 F)ws lo hi upper lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
registered_witness_layout start en ws lo hi ->hi<=w2n upper ->
allocated_through(w2n upper)(globals en) ->
optional_account_frame replay_body en (replay_registry_interval en upper hi) ->
replay_registry_writer_frames en upper hi ->
replay_registry_call_frames en upper hi.
Proof.
intros M B P S At Run Low Hi Layout Ceiling Alloc Opt Writers p f args Family Here.
exact(replay_interval_at_call start en fin ws lo hi upper lower outcome p f args M B P S At Run Low Hi Layout Ceiling Alloc Opt Family Here
(fun Writer=>Writers p f args Writer Here)).
Qed.

Theorem replay_registry_frames_from_writers {F}(start en fin:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,fin) ->lower<=clock fin ->88<=hi ->
registered_witness_layout start en ws lo hi ->hi<=w2n ws ->
allocated_through(w2n ws)(globals en) ->
optional_account_frame replay_body en (replay_registry_interval en ws hi) ->
replay_registry_writer_frames en ws hi ->
replay_registry_call_frames en ws hi.
Proof. exact(replay_interval_from_writers start en fin ws lo hi ws lower outcome). Qed.
End QbU4.

Module Qb9e.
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
Import QrF QEB QaA QT QU QdO Qf3 Qap QpG QbS QcJ QQ Qcb Qab Qai QaB Qaf Qan QJ Qag QaN QqA Q8y Qauu QcvB QcMZ QbU4 QajU QbN Qaa QN Qa9 QG Qa2V Qao.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation leaf_body:=(function_body guestFn_ws_account_leaf).
Import QbUZ.
Theorem replay_optional_account_frame_on_return {F}(start en final:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->
registered_witness_layout start en ws lo hi ->hi<=w2n ws ->
allocated_through(w2n ws)(globals en) ->
optional_account_frame replay_body en (replay_registry_interval en ws hi).
Proof.
intros M B Constants P S At Run Low (Sponge & _ & _ & Nibble & _) Hi Alloc.
exact(scoped_optional_account_frame_on_return false start en final ws hi lower outcome M B Constants P S At Run Low Sponge Nibble Hi Alloc).
Qed.

Theorem replay_registry_frames_at_initialized_entry {F}(start en final:state 64 F)ws lo hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start replay_body en ->
evaluate(replay_body,en)=(outcome,final) ->lower<=clock final ->88<=hi ->
registered_witness_layout start en ws lo hi ->hi<=w2n ws ->
allocated_through(w2n ws)(globals en) ->
replay_registry_writer_frames en ws hi ->replay_registry_call_frames en ws hi.
Proof.
intros Map Base Constants Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc Writers.
exact(replay_registry_frames_from_writers start en final ws lo hi lower outcome
Map Base Standalone Saved Scope Whole Low Hi Layout Ceiling Alloc
(replay_optional_account_frame_on_return start en final ws lo hi lower outcome
Map Base Constants Standalone Saved Scope Whole Low Layout Ceiling Alloc)Writers).
Qed.
End Qb9e.

Module QbF5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QT QCt QQ Qab Qai Qag Qaf Qan QJ QeX Qmf QqA Qa1F QcMV QajU QbN QN QVl Qa9 QG Qad Qae Qa98.

Open Scope N_scope.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Opaque evaluate guest_table.

Import QbUY QcMW Qa8g Qaii Qap.

Import panProps.
Import SourceSemantics.
Import Qa6O Qb9e QbU4 QpG QbS Qak Qav Qfb Qdk QaN.

Definition replay_entry_writers {F}(start:state 64 F):Prop:=
forall en,reached QG.entry_call start replay_body en ->
exists ws hp lo hi,
w2n sponge_frontier<=lo /\w2n sponge_frontier+16<=hi /\
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\w2n ws+8<=w2n hp /\hi<=w2n ws /\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\
registered_witness_layout start en ws lo hi /\replay_registry_writer_frames en ws hi.

Theorem replay_registry_from_writers {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
replay_entry_writers start ->replay_path_registry start.
Proof.
intros M B Constants Pr Sv Registry.
intros en At;destruct(Registry en At)as(ws & hp & lo & hi & Floor & Room & Heap & Limit & Fit & Hi & Ws & Layout & Frames).
exists ws,hp,lo,hi;split;[exact Floor|split;[lia|split;[exact Heap|split;[exact Limit|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
destruct(evaluate(replay_body,en))as[res fin]eqn:Run.
assert(Small:88<=hi)by(change(w2n sponge_frontier)with 2701132496 in Room;lia).
assert(Alloc:allocated_through(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
exact(replay_registry_frames_at_initialized_entry start en fin ws lo hi 0 res M B
Constants Pr Sv At Run(N.le_0_l _)Small Layout Hi
Alloc Frames).
Qed.
End QbF5.

Module QbU5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbU3 Qci3 Qbjz QbF5 QbU4 QqA QbS QpG QbN Qai Qap Qmf QbrA.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition trie_writer f:=f=strlit "mpt_set" \/ f=strlit "mpt_root".
Definition replay_trie_table_frames {F}(en:state 64 F)cache:Prop:=
forall u roots p f args,lreach replay en after_root_table u ->has_word u(strlit "new_roots")roots ->
trie_writer f ->calls_here p f args ->forall fence,
returning_site_frame after_root_table u(bounded_replay_tables cache roots(old_cache_words cache)fence)p f args.
Definition replay_source_tables {F}(en:state 64 F)cache:Prop:=
exists bs row,truncate_row en cache row /\table_bytes row=20 /\FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
leaf_table_slot en bs 72(table_address row) /\replay_item_inputs en cache.
Theorem replay_registry_from_trie_frames {F}(start en:state 64 F)ws cache lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start replay en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
hi<=w2n ws ->w2n ws<=w2n cache ->registered_witness_layout start en ws lo hi ->replay_source_tables en cache ->
replay_trie_table_frames en cache ->
(forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args) ->
replay_registry_writer_frames en ws hi.
Proof.
intros M B Constants P S En H Al Lim Hi Older Layout(bs & row & Row & Size & Bs & Slot & Items) Tables Trie.
assert(Setters:replay_pair_at_setters en cache).
{ intros p caller args At Here;eapply(replay_pair_from_trie_frames start en caller cache row bs ws lo hi p M B Constants P S En H Al Lim
Row Size Bs Slot Layout ltac:(lia) Items Tables);[| |exact At];intros ->;discriminate(proj1 Here). }
intros p f args Family Here.
unfold replay_registry_writers in Family;apply existsb_exists in Family as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[|apply Trie;[left;reflexivity|exact Here]|apply Trie;[right;reflexivity|exact Here]].
pose proof(proj1 Layout)as Floor;change(w2n sponge_frontier)with 2701132496 in Floor.
exact(replay_set_registry start en cache ws hi M B En ltac:(lia) ltac:(lia) Older Items Setters p args Here).
Qed.
End QbU5.

Module QdcN.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qbjx Q15 Qau6 QdR Qdv Qmp Qcj QaQF QbR QQ Qlw QbP.
Import QcU.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation mark:=ProofBatch0064.Qbjx.block_root_allocation.
Local Definition inside_root (p:prog 64):=match p with
|Call _ f [Var Local k;Var Local arg] |DecCall _ _ f [Var Local k;Var Local arg] _=>
bool_decide(f=strlit "mpt_root") && bool_decide(k=strlit "mpt") && bool_decide(arg=strlit "root")|_=>false end.
Definition storage_root_allocation:=Eval vm_compute in List.hd Skip(List.filter mark(subs replay)).
Local Definition following:=match storage_root_allocation with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Local Definition call_root:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Example allocation_scan:inside_mark mark inside_root replay=true /\List.filter mark(subs replay)=[storage_root_allocation] /\allcalls(strlit "mpt_root")following=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem checked_storage_digest_allocation {F}(origin:prog 64)(en caller:state 64 F)p:
inside_mark mark inside_root origin=true ->List.filter mark(subs origin)=[storage_root_allocation] ->
mapped en ->lreach origin en p caller ->calls_here p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->
exists before upper,lreach origin en storage_root_allocation before /\clock caller<clock before /\heap_ptr_at before upper /\
has_word caller(strlit "root")upper /\heap_ptr_at caller(heap_next upper(n2w 32)) /\
memory caller=memory before /\memaddrs caller=memaddrs before /\be caller=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n heap_limit ->w2n upper+32<=w2n(heap_next upper(n2w 32))) /\w2n(heap_next upper(n2w 32))<=w2n heap_limit.
Proof.
intros Check Marks M At Here.
assert(Mark:inside_root p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(lexical_enclosing_site mark inside_root origin en caller p Check At Mark)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter mark(subs origin)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq call_root following))before p caller)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(-> & _)|(pc & al & ar & value & last & Allocation & Run & _ & Tail)];[discriminate(proj1 Here)|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[Direct|(mid & _ & After)]];[contradiction Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ After Here)as Bad;rewrite(proj2(proj2 allocation_scan))in Bad;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(-> & ->)|(q & u & E & _)];[|inversion E].
pose proof(lreach_code _ _ _ _ (proj1 M)Visit)as Code.
destruct(checked_scalar_call_argument before _ _ pc al ar _ _ _ 0%nat _ _ Code Allocation ProofBatch0064.QaQF.alloc_decl eq_refl eq_refl)
as(bytes & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord bytes))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals al(dec_clock before))last _ value Code Narg Run)
as(upper & Hp & Grow & Lim & -> & Mem & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Earlier:clock last<clock before).
{ destruct Allocation as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_locals dec_clock set_clock]in *;lia. }
exists before,upper;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[reflexivity|split;[|split;[exact Mem|split;[exact D|split;[exact Byte|split;[|exact(conj Grow Lim)]]]]]]]]].
- unfold heap_ptr_at;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(heap_next upper(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intros k Diff;change(FLOOKUP(globals last)k=FLOOKUP(globals before)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.


Theorem storage_digest_after_tables {F}(en caller:state 64 F)p:
mapped en ->lreach after_root_table en p caller ->calls_here p(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")] ->
exists before upper,lreach after_root_table en storage_root_allocation before /\clock caller<clock before /\heap_ptr_at before upper /\
has_word caller(strlit "root")upper /\heap_ptr_at caller(heap_next upper(n2w 32)) /\
memory caller=memory before /\memaddrs caller=memaddrs before /\be caller=be before /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals caller)k=FLOOKUP(globals before)k) /\
(w2n upper<=w2n heap_limit ->w2n upper+32<=w2n(heap_next upper(n2w 32))) /\w2n(heap_next upper(n2w 32))<=w2n heap_limit.
Proof. exact(checked_storage_digest_allocation after_root_table en caller p eq_refl eq_refl). Qed.
End QdcN.

Module Qci6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qat Qae Qad Qef QaX QaH QcE QcS QY Qar QaJc Qam.
Open Scope N_scope.
Lemma same_table_order_from_header {F}(s t:state 64 F)hp top r old:
reusable_instance_ready s hp r ->reusable_instance_ready t top old ->
(forall off,off=48 \/off=80 ->memory s(table_address r+n2w off)%w=memory t(table_address old+n2w off)%w) ->table_address r=table_address old ->
w2n(array_order(table_arrays_at r))+(array_capacity(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Bound & p & next & live & slots & Lay & Header & _)
(_ & _ & _ & _ & _ & _ & _ & OldBound & p' & next' & live' & slots' & OldLay & OldHeader & _) Mem Same.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(OldHeader 80 _ ltac:(right;right;left;reflexivity)))as OldCap.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Lay))))))))))as End.
pose proof(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2(proj2 OldLay))))))))))as OldEnd.
destruct End as(_ & Cur);destruct OldEnd as(_ & Prior).
unfold gas_cell in Cap,OldCap,Cur,Prior;rewrite (Mem 48(or_introl eq_refl)),Prior in Cur;injection Cur as Ord.
rewrite (Mem 80(or_intror eq_refl)),OldCap in Cap;injection Cap as Eq.
rewrite !N.mod_small in Eq by(pose proof(w2n_lt hp);pose proof(w2n_lt top);lia).
rewrite <-Eq;rewrite <-Ord;exact OldBound.
Qed.
Lemma same_table_order_end {F}(s t:state 64 F)hp top r old:
reusable_instance_ready s hp r ->reusable_instance_ready t top old ->
memory s=memory t ->table_address r=table_address old ->
w2n(array_order(table_arrays_at r))+(array_capacity(table_arrays_at r)+1)*8<=w2n top.
Proof.
intros R Old Mem Addr;apply(same_table_order_from_header s t hp top r old R Old);[intros;now rewrite Mem,Addr|exact Addr].
Qed.
Theorem matching_row_before_heap {F}(s t:state 64 F)hp top r old:
reusable_instance_ready s hp r ->reusable_instance_ready t top old ->
(forall off,off=48 \/off=80 ->memory s(table_address r+n2w off)%w=memory t(table_address old+n2w off)%w) ->
table_address r=table_address old ->reusable_instance_ready s top r.
Proof.
intros R Old Words Same;pose proof(same_table_order_from_header s t hp top r old R Old Words Same)as Bound.
destruct R as(Base & Width & Stride & Half & Ak & An & Ao & End & Rows);repeat first[assumption|split].
Qed.
Theorem matching_table_segments_below {F}(s t:state 64 F) hp top r old b n a:
reusable_instance_ready s hp r ->reusable_instance_ready t top old ->memory s=memory t ->
table_address r=table_address old ->instance_segments r b n ->contained_word b n a ->w2n a+8<=w2n top.
Proof.
intros Row Old Mem Same Seg Cell. pose proof(same_table_order_end s t hp top r old Row Old Mem Same)as Bound.
destruct Row as(Base & Width & Stride & Half & Ak & An & Ao & End & Rows).
assert(Ready:reusable_instance_ready s top r)by(repeat first[assumption|split]).
exact(proj2(replay_segment_interval s top r b n a Ready Seg Cell)).
Qed.
End Qci6.

Module QdcO.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qat Qae Qad Qef QaX QaH QcE QcS QY Qar QaJc Qam.
Open Scope N_scope.
Import Qci6 Qauh Qb0.
Lemma pair_before_output {F}(s t:state 64 F)cache roots protect dst hp row b n a:
replay_table_pair cache roots protect s ->heap_ptr_at s dst ->memory t=memory s ->
reusable_instance_ready t hp row ->(table_address row=cache \/table_address row=roots) ->
instance_segments row b n ->contained_word b n a ->w2n a+8<=w2n dst.
Proof.
intros(top & primary & secondary & H & _ & Prim & Sec & _ & _ & P & S & _) Hp Mem Row [Addr|Addr] Seg Cell;
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
- exact(matching_table_segments_below t s hp dst row primary b n a Row(proj1 P)Mem(eq_trans Addr(eq_sym Prim))Seg Cell).
- exact(matching_table_segments_below t s hp dst row secondary b n a Row(proj1 S)Mem(eq_trans Addr(eq_sym Sec))Seg Cell).
Qed.

Lemma pair_after_output {F}(s:state 64 F)cache roots (dst:word 64) hp row b n a:
w2n dst+32<=w2n cache ->w2n cache<=w2n roots ->reusable_instance_ready s hp row ->
(table_address row=cache \/table_address row=roots) ->
instance_segments row b n ->contained_word b n a ->w2n dst+32<=w2n a.
Proof.
intros Out Ord Row Addr Seg Cell;destruct(replay_segment_interval s hp row b n a Row Seg Cell)as(Low & _).
destruct Addr as[E|E];rewrite E in Low;lia.
Qed.
End QdcO.

Module QcvL.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qbjx Q15 Qau6 QdR Qdv Qmp Qcj QaQF QbR QQ Qlw QbP.
Import QcU.
Import QdcN QdcO Qauh Qauv QaX.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Example replay_digest_decl:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem replay_root_table_destination {F}(en gate caller:state 64 F)cache roots external protect cut p args body ls rt:
mapped en ->has_word en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->
lreach replay en after_root_table gate ->lreach after_root_table gate p caller ->calls_here p(strlit "mpt_root")args ->
QJ.entry_call caller(strlit "mpt_root")args body ls rt ->cut<=clock caller ->
(forall q prior,lreach after_root_table gate q prior ->cut<clock prior ->replay_table_pair cache roots protect prior) ->
exists dst,body=function_body guestFn_mpt_root /\has_word(set_locals ls(dec_clock caller))(strlit "out")dst /\
w2n dst+32<=dimword 64 /\
forall fence row b n a,reusable_instance_ready caller fence row ->(table_address row=cache \/table_address row=roots) ->
instance_segments row b n ->contained_word b n a ->
w2n a+8<=w2n dst \/w2n dst+32<=w2n a.
Proof.
intros M External ExtGap Order Begin At Here Enter Cut History.
pose proof(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Begin At)as Full.
pose proof(lreach_code _ _ _ _ (proj1 M)Full)as Code.
pose proof(allcalls_reach _ _ _ _ _ _ Full Here)as Shape.
change(In args [[Var Local(strlit "mpt");Var Local(strlit "root")];[Var Local(strlit "state_mpt");Var Local(strlit "out")]])in Shape.
destruct Shape as[<-|[<-|[]]].
- destruct(storage_digest_after_tables gate caller p(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Begin))At Here)
as(before & upper & Path & Time & H & Out & Hp & Mem & D & Byte & Globals & Grow & Limit).
pose proof(History _ _ Path ltac:(lia))as Tables.
pose proof Tables as(top & r & peer & Old & Cap & _);unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
destruct(checked_scalar_call_argument caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)
as(w & -> & Eval & Word);change(has_word caller(strlit "root")w)in Eval;unfold has_word in Eval,Out;rewrite Out in Eval;injection Eval as <-.
exists upper;split;[reflexivity|split;[exact Word|split;[specialize(Grow Cap);pose proof(w2n_lt(heap_next upper(n2w 32)));lia|]]].
intros fence row b n a Row Addr Seg Cell;left;exact(pair_before_output before caller cache roots protect upper fence row b n a Tables H Mem Row Addr Seg Cell).
- assert(Out:has_word caller(strlit "out")external).
{ unfold has_word;rewrite(lreach_lkeep (strlit "out")replay en p caller ltac:(vm_compute;reflexivity)Full);exact External. }
destruct(checked_scalar_call_argument caller _ _ body ls rt _ _ _ 1%nat _ _ Code Enter replay_digest_decl eq_refl eq_refl)
as(w & -> & Eval & Word);change(has_word caller(strlit "out")w)in Eval;unfold has_word in Eval,Out;rewrite Out in Eval;injection Eval as <-.
exists external;split;[reflexivity|split;[exact Word|split;[pose proof(w2n_lt cache);lia|]]].
intros fence row b n a Row Addr Seg Cell;right;exact(pair_after_output caller cache roots external fence row b n a ExtGap Order Row Addr Seg Cell).
Qed.
End QcvL.

Module QbF6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qauh Qb0 Qbhn Qad Qae Qar QaN.
Open Scope N_scope.
Import QcvL QT Qa9 Qan QbrA Qauv Qavz Qaf QJ QQ QU QaX Qam QaH.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qavz QajA QaoD Qdv Qaa Qauv.
Import QaD.
Local Example no_table_constructor:
allcalls(strlit "htab_copy")after_root_table=[] /\allcalls(strlit "htab_new")after_root_table=[].
Proof. vm_compute;split;reflexivity. Qed.
Lemma replay_suffix_excludes_constructors {F}(gate prior:state 64 F)q:
lreach after_root_table gate q prior ->q<>replay /\q<>after_cache_copy.
Proof.
intros P;split;intros ->.
- pose proof(allcalls_reach _ _ _ _ _ _ P (conj eq_refl eq_refl:calls_here replay(strlit "htab_copy")_))as Bad.
rewrite(proj1 no_table_constructor)in Bad;exact Bad.
- pose proof(allcalls_reach _ _ _ _ _ _ P (conj eq_refl eq_refl:calls_here after_cache_copy(strlit "htab_new")_))as Bad.
rewrite(proj2 no_table_constructor)in Bad;exact Bad.
Qed.
Import Qavz.
End QbF6.

Module QcM5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbU1.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Lemma allocator_edge_interval {F}(en caller last:state 64 F)upper hi k sh f args tail:
mapped en ->reached replay en(DecCall k sh f args tail)caller ->replay_allocators f=true ->
lchild(DecCall k sh f args tail)caller tail last ->
replay_registry_interval en upper hi caller ->replay_registry_interval en upper hi last.
Proof.
intros M At Name Edge Prior;inversion Edge;subst.
match goal with Run:evaluate(_,_)=(Some(panSem.Return _),?z), Enter:QJ.entry_call _ _ _ _ _ _ |- _ =>
exact(replay_allocator_keeps_registry en upper hi _ f args M Name caller _ _ _ _ z At Prior Enter Run Logic.I) end.
Qed.
Theorem replay_suffix_interval {F}(en copied gate:state 64 F)cache hi:
mapped en ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
replay_registry_interval en cache hi gate.
Proof.
intros M H Lim Copy New.
assert(Init:replay_registry_interval en cache hi en)by(split;[exists cache;exact(conj H(conj(N.le_refl _)Lim))|intros;reflexivity]).
assert(First:replay_registry_interval en cache hi copied).
{ exact(allocator_edge_interval en en copied cache hi _ _ _ _ _ M(reached_root _ _)eq_refl Copy Init). }
exact(allocator_edge_interval en copied gate cache hi _ _ _ _ _ M
(lreach_reached _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Copy))eq_refl New First).
Qed.
End QcM5.

Module QboL.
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
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfY QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc QbA Qf0 Qai QbN QG.

Import Qgc QfE QbY.
Import Qaa QjC Qj9 Qka QhE QcO Qcf QcE QcS Qad.
Import QjE Qg4 Qib Qac.
Import QcF Qfp QhO QaN.
Import Qg3 Qe7 QeN.
Import alignment.
Import Qkb Qg2 QdS.
Import QjQ.
Import Qke Qeb Qgf.

Import QiK QjN.

Import Qkg Qkh.
Import QakD.
Import Qt1.
Import Qam.
Definition packet_room (base:word 64) bytes (a:word 64):=exists out:word 64,w2n base<=w2n out+80 /\w2n out+96<=w2n base+bytes /\cells(saved_arena_packet out(n2w 0)(n2w 0))a.
Lemma setter_packet_frame {F}(s t:state 64 F) tab keys nodes ord pos size stride cap next heap key value ret base bytes:
mapped s ->heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->2<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
((root_known_empty s tab /\node_header s tab(n2w 0)next cap stride /\w2n next<=cap /\w2n pos<cap /\
insertion_table_layout s tab keys nodes ord pos size stride cap) \/
(table_key_width size /\ready_routed_table s tab keys nodes ord size stride cap pos next /\
0<w2n next /\w2n next<=cap+1 /\(w2n next<=cap ->w2n pos<cap))) ->
88<=w2n base ->w2n base+bytes<=w2n heap ->table_outside_segment base bytes tab keys nodes ord cap stride ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall a,packet_room base bytes a ->memory t a=memory s a.
Proof.
intros M Ptr Floor Limit Min T K V Cases Base Fits (HT & KS & NS & OS) Run a Own.
destruct Own as(out & Low & End & Cell).
refine(separated_setter_keeps_cell s t out(n2w 0)(n2w 0)heap ret M Ptr ltac:(lia) Limit _ Run a Cell).
exists tab,keys,nodes,ord,pos,size,stride,cap,next,(Word value);split;[exact T|split;[exact V|split;[exact Floor|split;[exact Min|split]]]].
- destruct HT;[right|left];lia.
- split.
+ intros c Includes;destruct Includes as[->| ->];unfold outside_array;
rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);unfold segment_apart in KS,NS,OS;repeat split;lia.
+ destruct Cases as[E|R];[left;exact E|right;exists key;auto].
Qed.

Lemma two_word_packet (base hp:word 64)a:
88<=w2n base ->w2n base+16<=w2n hp ->(a=base \/a=(base+n2w 8)%w) ->packet_room base 16 a.
Proof.
intros Low Bound Cell;pose proof(w2n_lt hp)as Top.
exists(n2w(w2n base-80));assert(E:w2n(n2w(w2n base-80):word 64)=w2n base-80)by(rewrite w2n_n2w,N.mod_small by lia;reflexivity).
split;[rewrite E;lia|split;[rewrite E;lia|]].
destruct Cell as[->| ->];[left|right];apply w2n_11;rewrite !frame_slot_offset,E;lia.
Qed.
End QboL.

Module QaJd.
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
Import QlK QNV QMZ QNN Qey QbH Qjq.
Import Q4t QIQ Qam Qe7 QOq.
Import QQS Qbi QLB.
Import Q7d.
Import Q7v Q6M.
Import QboL.
Theorem reusable_set_packet {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->packet_room base bytes cell ->w2n base+bytes<=w2n hp ->table_outside_segment base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r) ->contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run base bytes cell LowBase Len Top Apart Own.
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
assert(Floor:w2n tab+88<=w2n hp)by(change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia).
assert(MinCap:2<=cap)by(change(1<=array_half a)in Min;unfold cap,array_capacity;lia).
assert(Rdy:ready_routed_table s tab(array_keys a)(array_nodes a)(array_order a)size(Qar.table_stride r)cap pos frontier)by(split;[exact(conj Lay Head)|exists root,live,tag;auto]).
assert(Bounds:0<w2n frontier /\w2n frontier<=cap+1 /\(w2n frontier<=cap ->w2n pos<cap))by(repeat split;lia).
exact(setter_packet_frame s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier hp key value ret base bytes M Heap Floor Limit MinCap T K V (or_intror(conj Width(conj Rdy Bounds))) LowBase Top Apart Run cell Len).
+ refine(public_routed_pool_frame s t r pos frontier live tag i rest root (Word value) key ret Low An Pos _ M T V K Width Run base bytes cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.

Definition table_cell_away hp row w:Prop:=
exists base bytes,88<=w2n base /\w2n base+bytes<=w2n(hp:word 64) /\
table_outside_segment base bytes (table_address row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(array_capacity(table_arrays_at row))(Qar.table_stride row) /\
contained_word base bytes w /\packet_room base bytes w.
Theorem set_preserves_away_cell {F}(s t:state 64 F)hp row key value ret w:
reusable_instance_ready s hp row ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
table_cell_away hp row w ->memory t w=memory s w.
Proof.
intros R H L M T K V Run(b & n & Low & End & Apart & Cell & Packet).
exact(reusable_set_packet s t hp row key value ret R H L M T K V Run b n w Low Packet End Apart Cell).
Qed.
Import QsA.
End QaJd.

Module QdcP.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import QbuT QlK Qb0 Qjd QsA Qam QaX QaH Qar QaN Qg2.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qbhn.
Import QboL QaJd.
Lemma grow_preserves_away_cell {F}(t:state 64 F)hp stop row nodes ord w:
reusable_instance_ready t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->
table_cell_away hp row w ->table_cell_away stop(relocated_row row hp nodes ord)w.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((_ & NR & _) & _ & KN & _) & _)
Grow (base & bytes & Low & Top & (Header & _) & Own).
exists base,bytes;split;[exact Low|split;[lia|split;[|exact Own]]].
unfold table_outside_segment;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold segment_apart;repeat split;left;lia.
Qed.
Theorem cache_set_packet_words {F}(s t:state 64 F)hp row key value ret:
truncate_row s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n key+table_bytes row+7<=w2n(table_address row) ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop r,table_address r=table_address row /\table_bytes r=table_bytes row /\
heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\truncate_row t stop r /\
forall w,table_cell_away hp row w ->memory t w=memory s w /\table_cell_away stop r w.
Proof.
intros Row H Al Lim Older M T K V Run.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(setter_keeps_frontier (w2n hp)s t _ M Alloc Run Logic.I)as(top & Ptr & Grow).
destruct(public_set_older_key s t hp row key (Word value)ret Row H Al Lim Older M T K V Run)as[Same|(ns & ord & stop & P & A & New)].
- exists top,row;split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact(cache_heap_advance t hp top row Same(proj1 Grow))|]]]]].
intros w Sep;split;[exact(set_preserves_away_cell s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
destruct Sep as(b & n & Low & End & Apart & Own);exists b,n;split;[exact Low|split;[lia|exact(conj Apart Own)]].
- unfold heap_ptr_at in P;rewrite Ptr in P;injection P as <-.
exists top,(relocated_row row hp ns ord);split;[reflexivity|split;[reflexivity|split;[exact Ptr|split;[exact Grow|split;[exact New|]]]]].
intros w Sep;split;[exact(set_preserves_away_cell s t hp row key value ret w(proj1 Row)H Lim M T K V Run Sep)|].
exact(grow_preserves_away_cell t hp top row ns ord w (proj1 New)(proj1 Grow)Sep).
Qed.
End QdcP.

Module Qb9f.
Import Base Classical.
Import words.
Import panSem.
Import QaIy Qaii Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QaWt QaHb QakJ QN QT Qaf.
Import Ast.
Import QsA Qar QaH Qg2 QhY QU QaN QQ QJ ProtectedGlobal Qah QaW Qae.
Import QaJb QdcP QaJd Qb0 Qbmi.
Theorem cache_update_with_graph {F}(s t:state 64 F)h hp out root sec live kinds row key value ret region:
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
truncate_row s hp row ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n key+table_bytes row+7<=w2n(table_address row) ->
mapped s ->has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists next newrow,heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\table_address newrow=table_address row /\
table_bytes newrow=table_bytes row /\truncate_row t next newrow /\witness_path_graph_at t h next out root sec live kinds /\
witness_paths t(w2n next)region live kinds /\
forall a,replay_trie_cells t h next root sec live kinds a ->table_cell_away next newrow a.
Proof.
intros Graph Paths Row Al Lim Fit M T K V Apart Run.
pose proof Graph as(H & _ & _ & _ & _ & _ & Blocks & _).
destruct(cache_set_packet_words s t hp row key value ret Row H Al Lim Fit M T K V Run)as(next & r & A & Z & Ptr & Grow & New & Kept).
set(writes:=fun a=>~replay_trie_cells s h hp root sec live kinds a).
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Not;destruct(classic(replay_trie_cells s h hp root sec live kinds a))as[In|Off];[exact(proj1(Kept a(Apart a In)))|contradiction]. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch"))
by(exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds _ _ writes Graph Ptr(proj1 Grow) Hash Run Change Nodes Head Slices)as End.
exists next,r;split;[exact Ptr|split;[exact Grow|split;[exact A|split;[exact Z|split;[exact New|split;[exact End|split]]]]]].
- exact(frame_path_region s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;enough(Old:replay_trie_cells s h hp root sec live kinds a)by(exact(proj2(Kept a(Apart a Old)))).
destruct In as[Node|[Handle|(n & keyp & len & Member & Kind & P & L & Cell)]];[left;exact Node|right;left;exact Handle|right;right].
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;eapply(Nodes _);[|exact Hit];exists n;split;[exact Member|].
pose proof(proj1 Blocks n Member)as Room;destruct Kind as[Kind|Kind];rewrite Kind in Room|-*;cbn[trie_block_bytes]in Room|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists n,keyp,len;rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto.
Qed.
End Qb9f.

Module QbjA.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH Qar QaJd QaD Qam Qad QboL QaJb QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr.
Open Scope N_scope.
Lemma table_before_region {F}(s:state 64 F)fence row b size:
reusable_instance_ready s fence row ->w2n fence<=w2n b ->
table_outside_segment b size (table_address row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))
(array_order(table_arrays_at row))(array_capacity(table_arrays_at row))(Qar.table_stride row).
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _) Bound.
unfold table_outside_segment,segment_apart;repeat split;right;lia.
Qed.
Theorem fresh_trie_cells_away {F}(s t:state 64 F)fence row h hp out root sec live kinds:
reusable_instance_ready s fence row ->88<=w2n fence ->w2n fence<=w2n h ->aligned 3 hp ->
witness_path_graph_at t h hp out root sec live kinds ->
(forall n,live n ->w2n fence<=w2n n) ->path_cells_above t(w2n fence)live kinds ->
forall a,replay_trie_cells t h hp root sec live kinds a ->table_cell_away hp row a.
Proof.
intros R Low Handle Al Graph Nodes Paths a Cell.
pose proof Graph as(_ & _ & End & _ & _ & _ & Blocks & _ & _ & _ & _ & Stored & _).
assert(Head:cells(trie_handle h root sec)a ->table_cell_away hp row a).
{ intros At;exists h,16;split;[lia|split;[exact End|split;[exact(table_before_region s fence row h 16 R Handle)|split]]].
- destruct At as[->| ->];unfold contained_word;[lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- apply(two_word_packet h hp a ltac:(lia) End);exact At. }
assert(Interior:forall n,live n ->w2n fence<=w2n a ->w2n a+8<=w2n hp ->table_cell_away hp row a).
{ intros n In B E;pose proof(Nodes n In);pose proof(proj1 Blocks n In);pose proof(trie_minimum_block(kinds n)).
exists fence,(w2n hp-w2n fence);assert(C:contained_word fence (w2n hp-w2n fence)a)by(unfold contained_word;lia).
split;[exact Low|split;[lia|split;[apply(table_before_region s fence row);[exact R|lia]|split;[exact C|]]]].
eapply(segment_packet _ _ _ hp Low);[lia|lia|exact C]. }
destruct Cell as[(n & In & Start & Finish)|[H|Path]];[apply(Interior n In);pose proof(Nodes n In);pose proof(proj1 Blocks n In);lia|exact(Head H)|].
destruct Path as(n & k & l & In & K & Key & Len & C).
apply(Interior n In (Paths n In K k l Key Len a C)).
destruct(Stored n In K)as(key & len & E & Fld & Slice & _).
rewrite Key in E;injection E as <-;rewrite Len in Fld;injection Fld as <-.
destruct Slice as[->|[Fit _]];[destruct C as(i & Bound & _);change(i<0)in Bound;lia|].
pose proof(nibble_cells_below k l _ a Fit(w2n_lt hp)C)as Bound.
destruct C as(i & _ & ->);unfold byte_align in *;rewrite w2n_align in *.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(k+n2w i)%w/8*8+8<=w2n hp);change(w2n(k+n2w i)%w/8*8<w2n hp)in Bound;lia.
Qed.
End QbjA.

Module QdcQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QqA Qbhc QaFt QG QJ Qaf QT QN QU QQ QcJ Qap Qax Qae Qad QaN Qab.

Open Scope N_scope.

Import QbUX Qbmh QbUW Qaii QtF QarZ Qln QHf QIk Qa0q Qawe Qs4.
Import Qa9Z Qb85 Qu6.
Theorem decoder_pool_above_entry {F}(start owner en t:state 64 F) ws lo hi hash ret (fence:word 64):
heap_ptr_at en fence ->mapped en ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->registered_witness_layout start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->has_word en(strlit "db")db) ->
has_word en(strlit "root_hash")hash ->guest_arenas en ->allocated_through(w2n ws)(globals en) ->
memaddrs en=memaddrs owner ->be en=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory en a=memory owner a) ->
evaluate(function_body guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return ret),t) ->
exists top kinds live root,ret=ValWord root /\dv_pool t top live kinds /\live_child live root /\
separated_graph_paths t(w2n top)live kinds /\
w2n fence<=w2n top /\(forall n,live n ->w2n fence<=w2n n) /\path_cells_above t(w2n fence)live kinds.
Proof.
intros Fence M Low Room (Sponge & _ & _ & _ & HashRoom & db & rows & count & Cell & Extent & Registry) Range Db Hash
(hp & fp & sp & Arena & Order) Alloc Dom Byte Keep Run.
pose proof(proj1 Arena)as H;destruct Alloc as(top & Top & Fit & Cap);rewrite H in Top;injection Top as <-.
unfold heap_ptr_at in Fence;rewrite H in Fence;injection Fence as <-.
assert(Credit:allocated_through(w2n ws)(globals en))by(exists hp;auto).
destruct(decoded_witness_root_paths en t hp fp sp db hash rows count lo hi ret M Arena Order (Registry en Credit Dom Byte Keep)
ltac:(lia) ltac:(lia) (Db db Cell) Hash Run)as(bound & kinds & live & root & Result & Final & Forest & Sep & In & Extras & Paths & CA).
destruct Final as(last & Hlast & Bd & Limit).
destruct(public_decoder_heap_floor en t hp fp sp ret M Arena Order Run)as(other & Ho & Up & _).
unfold heap_ptr_at in Ho;rewrite Hlast in Ho;injection Ho as <-.
exists last,kinds,live,root;split;[exact Result|split;[|split;[exact In|split;[exact(paths_floor_up t _ _ live kinds Bd Paths)|]]]].
- apply(decoded_root_dv_pool t hp bound last lo hi kinds live Forest Sep Extras Hlast Bd Up Limit Low ltac:(lia) ltac:(lia)).
exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
- split;[exact Up|split;[|exact CA]].
intros node Member;destruct(Sep node Member)as[Bad|Above];[destruct(kinds node);cbn[trie_block_bytes]in Bad;lia|lia].
Qed.
End QdcQ.

Module QdcR.
Import Base.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QqA Qbhc QaFt QG QJ Qaf QT QN QU QQ QcJ Qap Qax Qae Qad QaN Qab.

Open Scope N_scope.

Import QbUX Qbmh QbUW Qaii QtF QarZ Qln QHf QIk Qa0q Qawe Qs4.
Import Qa9Z Qb85 Qu6.
Import extra.
Import QcMT QcMU QEG Qat QaL Qaa Qac Qao.
Local Opaque evaluate guest_table.
Import QdcQ QciW Qma.
Theorem registered_handle_above_entry {F}(start owner s t:state 64 F)ws lo hi hash sec ret (fence:word 64):
heap_ptr_at s fence ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_mpt_from_witness)s ->
has_word s(strlit "secured")sec ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->
registered_witness_layout start owner ws lo hi ->hi<=w2n ws ->
(forall db,memory owner ws=panSem.Word db ->has_word s(strlit "db")db) ->has_word s(strlit "root_hash")hash ->
guest_arenas s ->allocated_through(w2n ws)(globals s) ->memaddrs s=memaddrs owner ->be s=be owner ->
(forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory owner a) ->
evaluate(function_body guestFn_mpt_from_witness,s)=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
witness_path_graph_at t h(heap_next h(n2w 16))out root sec live kinds /\separated_graph_paths t(w2n h)live kinds /\w2n fence<=w2n h /\(forall n,live n ->w2n fence<=w2n n) /\path_cells_above t(w2n fence)live kinds.
Proof.
intros Fence M B At Sec Low Room Registry Range Db Hash Arenas Alloc Dom Byte Keep E.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Run & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ (reached_root _ s) E) as(vs2 & pc2 & ls2 & rt2 & val2 & z2 & last2 & A2 & L2 & First & R2 & Second & _).
rewrite Args in A2;injection A2 as <-;rewrite Look in L2;injection L2 as <- <- <-;rewrite Run in R2;injection R2 as <- <-.
assert(Fn:FLOOKUP guest_table(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(function_body guestFn_decode_witness_to_mpt,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look) as ->.
assert(Operands:forall db hash,has_word s(strlit "db")db ->has_word s(strlit "root_hash")hash ->
has_word (set_locals ls(dec_clock s))(strlit "db")db /\
has_word (set_locals ls(dec_clock s))(strlit "root_hash")hash).
{ intros key row KeyArg HashArg.
cbn[OPT_MMAP eval]in Args;rewrite KeyArg,HashArg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as LocalShape _.
unfold has_word;cbn[set_locals locals];rewrite <-LocalShape,!FLOOKUP_FUPDATE_LIST;auto. }
pose proof Registry as Info;destruct Info as(_ & _ & _ & _ & _ & db & rows & count & Cell & _).
destruct(Operands db hash (Db db Cell) Hash)as(DbEn & HashEn).
assert(Param:forall x,memory owner ws=panSem.Word x ->has_word(set_locals ls(dec_clock s))(strlit "db")x).
{ intros x Hx;rewrite Cell in Hx;injection Hx as <-;exact DbEn. }
destruct(decoder_pool_above_entry start owner (set_locals ls(dec_clock s)) z ws lo hi hash val fence Fence
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At First)) Low Room Registry Range Param HashEn Arenas Alloc Dom Byte Keep Run)
as(h & kinds & live & root & -> & Pool & Child & Paths & Up & Nodes & Keys).
lazymatch type of Tail with evaluate(_,?en)=_=>set(caller:=en) in * end.
pose proof(reached_trans _ _ _ _ _ _ At Second)as CallerAt.
pose proof(path_code _ _ (proj1 M) _ _ CallerAt) as Cc.
destruct(ProofBatch0064.QciW.tail_result_frame _ _ _ _ _ Tail) as(body & pars & shape & end_ & Enter & Make & Same).
assert(New:reached QG.entry_call start body(set_locals pars(dec_clock caller))) by(eapply reached_child;[exact CallerAt|apply called_run with(rt:=shape);exact Enter]).
destruct Enter as(us & A & L & _);cbn [OPT_MMAP eval] in A;unfold caller in A;cbn [set_var set_locals locals] in A;rewrite !FLOOKUP_UPDATE,Sec in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cc,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Make with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "root_node")root) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(S:has_word entry(strlit "secured")sec) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(trie_allocation_workspace start entry (function_body guestFn_mpt_new) M B eq_refl New)as(out & Installed & HashOut & base & Hbase & Work & Limit).
assert(H:heap_ptr_at entry h)by(exact(proj1 Pool)).
unfold heap_ptr_at in H;rewrite H in Hbase;injection Hbase as <-.
assert(Small:key_workspace_end out<=w2n fence).
{ destruct Registry as(Sp & _ & _ & _ & HashRoom & _);destruct Alloc as(top & Pt & Floor & _);unfold heap_ptr_at in Fence;rewrite Fence in Pt;injection Pt as <-;unfold key_workspace_end;pose proof(HashRoom out Installed);lia. }
assert(Above:forall n,live n ->key_workspace_end out<=w2n n)by(intros n N';pose proof(Nodes n N');lia).
pose proof(cells_above_lower z _ _ live kinds Small Keys)as Cells.
destruct(publish_decoded_paths_before_handle entry end_ h out root sec ret live kinds (path_mapped _ _ _ _ M New) H Limit HashOut Work
N S Pool Child Above Paths Cells Make)as(Value & Graph & PathsBelow).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Installed|]].
destruct(mpt_new_publishes_root entry end_ h root sec ret Cc H Limit N S Make)as((_ & _ & _ & _ & KeepOld) & _).
assert(After:path_cells_above end_ (w2n fence)live kinds).
{ exact(old_cells_survive entry end_ h _ live kinds kinds Keys (proj1(proj2 Pool))(fun a Fit=>KeepOld a ltac:(left;lia))(fun _ _=>eq_refl)). }
change(witness_path_graph_at(state_frame last)h(heap_next h(n2w 16))out root sec live kinds /\separated_graph_paths(state_frame last)(w2n h)live kinds /\w2n fence<=w2n h /\(forall n,live n ->w2n fence<=w2n n) /\path_cells_above(state_frame last)(w2n fence)live kinds);rewrite Same;exact(conj Graph(conj PathsBelow(conj Up(conj Nodes After)))).
Qed.
End QdcR.

Module QboM.
Import QHf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QiC QT QCt Qay Qap QHL Qa4 QcJ QcH QQ QeJ QaFt Qab Qai Qdy QgZ QeL Qbhc QfE Qan QJ Qbt QaN Qbrz QqA Qcvv QajU QbN Qaa QN QtF QG Qiu Qad Qao Qax Qae.

Open Scope N_scope.

Local Abbreviation replay := (function_body guestFn_compute_state_root).
Local Abbreviation make_handle := (function_body guestFn_mpt_from_witness).
Import Qa1F QciW Qaii.
Import QIk.
Import QdcR QOK.
Theorem reached_replay_constructor_frontier {F}(start en caller last:state 64 F)
site args body ls rt ret ws hp lo hi lower (fence:word 64):
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->replay_registry_interval en ws hi caller ->heap_ptr_at caller fence ->
reached replay en site caller ->lower<=clock caller ->
calls_here site(strlit "mpt_from_witness")args ->
QJ.entry_call caller(strlit "mpt_from_witness")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
exists h out root live kinds,ret=ValWord h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
witness_path_graph_at last h(heap_next h(n2w 16))out root(n2w 1)live kinds /\separated_graph_paths last(w2n h)live kinds /\w2n fence<=w2n h /\(forall n,live n ->w2n fence<=w2n n) /\path_cells_above last(w2n fence)live kinds.
Proof.
intros Map Base Standalone Saved Visit Floor Room Heap Limit Fit Hi Ws Layout Interval Fence At Low Here Enter Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Men.
pose proof Layout as Info;destruct Info as(Sp & _ & _ & _ & HashRoom & db & arr & count & Cell & Extent & Protected).
destruct(state_root_replay_entry_operands en caller site args body ls rt hp ws db
Men Heap Limit Ws Cell Fit At Here Enter)as(-> & Entered & DB & Sec & hash & Hash).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Caller.
destruct(ProofBatch0064.Qa1F.reached_witness_constructor_arenas start caller site args lower Map Base Standalone Saved Caller Low Here)
as(top & fp & sp & Pointers & Arena).
assert(Alloc:allocated_through(w2n ws)(globals en))by(exists hp;split;[exact Heap|lia]).
destruct Interval as(Live & Keep).
destruct Live as(actual & H & Range).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in H.
rewrite(proj1 Pointers)in H;injection H as <-.
set(z:=set_locals ls(dec_clock caller))in *.
assert(Live:allocated_through(w2n ws)(globals z))by(exists top;exact(conj(proj1 Pointers)Range)).
pose proof(path_mapped _ _ _ _ Men At)as Mc.
assert(Domain:memaddrs z=memaddrs en)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Men))).
assert(Endian:be z=be en)by exact(reached_byte_order _ _ _ _ At).
refine(registered_handle_above_entry start en z last ws lo hi hash (n2w 1) ret fence Fence Map Base
(reached_trans _ _ _ _ _ _ Visit Entered) Sec Floor Room Layout Hi _ Hash (ex_intro _ top(ex_intro _ fp(ex_intro _ sp(conj Pointers Arena)))) Live Domain Endian Keep Run).
intros key Eq;rewrite Cell in Eq;injection Eq as <-;exact DB.
Qed.
End QboM.

Module QcvM.
Import QtF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbjA QboM Qa1F Qbrz QqA QbF5 Qap QcJ QbN Qai QaHb QakJ QHf Qaii QaJb QaJd QaJc Qbhn Qao.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem constructor_separates_replay_tables {F}(start en s t:state 64 F)(fence:word 64) site args pc ls rt ret ws hp lo hi:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->replay_registry_interval en ws hi s ->
heap_ptr_at s fence ->reached replay en site s ->calls_here site(strlit "mpt_from_witness")args ->
QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out root live kinds,ret=ValWord h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
witness_path_graph_at t h(heap_next h(n2w 16))out root(n2w 1)live kinds /\
witness_paths t(w2n(heap_next h(n2w 16)))(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
(forall n,live n ->w2n fence<=w2n n) /\
forall row,truncate_row s fence row ->truncate_row t(heap_next h(n2w 16))row /\
forall a,replay_trie_cells t h(heap_next h(n2w 16))root(n2w 1)live kinds a ->table_cell_away(heap_next h(n2w 16))row a.
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
Ptr At Here Enter Run.
destruct(reached_replay_constructor_frontier start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)
as(h & out & root & live & kinds & Value & Hash & Graph & Paths & Rise & Nodes & Slice).
exists h,out,root,live,kinds;split;[exact Value|split;[exact Hash|split;[exact Graph|]]].
pose proof(reached_trans _ _ _ _ _ _ Outer At)as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qa1F.reached_witness_constructor_arenas start s site args 0 M B P S Actual(N.le_0_l _)Here)as(old & fp & sp & Arena & Ord).
unfold heap_ptr_at in Ptr;rewrite(proj1 Arena)in Ptr;injection Ptr as <-.
destruct Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qa1F.witness_constructor_decl)Lookup)as ->.
destruct(returning_replay_preserves_older_words(set_locals ls(dec_clock s))t old fp sp ret Ms Arena Ord Run)as((top & End & Up & Limit) & Equal).
pose proof Graph as(Gp & _ & Hroom & _ & _ & _ & _ & _ & _ & _ & _ & _ & Above).
unfold heap_ptr_at in Gp;rewrite Gp in End;injection End as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split.
- exact(protect_decoded_region t (heap_next h(n2w 16)) h(key_workspace_end out)(w2n h+16)live kinds ltac:(lia)Paths Above).
- split;[exact Nodes|]. intros row Row.
assert(Old:truncate_row t old row).
{ apply(truncate_row_segments s t old row Row D Byte).
intros base bytes addr Seg Cell;destruct(reusable_table_contents_segments s old _ _ _ _ (proj2(proj2(proj2(proj1 Row))))(proj1(proj1 Row))(proj1(proj2(proj2(proj1 Row)))) base bytes Seg)as(Low & Len & Extent).
apply Equal;unfold contained_word in Cell;lia. }
split;[exact(cache_heap_advance _ old _ _ Old Up)|].
destruct(proj1 Interval)as(bound & Ph & Raised & _);rewrite(proj1 Arena)in Ph;injection Ph as <-.
apply(fresh_trie_cells_away t t old row h (heap_next h(n2w 16))out root(n2w 1)live kinds(proj1 Old)
ltac:(change(w2n sponge_frontier)with 2701132496 in Space;lia) Rise(aligned_align _ _) Graph Nodes Slice).
Qed.
End QcvM.

Module QaY7.
Import QtF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbjA QboM Qa1F Qbrz QqA QbF5 Qap QcJ QbN Qai QaHb QakJ QHf Qaii QaJb QaJd QaJc Qbhn Qao.
Import QcvM.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition owned_cache_graph {F}(s:state 64 F)cache h out sec region:Prop:=
exists hp row root live kinds,table_address row=cache /\table_bytes row=20 /\truncate_row s hp row /\
witness_path_graph_at s h hp out root sec live kinds /\witness_paths s(w2n hp)region live kinds /\
forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a.
Theorem constructor_opens_cache_graph {F}(start en s t:state 64 F)cache roots protect site args pc ls rt ret ws hp lo hi:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->replay_registry_interval en ws hi s ->
replay_table_pair cache roots protect s ->reached replay en site s ->calls_here site(strlit "mpt_from_witness")args ->
QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out,ret=ValWord h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
owned_cache_graph t cache h out(n2w 1)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
(fence & row & peer & Ptr & Bound & A & _ & Z & _ & Row & _) At Here Enter Run.
destruct(constructor_separates_replay_tables start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)
as(h & out & root & live & kinds & Value & Hash & Graph & Paths & _ & Rows).
destruct(Rows row Row)as(New & Away).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(heap_next h(n2w 16)),row,root,live,kinds;exact(conj A(conj Z(conj New(conj Graph(conj Paths Away))))).
Qed.
End QaY7.

Module Qa8i.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb9f QaY7 QaJb QaJd Qbmi Qbhn QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr QtF.
Import Classical.
Import Qs4.
Local Opaque evaluate.
Lemma same_graph_cells {F}(s t:state 64 F)h hp top root sec live kinds:
trie_blocks(w2n hp)live kinds ->
(forall a,cells(witness_memory h hp kinds live)a ->memory t a=memory s a) ->
forall a,replay_trie_cells t h top root sec live kinds a ->replay_trie_cells s h hp root sec live kinds a.
Proof.
intros Blocks Same a[N|[Hdr|(n & key & len & In & K & P & L & C)]];[left;exact N|right;left;exact Hdr|right;right].
assert(Fields:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Same;exists n;split;[exact In|];pose proof(proj1 Blocks n In)as Bound.
destruct K as[E|E];rewrite E in Bound|-*;cbn[trie_block_bytes]in Bound|-*;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Fields 32(or_introl eq_refl))in P;rewrite(Fields 40(or_intror eq_refl))in L;exists n,key,len;auto.
Qed.
Lemma away_cell_later hp next row a:w2n(hp:word 64)<=w2n(next:word 64) ->
table_cell_away hp row a ->table_cell_away next row a.
Proof. intros Rise(b & n & Low & End & Rest);exists b,n;split;[exact Low|split;[lia|exact Rest]]. Qed.
Theorem joint_replay_frame {F}(s t:state 64 F)cache h hp next out root sec row live kinds region p res:
table_address row=cache ->table_bytes row=20 ->truncate_row s hp row ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a) ->
heap_ptr_at t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(res,t) ->
(forall b n a,instance_segments row b n ->contained_word b n a ->memory t a=memory s a) ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->memory t a=memory s a) ->
owned_cache_graph t cache h out sec region.
Proof.
intros A Size Row G Paths Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
set(writes:=fun a=>~replay_trie_cells s h hp root sec live kinds a).
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Not;destruct(classic(replay_trie_cells s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_ & _ & _ & _ & _ & _ & Blocks & _).
exists next,row,root,live,kinds;split;[exact A|split;[exact Size|split;[exact(replay_cache_segment_frame s t hp row next Row Grow D Byte Tables)|split;[exact End|split]]]].
- exact(frame_path_region s t h hp next out root sec live kinds region writes Blocks Paths Change Nodes End).
- intros a In;apply(away_cell_later hp next row a Grow),Apart.
exact(same_graph_cells s t h hp next root sec live kinds Blocks (fun a N=>Words a(or_introl N)) a In).
Qed.
End Qa8i.

Module QbPv.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa8i QaY7 QaJb QaJd QaJc Qcvx Qci1 QbUZ Qbdu QqA Qa2V QpG QbS QbN Qai Qap QcJ QcX QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr QtF Qcvy QhY QaW Qah ProtectedGlobal.
Lemma graph_word_range {F}(s:state 64 F)h hp out root sec live kinds a:
witness_path_graph_at s h hp out root sec live kinds ->aligned 3 hp ->replay_trie_cells s h hp root sec live kinds a ->
key_workspace_end out<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(_ & _ & Room & Low & High & _ & Blocks & _ & _ & _ & _ & Stored & Above) Al [(n & In & L & R)|[Hdr|(n & key & len & In & K & P & L & Cell)]].
- specialize(High n In);pose proof(proj1 Blocks n In);lia.
- destruct Hdr as[->| ->];[lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split;[exact(Above n In K key len P L a Cell)|].
destruct(Stored n In K)as(k & l & P' & L' & Sl & _);rewrite P in P';injection P' as <-;rewrite L in L';injection L' as <-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i & Bound & _);change(i<0)in Bound;lia|].
pose proof(nibble_cells_below key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i & _ & ->);unfold byte_align in *;rewrite w2n_align in *.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia.
Qed.
Theorem optional_joint_cache_graph {F}(start s t:state 64 F)cache h out sec region ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start optional_account_body s ->w2n sponge_frontier<=w2n cache ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
owned_cache_graph s cache h out sec region ->evaluate(optional_account_body,s)=(Some(panSem.Return ret),t) ->
owned_cache_graph t cache h out sec region.
Proof.
intros M B Constants P S At Floor Scratch(hp & row & root & live & kinds & Addr & Size & Row & G & Paths & Apart) Run.
destruct(optional_entry_heap start s M B At)as(old & Ptr & _ & Lim & Al).
pose proof(proj1 G)as H;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(key_workspace_end out)).
assert(Sp:w2n sponge_frontier<=lo)by(unfold lo,key_workspace_end;lia).
assert(Nib:forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(optional_scratch_order start s M B At out (proj1(proj2 G)) p Found);pose proof(Scratch p Found);unfold lo,key_workspace_end;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_ & _ & Room & Low & _);unfold lo;lia).
destruct(scoped_optional_account_frame_on_return true start s t hp lo 0 (Some(panSem.Return ret))
M B Constants P S At Run (N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))
as((top & Last & Grow & _) & Words).
eapply(joint_replay_frame s t cache h hp top out root sec row live kinds region optional_account_body _ Addr Size Row G Paths Apart Last Grow);
[exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(optional_account_body,s)(path_code _ _ (proj1 M) _ _ At)eq_refl _ _ Run)|exact Run| |].
- intros b n a Seg Cell;destruct(replay_segment_interval s hp row b n a(proj1 Row)Seg Cell);apply Words;unfold lo;try rewrite <-Addr;lia.
- intros a In;destruct(graph_word_range s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End QbPv.

Module QbbR.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb9f Qa8i QbPv QaY7 QaJb QaJd Qbmi Qbhn QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr QtF Qq4 QhL QgZ Qdv.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Lemma owned_cache_graph_frame {F}(s t:state 64 F)cache h out sec region:
state_frame t=state_frame s ->owned_cache_graph s cache h out sec region ->owned_cache_graph t cache h out sec region.
Proof.
intros Frame(hp & row & root & live & kinds & A & Z & Row & G & Paths & P).
exists hp,row,root,live,kinds;split;[exact A|split;[exact Z|split;[exact(truncate_row_frame s t hp row Frame Row)|]]].
change(witness_path_graph_at(state_frame t)h hp out root sec live kinds /\witness_paths(state_frame t)(w2n hp)region live kinds /\
forall a,replay_trie_cells(state_frame t)h hp root sec live kinds a ->table_cell_away hp row a).
rewrite Frame;exact(conj G(conj Paths P)).
Qed.
Theorem account_cache_joint_update {F}(start en caller t:state 64 F)cache h out sec region pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en account_table_site caller ->has_word caller(strlit "cache")cache ->replay_item_inputs en cache ->
owned_cache_graph caller cache h out sec region ->
QJ.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->owned_cache_graph t cache h out sec region.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct ProofBatch0064.QaoQ.cache_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller account_table_site M B eq_refl Site)as(top & Ptr & _ & Lim & Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in *.
destruct(checked_scalar_call_argument caller _ args pc ls rt _ _ _ 0%nat _ _ (proj1 Ms)Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(tab & -> & E & T).
change(has_word caller(strlit "cache")tab)in E;unfold has_word in E,Tab;rewrite Tab in E;injection E as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 1%nat _ _ (proj1 Ms)Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(key & _ & Ev & K).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ (proj1 Ms)Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(value & _ & _ & V).
pose proof(account_cache_item_key en caller cache key(path_mapped _ _ _ _ M Outer)At Ev(fun x Site=>Items _ x(or_introl eq_refl)Site))as Fit.
set(z:=set_locals ls(dec_clock caller))in *.
destruct(owned_cache_graph_frame caller z cache h out sec region eq_refl Prior)as(hp & row & root & live & kinds & A & Sz & R & G & Paths & Apart).
pose proof(proj1 G)as H;change(heap_ptr_at caller hp)in H;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(cache_update_with_graph z t h hp out root sec live kinds row key value ret region G Paths R Al Lim ltac:(rewrite Sz,A;exact Fit)
Ms ltac:(rewrite A;exact T) K V Apart Run)as(next & r & Ht & Grow & Addr & Size & New & Graph & Zone & Sep).
exists next,r,root,live,kinds;split;[congruence|split;[congruence|exact(conj New(conj Graph(conj Zone Sep)))]].
Qed.
End QbbR.

Module QbPw.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaDL QdR Qdv QbQ.
Local Definition reset_index:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition account_cache_loop:=match account_tail with Seq _ (Seq loop _)=>loop|_=>Skip end.
Local Definition after_cache_loop:=match account_tail with Seq _ (Seq _ later)=>later|_=>Skip end.
Local Example tail_shape:account_tail=Seq reset_index(Seq account_cache_loop after_cache_loop) /\
List.filter ProofBatch0064.QaoQ.cache_write(subs after_cache_loop)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem account_cache_loop_origin {F}(en caller:state 64 F):
lreach account_tail en account_table_site caller ->
exists u,state_frame u=state_frame en /\lreach account_tail en account_cache_loop u /\lreach account_cache_loop u account_table_site caller.
Proof.
intros Path;rewrite(proj1 tail_shape)in Path|-*.
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad & _)|[Bad|(u & Assign & Inside)]];[discriminate Bad| |].
{ pose proof(lreach_first _ _ _ _ Bad)as[(E & _)|(child & st & Edge & Tail)];[discriminate E|inversion Edge]. }
destruct(lreach_seq _ _ _ _ _ Inside)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- exists u;split;[destruct(assignment_state _ _ _ _ Assign)as(w & _ & ->);reflexivity|split;[|exact Loop]].
eapply lrs;[eapply lrs;[apply lr0|exact(l_seqr _ _ _ _ Assign)]|apply l_seql].
- assert(In:List.In account_table_site(List.filter ProofBatch0064.QaoQ.cache_write(subs after_cache_loop)))
by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Tail)|reflexivity]).
rewrite(proj2 tail_shape)in In;contradiction.
Qed.
End QbPw.

Module QdcS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qf3 QbbR QbPv QaY7 QbPw QaDL Qa1D Qa8f QaoQ Qdv QbQ Qer QpG QbS QbN Qai Qap QcJ Qa2V Qbdu Qao QdO QdR.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition leaf(p:prog 64):=match p with Skip|Assign Local _ _=>true|_=>account_alloc p||ProofBatch0064.QaoQ.cache_write p end.
Local Definition bound f:=replay_readers f||bool_decide(f=strlit "ws_get_account_optional").
Local Example loop_check:normal_region_check leaf bound account_cache_loop=true /\
List.filter ProofBatch0064.QaoQ.cache_write(subs account_cache_loop)=[account_table_site] /\
forallb(fun p=>negb(leaf p)||match p with While _ _=>false|_=>forallb(fun x=>negb(ProofBatch0064.QaoQ.cache_write x))(List.tl(subs p))end)(subs account_cache_loop)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem joint_cache_before_set {F}(start en u caller:state 64 F)cache h out sec region:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start replay en ->lreach replay en account_cache_loop u ->has_word u(strlit "cache")cache ->
w2n sponge_frontier<=w2n cache ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
replay_item_inputs en cache ->owned_cache_graph u cache h out sec region ->
(forall p,account_alloc p=true ->normal_region_phrase account_cache_loop u(fun s=>owned_cache_graph s cache h out sec region)p) ->
lreach account_cache_loop u account_table_site caller ->owned_cache_graph caller cache h out sec region.
Proof.
intros M B Constants P S En Loop Cache Floor Nib Items Init Block Site.
set(Own:=fun s:state 64 F=>owned_cache_graph s cache h out sec region).
assert(Same:forall s t,state_frame t=state_frame s ->Own s ->Own t)by(intros;apply(owned_cache_graph_frame s t);assumption).
assert(Atom:forall p,leaf p=true ->normal_region_phrase account_cache_loop u Own p).
{ intros p Mark;destruct(account_alloc p)eqn:Alloc;[exact(Block p Alloc)|].
intros s t At Prior Run;destruct(ProofBatch0064.QaoQ.cache_write p)eqn:Write.
- assert(In:List.In p(List.filter ProofBatch0064.QaoQ.cache_write(subs account_cache_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Write]).
rewrite(proj1(proj2 loop_check))in In;destruct In as[<-|[]].
destruct(call_none _ _ _ _ Run)as(pc & ls & rt & ret & last & Enter & Body & ->).
assert(C:has_word s(strlit "cache")cache)by(unfold has_word;rewrite(lreach_lkeep (strlit "cache") account_cache_loop u account_table_site s ltac:(vm_compute;reflexivity)At);exact Cache).
apply(Same last);[reflexivity|exact(account_cache_joint_update start en s last cache h out sec region pc ls rt ret M B En
(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Loop At) C Items Prior Enter Body)].
- destruct p;cbn[leaf]in Mark;try solve[rewrite Alloc,Write in Mark;discriminate];try discriminate.
+ rewrite evaluate_eqn in Run;injection Run as <-;exact Prior.
+ destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);apply(Same s);[reflexivity|exact Prior]. }
assert(Bind:forall key sh f args tail (s t:state 64 F),bound f=true ->lreach account_cache_loop u(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail t ->Own s ->Own t).
{ intros key sh f args tail s t Name At Edge Prior;inversion Edge;subst.
pose proof(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Loop At)as Route.
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ Route))as Actual.
pose proof(path_code _ _ (proj1 M) _ _ Actual)as C.
match goal with E:QJ.entry_call s f args ?pc ?ls ?rt |- _=>pose proof(entry_reached _ _ _ _ _ _ _ _ _ Actual(conj eq_refl eq_refl)E)as Visit;destruct E as(vs & _ & Lookup & _)end.
unfold bound in Name;apply orb_true_iff in Name as[Read|Name].
- rewrite C in Lookup;match goal with R:evaluate(?p,set_locals ?ls(dec_clock s))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qan0.replay_readers_sound f Read vs p ls _ Lookup (set_locals ls(dec_clock s))z _ C R)as Eq end.
apply(Same s);[exact Eq|exact Prior].
- apply bool_decide_spec in Name;subst f;pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qbdu.storage_frame_decls)Lookup)as ->.
match goal with R:evaluate(_,?st)=(Some(panSem.Return ?ret),?z) |- _=>apply(Same z);[reflexivity|exact(optional_joint_cache_graph start st z cache h out sec region ret M B Constants P S Visit Floor Nib (Same s st eq_refl Prior) R)]end. }
destruct(normal_region_at_site account_cache_loop u Own leaf bound Same Atom Bind account_table_site caller(proj1 loop_check)Init Site)
as[(_ & Done)|(p & s & Leaf & Reach & Prior & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & t & Edge & Route)];[exact Prior|].
pose proof(proj1(forallb_forall _ _)(proj2(proj2 loop_check))p(lreach_sub _ _ _ _ Reach))as Clear.
cbn beta in Clear;rewrite Leaf in Clear;cbn[negb orb]in Clear.
pose proof(lreach_sub _ _ _ _ Route)as In;exfalso;destruct Edge;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In account_table_site xs)end;
try solve[cbn[subs List.tl];exact In|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in In;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear account_table_site Incl)as Bad;discriminate Bad.
Qed.
End QdcS.

Module Qb1r.
Import Base Classical.
Import words.
Import panSem.
Import QaIy Qaii Qats QaG Qma QQr QOK QHf QIk QaDJ Qat Qs4 QZ Qad Qu6 QtF.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import QaWt QaHb QakJ QN QT Qaf.
Import Ast.
Import QsA Qar QaH Qg2 QhY QU QaN QQ QJ ProtectedGlobal Qah QaW Qae.
Import QaJb QaJd.
Theorem cache_set_graph_from_packets {F}(s t:state 64 F)h hp out root sec live kinds row key value ret:
witness_path_graph_at s h hp out root sec live kinds ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
mapped s ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp row ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->account_loop_graph t h out sec.
Proof.
intros Graph Paths M Lim Ready T KeyArg V Apart Run.
pose proof(proj1 Graph)as Hp;pose proof Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact Hp|lia]).
destruct(setter_keeps_frontier (w2n hp)s t _ M Alloc Run Logic.I)as(next & Next & Rise & _).
set(writes:=fun a=>~replay_trie_cells s h hp root sec live kinds a).
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Off;apply(set_preserves_away_cell s t hp row key value ret a Ready Hp Lim M T KeyArg V Run),Apart.
destruct(classic(replay_trie_cells s h hp root sec live kinds a));[assumption|contradiction]. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
assert(Hash:FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch")).
{ exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run). }
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds (function_body guestFn_htab_set) (Some(panSem.Return ret)) writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _);exact E|]].
intros n In K digits len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes (n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L.
exact(proj2 Paths n In K digits len P L a Cell).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbBU Qa8f QaDL QaWt Qa6N Qa1D QbPs Qad QaSF QapZ Qa0r QbF3 QaEi QaQF QR1 Qa6O Qa8g Qa98 QVl QCt Qaii Qarb Qa8h QakJ QtF QaOP QaSE QbN Qai QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QU Qdb Qae.
Import Qbhp Qdk Qf3 QnC.
Import QciZ Qbdu Qer QIt Qao Qa2V Qac.
Import QatJ Qci0 Qci1 QaJb Qjd QaH QsA Qar QjT QpG QbS Qab Qq4 QhL QgZ Qiu Qay.
Open Scope N_scope.
Import QaoQ.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_account_packets {F}(start:state 64 F):Prop:=forall en s caller h out,
reached QG.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
lreach account_tail s account_table_site caller ->account_loop_graph caller h out(n2w 1) ->
exists hp root live kinds row,has_word caller(strlit "cache")(table_address row) /\
witness_path_graph_at caller h hp out root(n2w 1)live kinds /\
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
reusable_instance_ready caller hp row /\
forall a,replay_trie_cells caller h hp root(n2w 1)live kinds a ->table_cell_away hp row a.
Theorem account_frames_from_packets {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
checked_live_saved_pairs start ->replay_account_packets start ->account_loop_frames start.
Proof.
intros M B Constants P S Sites Rows en s h out Outer Visit H.
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Visit))as Tail.
refine(account_replay_writers start en s h out(n2w 1) M B Sites Outer Visit H _ _).
2:{ intros u t ret At Run Own;exact(optional_account_graph_on_return start u t h out(n2w 1)ret M B Constants P S
(reached_trans _ _ _ _ _ _ Tail At)Own Run). }
intros caller t At Own Run;destruct(Rows en s caller h out Outer Visit H At Own)as(hp & root & live & kinds & row & Tab & Graph & Paths & Ready & Apart).
pose proof(reached_trans _ _ _ _ _ _ Tail(lreach_reached _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as MC.
destruct ProofBatch0064.QaoQ.cache_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller account_table_site M B eq_refl Site)as(old & Ptr & _ & Lim & _).
pose proof(proj1 Graph)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(call_none _ _ _ _ Run)as(body & ls & rt & ret & last & Enter & Exec & ->).
let args:=eval hnf in account_table_site in lazymatch args with Call _ _ ?xs=>set(av:=xs)end.
destruct(checked_scalar_call_argument caller _ av body ls rt _ _ _ 0%nat _ _ (proj1 MC) Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)
as(tab & -> & Addr & T).
change(FLOOKUP(locals caller)(strlit "cache")=Some(ValWord tab))in Addr;rewrite Tab in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument caller _ av _ ls rt _ _ _ 1%nat _ _ (proj1 MC) Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(key & _ & _ & K).
destruct(checked_scalar_call_argument caller _ av _ ls rt _ _ _ 2%nat _ _ (proj1 MC) Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(value & _ & _ & V).
set(entry:=set_locals ls(dec_clock caller)).
assert(Row:reusable_instance_ready entry hp row).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame caller entry hp hp _ _ _ (table_lanes row) _ Content (N.le_refl _) Width eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
exact(cache_set_graph_from_packets (set_locals ls(dec_clock caller))last h hp out root(n2w 1)live kinds row key value ret Graph Paths MC Lim Row T K V Apart Exec).
Qed.
End Qb1r.

Module Qci7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qcj QpG QbS QtF QdcS QbbR QaY7 QbPw Qa8f QaDL Qb1r Qa1D Qdv QbN Qai Qap QcJ QaHb QakJ QHf Qaii QaJb QaJd Qb0 Qao.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem cache_packet_at_loop_site {F}(start en s caller:state 64 F)cache h out sec:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "cache")cache ->
w2n sponge_frontier<=w2n cache ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
replay_item_inputs en cache ->owned_cache_graph s cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)) ->
(forall u,lreach account_tail s account_cache_loop u ->forall p,account_alloc p=true ->
normal_region_phrase account_cache_loop u(fun st=>owned_cache_graph st cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)))p) ->
lreach account_tail s account_table_site caller ->
exists hp root live kinds row,has_word caller(strlit "cache")(table_address row) /\
witness_path_graph_at caller h hp out root sec live kinds /\
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
reusable_instance_ready caller hp row /\
forall a,replay_trie_cells caller h hp root sec live kinds a ->table_cell_away hp row a.
Proof.
intros M B Constants P S En Tail Cache Floor Nib Items Init Block Site.
destruct(account_cache_loop_origin s caller Site)as(u & Frame & Loop & At).
assert(Keep:keeps_local(strlit "cache")account_tail && nobind(strlit "cache")account_tail=true)by(vm_compute;reflexivity).
assert(C:has_word u(strlit "cache")cache)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Keep Loop);exact Cache).
destruct(joint_cache_before_set start en u caller cache h out sec _ M B Constants P S En
(ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Tail Loop)C Floor Nib Items
(owned_cache_graph_frame s u _ _ _ _ _ Frame Init)(Block u Loop)At)as(hp & row & root & live & kinds & Addr & Size & Row & Graph & Paths & Apart).
exists hp,root,live,kinds,row;split;[rewrite Addr;unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Keep Site);exact Cache|exact(conj Graph(conj Paths(conj(proj1 Row)Apart)))].
Qed.
End Qci7.

Module QbF7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbjA QboL QaJd QaJb QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr QbPv Qa8i Qa1E Qbjv QtF.
Theorem insertion_cache_cells {F}(s t:state 64 F)h hp next out root r sec live kinds more ks row fence:
reusable_instance_ready s fence row ->88<=w2n fence ->w2n fence<=w2n hp ->w2n fence+24<=w2n next ->
aligned 3 next ->witness_path_graph_at t h next out r sec more ks ->
ins_grown hp live kinds next more ks ->replay_path_origins s t hp live kinds more ks ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a) ->
forall a,replay_trie_cells t h next r sec more ks a ->table_cell_away next row a.
Proof.
intros Ready Low Old Room Al G (Rise & Stay & Born) Paths Prior a At.
pose proof(graph_word_range t h next out r sec more ks a G Al At)as(_ & End).
assert(Fresh:w2n hp<=w2n a ->table_cell_away next row a).
{ intros Floor;exists fence,(w2n next-w2n fence).
assert(C:contained_word fence (w2n next-w2n fence)a)by(unfold contained_word;lia).
split;[exact Low|split;[lia|split;[apply(table_before_region s fence row);[exact Ready|lia]|split;[exact C|]]]].
eapply(segment_packet _ _ _ next Low);[lia|lia|exact C]. }
assert(FromOld:replay_trie_cells s h hp root sec live kinds a ->table_cell_away next row a)by(intro It;exact(away_cell_later hp next row a Rise(Prior a It))).
destruct At as[(n & In & Left & Right)|[Head|Path]].
- destruct(Born n In)as[Was|Above];[apply FromOld;left;exists n;destruct(Stay n Was)as(_ & Eq);rewrite Eq in Right;auto|apply Fresh;lia].
- apply FromOld;right;left;exact Head.
- destruct(Paths a Path)as[Was|New];[apply FromOld;right;right;exact Was|exact(Fresh New)].
Qed.
End QbF7.

Module QbF8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qaii Qb86 QakJ Qa1E Qb87 Qarb QJ Qaf QG QQ QvX Qms Qa0 QU QN QT QtF QOK Q2H QXl Qaja QaL Qat QaA QaT QaB QaY6 Qaez Qan QmP Qbq QeR Qma QaG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QJZ Qbmi Qbjv QaIy Qats QaG Qma.
Theorem positive_setter_path_origins {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)end_)more ks /\
ins_grown hp live kinds next more ks /\replay_path_origins s t hp live kinds more ks.
Proof.
intros M B At H P L Pnz Lnz Val Graph Gap Room Paths Run.
set(region:=InheritedOrFresh (w2n hp)(fun x=>witness_path_cells s live kinds(n2w x))).
assert(Origin:witness_paths s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:path_fresh_floor region<=w2n hp).
{ unfold region;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(protected_key_binding start s en h hp out root sec live kinds vp vn region M B At H Graph Val Origin Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
assert(Locs:has_word en(strlit "vptr")vp /\has_word en(strlit "vlen")vn).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _ (proj1 M) _ _ At) Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read)as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(returning_sequence p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:has_word caller(strlit "m")h /\has_word caller(strlit "root")old /\has_word caller(strlit "vptr")vp /\has_word caller(strlit "vlen")vn /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,has_word;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(take_false _ _ _ _ G)in Step.
destruct(witness_insert_set_region start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child).
assert(Zone:witness_paths before(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Above].
- rewrite n2w_w2n in Was;destruct Was as(oldnode & oldkey & oldlen & WA & WK & WP & WL & WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply path_allowed_fresh;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(publish_updated_region before endstate h next out r sec more ks ret end_ Hret Rret Pool Zone Child Gap Store)as(Done & Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|]].
split;[split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]]|].
destruct Pool as(_ & _ & _ & _ & _ & Apart & Blocks & _).
destruct(setter_store_trace before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
assert(Change:writes_within(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:disjoint_cells(cells(witness_memory h next ks more))(fun a=>a=h)).
{ intros a(n & In & Lower & Upper) ->;destruct(Apart n In);lia. }
pose proof(frame_path_region before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n & k & l & In & K & Pk & Ln & Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated];
[rewrite n2w_w2n in Was;now left|now right].
Qed.
End QbF8.

Module QbrB.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qci7 QbF7 QbF8 QbbR QaY7 QbjA QboL QaJd QaJb QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr Qa1E Qbjv QtF.
Lemma cache_segment_excludes_packet hp row w base bytes:
table_cell_away hp row w ->instance_segments row base bytes ->contained_word base bytes w ->False.
Proof.
intros(b & n & Low & End & (Header & Keys & Nodes & Ord) & C & _) Seg In.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold contained_word,segment_apart in *;lia.
Qed.

Import Qs4.
Lemma cache_segment_outside_live {F}(s:state 64 F)h hp root sec live kinds row base bytes w:
trie_blocks(w2n hp)live kinds ->
(forall x,replay_trie_cells s h hp root sec live kinds x ->table_cell_away hp row x) ->
instance_segments row base bytes ->contained_word base bytes w ->~live_node_cell live kinds w.
Proof.
intros(Fits & _) Away Seg Word (node & Inside & Bounds).
pose proof(Fits node Inside)as Top.
set(stop:=w2n node+trie_block_bytes(kinds node)).
assert(Size:8<=trie_block_bytes(kinds node))by(destruct(kinds node);cbn;lia).
set(pos:=N.min(w2n w)(stop-8)).
assert(At:w2n(n2w pos:word 64)=pos)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold pos;pose proof(w2n_lt w);lia]).
assert(G:replay_trie_cells s h hp root sec live kinds(n2w pos)).
{ left;exists node;split;[exact Inside|];rewrite At;unfold pos,stop;lia. }
destruct(Away _ G)as(b & n & Low & End & (Header & Keys & Nodes & Ord) & C & _).
unfold contained_word in Word,C;rewrite At in C;unfold pos,stop in C.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold segment_apart in *;unfold array_capacity in *;lia.
Qed.
End QbrB.

Module QbF9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QbV QdS QaN Qhn.
Import Qg2 QaW ProtectedGlobal Qah QQ.
Import finite_map.
Definition mpt_heap_helpers:=List.map strlit ["memzero";"memcpy";"mpt_fail";"node_invalidate";"memeq";"min";"common_prefix_length";"node_new_leaf";"node_new_ext";"node_new_branch";"_create_branch_from_two_leaves";"_insert_into_leaf";"_split_extension";"_mpt_insert_node"].
Definition mpt_heap_table:=fold_left add_arena_routine mpt_heap_helpers allocator_only.
Import Qaja.
Example mpt_heap_checked:arena_check mpt_heap_table insert_set_call=true.
Proof. vm_compute;reflexivity. Qed.
Theorem insert_preserves_alignment {F}:@credit_effect aligned_heap_global F insert_set_call.
Proof.
refine(credit_check_sound _ unrelated_heap_alignment _ _ _ mpt_heap_checked).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F)mpt_heap_helpers allocator_only allocator_aligned_heap).
Qed.
End QbF9.

Module QdcT.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD Q5I Q3Q Ql0 QAw Qom QaM4 QsH Qme QIk QOK Qanf.
Import Qbmj Qbmk QakJ Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL Qab QaQu Qa6 Qbfk Qbfj QaY6 QacM QaWs Qarb Qats Qa6M Qa4d Qu6 Qad.
Import Qbjw.
Theorem tail_extension_older_words {F}(start s t:state 64 F) h hp out sec live kinds x y z nib len child ret lo:
let call:=panLang.Call None(strlit "node_new_ext")[x;y;z] in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
witness_pool_at s h hp out sec live kinds ->live_child live child ->
eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib len ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros call M B At Pool Ch X Y Z Paths Ks E.
destruct(evaluate_invariants _ _ _ _ E)as(DE & _ & BeE & _).
destruct(returning_tail_data s t _ _ ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Cn).
assert(Pe:witness_pool_at entry h hp out sec live kinds)by exact Pool.
destruct(witness_pool_new_ext start entry u h hp out sec live kinds nib len child ret M B Site Pe Ch N Len Cn Run)as(_ & _ & Old & _).
intros w Small;rewrite(f_equal fst MG:memory t=memory u);exact(Old w Small).
Qed.
Theorem split_end_older_words {F}(start s t:state 64 F) h hp out sec live kinds nib pl br ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_end s ->
witness_pool_at s h hp out sec live kinds ->live br ->
has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")br ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib pl ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In X Y Z Paths Ks E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) br ret Z R) as(-> & ->);auto. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
exact(tail_extension_older_words start s t h hp out sec live kinds _ _ _ nib pl br ret lo M B Side Pool(or_intror In)X Y Z Paths Ks Tail).
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
Theorem split_binding_older_words {F}(start s t:state 64 F) h hp out sec live kinds node ek el rk rl pl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_bind s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
has_word s(strlit "node")node ->has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->setter_value hp h kinds live vp vn ->
((el-pl)%w<>n2w 0 ->exists i,i<16 /\w2n(byte_align(ek+pl)%w)<w2n hp /\eval s(LoadByte(panLang.Const(ek+pl)%w))=Some(ValWord(n2w i))) ->
((rl-pl)%w<>n2w 0 ->exists i,i<16 /\w2n(byte_align(rk+pl)%w)<w2n hp /\eval s(LoadByte(panLang.Const(rk+pl)%w))=Some(ValWord(n2w i))) ->
aligned 3 hp ->witness_paths s(w2n hp)lo live kinds ->
witness_key_slice s(w2n hp)lo live kinds ek el ->witness_key_slice s(w2n hp)lo live kinds rk rl ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Pl Vp Vn V Key1 Key2 HAl Paths KsE KsR Le1 Le2 E.
pose proof(w2n_lt hp)as HpL.
pose proof(path_mapped _ _ _ _ M At) as Ms.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof Mem as((_ & Values & _) & _).
destruct(Values node 48 In ltac:(rewrite Kn;reflexivity))as(D48 & D56 & _).
pose proof(pool_value_setter h hp kinds live(memory s)node 48 Mem In ltac:(rewrite Kn;reflexivity))as V1.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E) as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & u & Args & L & Run & End & ->).
assert(Enter:QJ.entry_call s(strlit "_create_branch_from_two_leaves")es pc ls rt) by(exists vs;split;[exact Args|split;[exact L|lia]]).
assert(AtB:reached QG.entry_call start pc(set_locals ls(dec_clock s))) by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Enter]).
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
assert(L48:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 48)]))=Some(ValWord(theWord(memory s(node+n2w 48)%w))))
by(apply load_field_word;[exact N|rewrite(proj2 Ms);exact D48]).
assert(L56:eval s(panLang.Load One(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 56)]))=Some(ValWord(theWord(memory s(node+n2w 56)%w))))
by(apply load_field_word;[exact N|rewrite(proj2 Ms);exact D56]).
unfold es in Args;cbn [extra.OPT_MMAP] in Args;rewrite L48,L56 in Args;cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(I1:witness_split_input callee h hp hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,(theWord(memory s(node+n2w 48)%w)),(theWord(memory s(node+n2w 56)%w)).
unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[change(56)with(48+8);exact V1|exact Key1]. }
assert(I2:witness_split_input callee h hp hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,vp,vn.
unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
split;[exact V|exact Key2]. }
assert(SK1:witness_split_key callee(w2n hp)lo live kinds(strlit "k1")(strlit "l1")).
{ exists(ek+pl)%w,(el-pl)%w;split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(word_sub_n2w el pl Le1);rewrite <-(n2w_w2n pl) at 1;exact(witness_key_slice_suffix s _ lo live kinds ek el(w2n pl)HpL KsE Le1). }
assert(SK2:witness_split_key callee(w2n hp)lo live kinds(strlit "k2")(strlit "l2")).
{ exists(rk+pl)%w,(rl-pl)%w;split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold callee,has_word;cbn[set_locals locals List.map];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity|].
rewrite(word_sub_n2w rl pl Le2);rewrite <-(n2w_w2n pl) at 1;exact(witness_key_slice_suffix s _ lo live kinds rk rl(w2n pl)HpL KsR Le2). }
assert(Pac:witness_paths callee(w2n hp)lo live kinds)by exact Paths.
destruct(witness_split_body_paths start callee z h hp out sec live kinds v lo M B AtB Pc I1 I2 Pac SK1 SK2 Run)
as(-> & next & more & ks & P & R & T & G & Up & Old & Frz & PZ).
destruct(evaluate_invariants _ _ _ _ Run)as(DZ & _ & BZ & _).
lazymatch type of End with evaluate(_,?state)=_=>set(en:=state) in * end.
assert(Site:reached QG.entry_call start leaf_split_end en).
{ eapply reached_child;[exact At|eapply continuation_run;[exact Enter|exact Run|reflexivity|reflexivity]]. }
assert(Ls:has_word en(strlit "ek")ek /\has_word en(strlit "pl")pl /\has_word en(strlit "br")hp).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Ls as(A & Pq & C).
assert(Pen:witness_pool_at en h next out sec more ks)by exact P.
assert(PE:witness_paths en(w2n next)lo more ks)by exact PZ.
assert(KE:witness_key_slice en(w2n next)lo more ks ek pl).
{ change(witness_key_slice z(w2n next)lo more ks ek pl).
apply(witness_key_slice_grow callee z hp next lo live kinds more ks ek pl HAl G DZ BZ);
[intros a A0;apply Frz;lia|exact Up|intros n I;exact(proj2(Old n I))|exact(witness_key_slice_prefix s _ lo live kinds ek el pl KsE Le1)]. }
intros w Small;etransitivity;[exact(split_end_older_words start en u h next out sec more ks ek pl hp ret lo M B Site Pen R A Pq C PE KE End w ltac:(lia))|exact(Frz w Small)].
Qed.
Theorem split_prefix_older_words {F}(start s t:state 64 F) h hp out sec live kinds node ek el rk rl vp vn ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_prefix s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=leaf_block ->
has_word s(strlit "node")node ->has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->setter_value hp h kinds live vp vn ->
aligned 3 hp ->witness_paths s(w2n hp)lo live kinds ->
witness_key_slice s(w2n hp)lo live kinds ek el ->witness_key_slice s(w2n hp)lo live kinds rk rl ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At Pool In Kn N Ek El Rk Rl Vp Vn V HAl Paths KsE KsR E.
pose proof KsE as(Old & _);pose proof KsR as(Incoming & _).
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(path_code _ _ (proj1 M) _ _ At) as C;rewrite C in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Run) as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Q3Q.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
assert(Mem:memory after=memory s)by exact(f_equal fst Obs).
assert(G:globals after=globals s)by exact(f_equal snd Obs).
assert(Pa:witness_pool_at after h hp out sec live kinds)by exact(witness_pool_same s after h hp out sec live kinds Mem G Pool).
pose proof(slice_same s after ek el(w2n hp)Mem D BE Old)as OldA.
pose proof(slice_same s after rk rl(w2n hp)Mem D BE Incoming)as IncA.
pose proof(w2n_lt hp)as HpL.
assert(Lw:forall k w,k<>strlit "pl" ->has_word s k w ->has_word after k w).
{ intros k w Ne W;unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact W. }
pose proof(witness_paths_same s after _ _ _ _ Mem D BE Paths)as PA.
pose proof(witness_key_slice_same s after _ _ _ _ _ _ Mem D BE KsE)as KA.
pose proof(witness_key_slice_same s after _ _ _ _ _ _ Mem D BE KsR)as RA.
intros w Small;change(memory u w=memory s w);rewrite <-Mem.
apply(split_binding_older_words start after u h hp out sec live kinds node ek el rk rl pl vp vn ret lo M B Site Pa In Kn);
try(apply Lw;[discriminate 1|assumption]).
- unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact V.
- intros Nz;exact(slice_suffix_nibble after ek el pl(w2n hp)HpL OldA B1 Nz).
- intros Nz;exact(slice_suffix_nibble after rk rl pl(w2n hp)HpL IncA B2 Nz).
- exact HAl.
- exact PA.
- exact KA.
- exact RA.
- exact B1.
- exact B2.
- exact End.
- exact Small.
Qed.
End QdcT.

Module QdcU.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Qje Q0W Qer.
Import Qbml QaiD QkM QpJ Qs4 Qatc QeB Qbje QacM Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QaB QeR.
Import Qbu1 Qbyg Qbmj QbQ QhJ Quu QaZ.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import QdcT Qbyh Qbjw.
Theorem insert_leaf_older_words {F}(start s t:state 64 F) h hp out sec live kinds node rk rl ptr len ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__insert_into_leaf)s ->
witness_setter_at s h ptr len hp out sec live kinds ->live node ->kinds node=leaf_block ->
aligned 3 hp ->witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds rk rl ->
has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->
forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At St In Kn HAl WP KsR N Rk Rl P L E.
pose proof(proj1(witness_setter_at_pool s h ptr len hp out sec live kinds)St)as(Pool & V).
destruct(witness_paths_slice s(w2n hp)lo live kinds node WP In ltac:(left;exact Kn))as(ek & el & K & Lk & KsE).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v & u & A & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 ek v N K A) as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v & z & A2 & _ & Site & Run & ->).
pose proof(node_field_value a node 40 el v Na Lk A2) as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ls:has_word en(strlit "node")node /\has_word en(strlit "ek")ek /\has_word en(strlit "el")el /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")len).
{ unfold en,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & Pv & Ln).
change(evaluate(Seq leaf_probe leaf_split_prefix,en)=(Some(panSem.Return ret),z)) in Run.
change(reached QG.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sen:witness_setter_at en h ptr len hp out sec live kinds)by exact St.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(leaf_probe,en)) as[[r|]mid] eqn:Probe.
- injection Run as -> <-.
rewrite leaf_probe_shape in Probe;apply returned_if_yes in Probe.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Probe) as(vs & pc & ls & rt & vq & z' & u' & Args & Look & Compare & Tail & ->).
apply returned_if_yes in Tail;rewrite C in Look.
pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt Look (set_locals ls(dec_clock en))z' _ C Compare) as Obs.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in * end.
assert(Wl:forall k w,k<>strlit "eq" ->has_word en k w ->has_word entry k w).
{ intros k w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Se:witness_setter_at entry h ptr len hp out sec live kinds).
{ unfold witness_setter_at,heap_ptr_at in *;rewrite(f_equal fst Obs:memory entry=memory en),(f_equal snd Obs:globals entry=globals en);exact Sen. }
assert(WN:has_word entry(strlit "node")node)by(apply Wl;[discriminate|exact Nd]).
assert(WPv:has_word entry(strlit "vptr")ptr)by(apply Wl;[discriminate|exact Pv]).
assert(WL:has_word entry(strlit "vlen")len)by(apply Wl;[discriminate|exact Ln]).
destruct(replace_leaf_payload_writes entry u' node ptr len ret WN WPv WL Tail)as(Dt & Bt & Wt).
intros w Small Apart;change(memory u' w=memory s w);assert(Eq:memory entry=memory s)by exact(f_equal fst Obs).
rewrite <-Eq;destruct(classic(memory u' w=memory entry w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;exists node;split;[exact In|];pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In)as Fit;pose proof(w2n_lt hp);rewrite Kn in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
destruct(Wt w Ne)as[->| ->];rewrite frame_slot_offset by lia;lia.
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
assert(Pm:witness_pool_at mid h hp out sec live kinds)by(apply(witness_pool_same en mid h hp out sec live kinds Mem G);exact Pool).
intros w Small _;change(memory z w=memory s w);rewrite <-(Mem:memory mid=memory s).
apply(split_prefix_older_words start mid z h hp out sec live kinds node ek el rk rl ptr len ret lo M B Next Pm In Kn);
try(unfold has_word;rewrite Loc;assumption).
+ exact V.
+ exact HAl.
+ exact(witness_paths_same en mid _ _ _ _ Mem D BE WP).
+ exact(witness_key_slice_same en mid _ _ _ _ _ _ Mem D BE KsE).
+ exact(witness_key_slice_same en mid _ _ _ _ _ _ Mem D BE KsR).
+ exact Run.
+ exact Small.
Qed.
Theorem leaf_choice_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_leaf s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=leaf_block ->
has_word s(strlit "go")(n2w 0) ->evaluate(ins_leaf,s)=(None,t) ->forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(assignment_call _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Ck:clock s<>0).
{ intro Z;unfold ins_leaf,assign_r in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "_insert_into_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP guest_table(strlit "_insert_into_leaf")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args;rewrite N,K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
assert(Hc:has_word c(strlit "node")node /\has_word c(strlit "rk")(key+level)%w /\has_word c(strlit "rl")(klen-level)%w /\
has_word c(strlit "vptr")vp /\has_word c(strlit "vlen")vn).
{ unfold c,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4 & H5).
assert(Sc:witness_setter_at c h vp vn hp out sec live kinds)by(apply(proj2(witness_setter_at_pool c h vp vn hp out sec live kinds));exact(conj Pool V)).
assert(Pac:witness_paths c(w2n hp)lo live kinds)by exact Paths.
assert(Ksc:witness_key_slice c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(word_sub_n2w klen level Le);rewrite <-(n2w_w2n level) at 1.
change(witness_key_slice s(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(witness_key_slice_suffix s _ lo live kinds key klen(w2n level)HpL Ks Le). }
exact(insert_leaf_older_words start c z h hp out sec live kinds node(key+level)%w(klen-level)%w vp vn v lo M B AtL Sc In Kn HAl Pac Ksc H1 H2 H3 H4 H5 Call).
Qed.
End QdcU.

Module QdcV.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Qje Q0W Qer.
Import Qbml QaiD QkM QpJ Qs4 Qatc QeB Qbje QacM Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QaB QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu QaZ.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import Qbyh QkD Qac.
Theorem new_leaf_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_new_leaf s ->
choice_pre s h hp out sec live kinds lo key klen level vp vn(n2w 0) ->has_word s(strlit "go")(n2w 0) ->
evaluate(ins_new_leaf,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & _ & _) Go Run.
pose proof(w2n_lt hp)as HpL.
destruct(assignment_call _ _ _ _ _ Run) as(vs & pc & ls & rt & v & z & Args & Look & Call & ->).
assert(Ck:clock s<>0).
{ intro Z;unfold ins_new_leaf,assign_r in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;discriminate Run. }
assert(Enter:QJ.entry_call s(strlit "node_new_leaf")_ pc ls rt)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as AtL.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args;rewrite K,Lv,Kl,Vp,Vn in Args;cbn in Args;rewrite !(proj1 WORD_ADD_0)in Args;injection Args as <-.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Hc:has_word callee(strlit "nib")(key+level)%w /\has_word callee(strlit "nlen")(klen-level)%w /\
has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vn).
{ unfold callee,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4).
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds _ _ vp vn v M B AtL Pc V H1 H2 H3 H4 Call)as(_ & _ & Old & _).
exact Old.
Qed.
Theorem branch_value_older_words {F}(s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=branch_block ->
has_word s(strlit "go")(n2w 0) ->evaluate(ins_branch_value,s)=(None,t) ->forall w,~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Go Run.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
unfold ins_branch_value in Run;destruct(seq_done _ _ _ _ Run)as(u & W1 & Rest);destruct(seq_done _ _ _ _ Rest)as(u2 & W2 & A3).
destruct(header_store s u (strlit "node") node 160 (lv "vptr") vp N Vp W1) as(Lu & Gu & S1).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Lu;exact N).
assert(Vu:has_word u(strlit "vlen")vn) by(unfold has_word;rewrite Lu;exact Vn).
destruct(header_store u u2 (strlit "node") node 168 (lv "vlen") vn Nu Vu W2) as(Lu2 & Gu2 & S2).
destruct(assignment_state _ _ _ _ A3)as(rv & Rv & ->).
assert(Nu2:has_word u2(strlit "node")node) by(unfold has_word;rewrite Lu2;exact Nu).
cbn[eval lv]in Rv;rewrite Nu2 in Rv;injection Rv as <-.
destruct(evaluate_invariants _ _ _ _ W1)as(D1 & _ & B1 & _);destruct(evaluate_invariants _ _ _ _ W2)as(D2 & _ & B2 & _).
intros w Outside;change(memory u2 w=memory s w);rewrite S2,S1.
destruct(decide _)as[->|_];[|destruct(decide _)as[->|_];[|reflexivity]].
all:exfalso;apply Outside;exists node;split;[exact In|];rewrite Kn;cbn[trie_block_bytes];rewrite frame_slot_offset by lia;lia.
Qed.
Theorem branch_down_older_words {F}(s t:state 64 F):
code s=guest_table -> evaluate(ins_branch_down,s)=(None,t) ->memory t=memory s.
Proof. intros C Run;exact(f_equal (@memory 64 F)(pure_frame ins_branch_down ltac:(vm_compute;reflexivity) s t None C Run)). Qed.
End QdcV.

Module QdcW.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Qje Q0W Qer.
Import Qbml QaiD QkM QpJ Qs4 Qatc QeB Qbje QacM Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QaB QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu QaZ.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import Qbyh QkD Qac.
Theorem extension_choice_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_ext s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=extension_block ->
has_word s(strlit "go")(n2w 0) ->
evaluate(ins_ext,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & _) In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _ & Mem & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(witness_paths_slice s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg & sl & K32 & K40 & KsE).
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
pose proof Mem as((Graph & _ & _ & Edges & _) & _).
assert(Lc:live_child live child)by(destruct(Graph node In)as(_ & Ed);rewrite Kn in Ed;cbn[stored_edges]in Ed;rewrite K48 in Ed;exact Ed).
assert(Cn:child<>node)by(pose proof(Edges node In)as En;rewrite Kn in En;rewrite K48 in En;exact En).
unfold ins_ext in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(v1 & u1 & A1 & R1 & ->).
pose proof(node_field_value s node 32 seg v1 N K32 A1) as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s) in *.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ A1 eq_refl))as At1.
assert(N1:has_word a1(strlit "node")node) by(unfold a1;apply bind_other;[discriminate|exact N]).
destruct(normal_decl _ _ _ _ _ _ R1)as(v2 & u2 & A2 & R2 & ->).
pose proof(node_field_value a1 node 40 sl v2 N1 K40 A2) as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1) in *.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ a1 _ A2 eq_refl))as At2.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->has_word s k w ->has_word a2 k w)
by(intros k w X Y W;unfold a2,a1;apply bind_other;[congruence|apply bind_other;[congruence|exact W]]).
pose proof(normal_bind_clock _ _ _ _ _ _ _ R2)as Ck.
destruct(normal_bind _ _ _ _ _ _ _ R2) as (vs & b & ls & sh & pv & z & u3 & Args & Look & Cpl & Rest & ->).
assert(Seg2:has_word a2(strlit "seg")seg)by(unfold a2;apply bind_other;[discriminate|apply bind_same]).
assert(Sl2:has_word a2(strlit "sl")sl)by apply bind_same.
assert(K2:has_word a2(strlit "key")key)by(apply W2;[discriminate..|exact K]).
assert(Lv2:has_word a2(strlit "level")level)by(apply W2;[discriminate..|exact Lv]).
assert(Kl2:has_word a2(strlit "klen")klen)by(apply W2;[discriminate..|exact Kl]).
assert(Lk:lookup_code guest_table(strlit "common_prefix_length")vs=Some(b,(ls,sh)))by(rewrite <-C;exact Look).
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs b ls sh Lk(set_locals ls(dec_clock a2))z _ C Cpl) as Obs.
assert(Enter:QJ.entry_call a2(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args;rewrite Seg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;change(code a2)with(code s)in Look;rewrite C,Q3Q.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Cpl with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")sl /\has_word en(strlit "bl")(klen-level)%w) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z sl(klen-level)%w pv C(proj1 Al)(proj2 Al)Cpl) as(pl & -> & B1 & B2).
rewrite(word_sub_n2w klen level Le),w2n_n2w,N.mod_small in B2 by(pose proof(w2n_lt klen);lia).
lazymatch type of Rest with evaluate(_,?st)=_=>set(a3:=st) in * end.
assert(Mem3:memory a3=memory s)by exact(f_equal fst Obs).
assert(G3:globals a3=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Cpl)as(D3 & _ & Be3 & _).
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->has_word s k w ->has_word a3 k w).
{ intros k w X Y Z W;unfold a3,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact(W2 k w X Y W)]. }
assert(Pl3:has_word a3(strlit "pl")pl)by apply bind_same.
assert(Sl3:has_word a3(strlit "sl")sl)by(unfold a3,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Sl2]).
assert(G:eval a3(Cmp asm.Equal(lv "pl")(lv "sl"))=Some(ValWord(if bool_decide(pl=sl) then n2w 1 else n2w 0)))
by(cbn[eval lv];rewrite Pl3,Sl3;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(continuation_run _ _ _ _ _ _ _ _ _ _ _
Enter Cpl eq_refl eq_refl))as At3.
pose proof(reached_child _ _ _ _ _ _ At3(branch_run _ _ _ a3 _ G))as AtB.
assert(Kp:has_word a3(strlit "key")key)by(apply W3;[discriminate..|exact K]).
assert(Klp:has_word a3(strlit "klen")klen)by(apply W3;[discriminate..|exact Kl]).
assert(Lvp:has_word a3(strlit "level")level)by(apply W3;[discriminate..|exact Lv]).
assert(Np:has_word a3(strlit "node")node)by(apply W3;[discriminate..|exact N]).
assert(Vpp:has_word a3(strlit "vptr")vp)by(apply W3;[discriminate..|exact Vp]).
assert(Vnp:has_word a3(strlit "vlen")vn)by(apply W3;[discriminate..|exact Vn]).
assert(Gop:has_word a3(strlit "go")(n2w 0))by(apply W3;[discriminate..|exact Go]).
assert(Segp:has_word a3(strlit "seg")seg)by(unfold a3,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Seg2]).
assert(Pool3:witness_pool_at a3 h hp out sec live kinds)by exact(witness_pool_same s a3 h hp out sec live kinds Mem3 G3 Pool).
assert(Paths3:witness_paths a3(w2n hp)lo live kinds)by exact(witness_paths_same s a3 _ _ _ _ Mem3 D3 Be3 Paths).
assert(Ks3:witness_key_slice a3(w2n hp)lo live kinds key klen)by exact(witness_key_slice_same s a3 _ _ _ _ _ _ Mem3 D3 Be3 Ks).
destruct(bool_decide(pl=sl))eqn:Eq.
- rewrite take_true in Rest by exact G.
pose proof(pure_frame ins_ext_match ltac:(vm_compute;reflexivity) a3 u3 None (eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C) Rest)as Same.
intros w _;change(memory u3 w=memory s w);rewrite(f_equal (@memory 64 F)Same:memory u3=memory a3),Mem3;reflexivity.
-
assert(Ne:pl<>sl)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
rewrite take_false in Rest by exact G.
unfold ins_ext_split in Rest.
assert(LtS:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[E0|E0];[exfalso;apply Ne;rewrite <-(n2w_w2n pl),<-(n2w_w2n sl),E0;reflexivity|lia]).
pose proof(normal_bind_clock _ _ _ _ _ _ _ Rest)as Ck2.
destruct(normal_bind _ _ _ _ _ _ _ Rest) as (vs2 & b2 & ls2 & sh2 & bv & z5 & u5 & Args2 & Look2 & Split & Cont & ->).
assert(Enter2:QJ.entry_call a3(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]b2 ls2 sh2)
by(exists vs2;split;[exact Args2|split;[exact Look2|exact Ck2]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter2))as AtS.
assert(D2:FLOOKUP guest_table(strlit "_split_extension")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One);(strlit "pl",One)],(function_body guestFn__split_extension,One)))by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP eval key_at key_rest lv] in Args2;rewrite Np,Kp,Lvp,Klp,Vpp,Vnp,Pl3 in Args2;cbn in Args2;rewrite !(proj1 WORD_ADD_0)in Args2;injection Args2 as <-.
unfold lookup_code in Look2;change(code a3)with(code z)in Look2.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C),D2 in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Split with evaluate(_,?st)=_=>set(c:=st)in * end.
assert(Hc:has_word c(strlit "node")node /\has_word c(strlit "rk")(key+level)%w /\has_word c(strlit "rl")(klen-level)%w /\
has_word c(strlit "vptr")vp /\has_word c(strlit "vlen")vn /\has_word c(strlit "pl")pl).
{ unfold c,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(Hn & Hrk & Hrl & Hvp & Hvn & Hpl).
assert(Pc:witness_pool_at c h hp out sec live kinds)by exact Pool3.
assert(Pac:witness_paths c(w2n hp)lo live kinds)by exact Paths3.
assert(Ksc:witness_key_slice c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(word_sub_n2w klen level Le);rewrite <-(n2w_w2n level) at 1.
change(witness_key_slice a3(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(witness_key_slice_suffix a3 _ lo live kinds key klen(w2n level)HpL Ks3 Le). }
assert(LeR:w2n pl<=w2n(klen-level)%w)by(rewrite(word_sub_n2w klen level Le),w2n_n2w,N.mod_small by(pose proof(w2n_lt klen);lia);lia).
assert(Lsl:forall key' len',memory c(node+n2w 32)%w=panSem.Word key' ->memory c(node+n2w 40)%w=panSem.Word len' ->w2n pl<w2n len').
{ intros key' len' _ L40;change(memory a3(node+n2w 40)%w=panSem.Word len')in L40;rewrite Mem3,K40 in L40;injection L40 as <-;exact LtS. }
destruct(witness_split_extension start c z5 h hp out sec live kinds node(key+level)%w(klen-level)%w pl vp vn bv lo M B AtS Pc HAl In Kn V
Hn Hrk Hrl Hpl Hvp Hvn Pac Ksc LeR Lsl Split)as(-> & (hp1 & more & ks & P1 & Rh1 & G1 & Up1 & Old1 & Q1) & Dz5 & Bz5 & Fz5).
assert(Dm5:memaddrs z5=memaddrs s)by(rewrite Dz5;exact D3).
assert(Be5:be z5=be s)by(rewrite Bz5;exact Be3).
assert(Mm5:forall a,w2n a<w2n hp ->memory z5 a=memory s a)by(intros a A0;rewrite Fz5 by exact A0;change(memory a3 a=memory s a);rewrite Mem3;reflexivity).
set(e:=set_var(strlit "br")(ValWord hp)(set_locals(locals a3)z5))in Cont.
assert(We:forall k w,k<>strlit "br" ->has_word a3 k w ->has_word e k w)by(intros k w X W;unfold e;apply bind_other;[congruence|exact W]).
assert(Br5:has_word e(strlit "br")hp)by apply bind_same.
assert(Pe1:witness_pool_at e h hp1 out sec more ks)by exact P1.
assert(Qe1:witness_paths e(w2n hp1)lo more ks)by exact Q1.
assert(PlE:has_word e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
assert(GE:exists w0,eval e(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))=Some(ValWord w0))by(eexists;cbn[eval lv];unfold has_word in PlE;rewrite PlE;reflexivity).
destruct(if_eval_word e _ _ _ u5 GE Cont)as(gw & Gw & Rb).
pose proof(reached_child _ _ _ _ _ _ AtB(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter2 Split eq_refl eq_refl))as AtC.
pose proof(reached_child _ _ _ _ _ _ AtC(branch_run _ _ _ e _ Gw))as AtW.
destruct(negb(bool_decide(gw=n2w 0))).
+ destruct(assignment_call _ _ _ _ _ Rb) as(vs3 & pc3 & ls3 & rt3 & v3 & z6 & Args3 & Look3 & Call3 & ->).
assert(Ck3:clock e<>0).
{ intro Z0;unfold assign_r in Rb;rewrite evaluate_eqn in Rb;cbn[evaluate_body]in Rb;rewrite Args3,Look3,Z0 in Rb;discriminate Rb. }
assert(Enter3:QJ.entry_call e(strlit "node_new_ext")_ pc3 ls3 rt3)by(exists vs3;split;[exact Args3|split;[exact Look3|exact Ck3]]).
pose proof(reached_child _ _ _ _ _ _ AtW(called_run _ _ _ _ _ _ _ Enter3))as AtX.
assert(D3x:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
assert(Se:has_word e(strlit "seg")seg)by(apply We;[discriminate|exact Segp]).
assert(Pe:has_word e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
cbn [extra.OPT_MMAP eval lv] in Args3;rewrite Se,Pe,Br5 in Args3;injection Args3 as <-.
unfold lookup_code in Look3;change(code e)with(code z5)in Look3.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Split)(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)),D3x in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in * end.
assert(Hx:has_word c3(strlit "nib")seg /\has_word c3(strlit "nlen")pl /\has_word c3(strlit "child")hp).
{ unfold c3,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hx as(X1 & X2 & X3).
assert(Pc3:witness_pool_at c3 h hp1 out sec more ks)by exact P1.
destruct(witness_pool_new_ext start c3 z6 h hp1 out sec more ks seg pl hp v3 M B AtX Pc3 Rh1 X1 X2 X3 Call3)as(_ & _ & Old & _).
intros w Small;change(memory z6 w=memory s w);rewrite Old by lia;exact(Mm5 w Small).
+ destruct(assignment_state _ _ _ _ Rb)as(rv & Rv & ->);exact Mm5.
Qed.
End QdcW.

Module QdcX.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Qje Q0W Qer.
Import Qbml QaiD QkM QpJ Qs4 Qatc QeB Qbje QacM Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QaB QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu QaZ.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import QdcU QdcV QdcW Qbyh.
Theorem kind_choice_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_kind s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->live node ->has_word s(strlit "go")(n2w 0) ->
evaluate(ins_kind,s)=(None,t) ->forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre In Go Run.
pose proof Pre as(Pool & _ & _ & _ & _ & K & Kl & Lv & Vp & Vn & N & _).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & Mem & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
unfold ins_kind in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(vk & u & Ek & Body & ->).
pose proof(increment_eval _ _ _ (n2w 0) N)as A0;unfold increment in A0.
destruct(load_scalar_word s _ _ vk A0 Ek)as(tag & -> & Mt).
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=trie_block_tag(kinds node)).
{ destruct Mem as((Graph & _) & _);destruct(Graph node In)as(T & _);rewrite Mt in T;exact T. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ek eq_refl))as At1.
set(s1:=set_var(strlit "k")(ValWord tag)s)in Body.
assert(W1:forall k0 w,k0<>strlit "k" ->has_word s k0 w ->has_word s1 k0 w)by(intros k0 w X W;unfold s1;apply bind_other;[congruence|exact W]).
assert(K1:has_word s1(strlit "k")tag)by apply bind_same.
destruct(seq_done _ _ _ _ Body)as(u1 & Gd & Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0) then n2w 1 else n2w 0)))
by(pose proof K1 as K1';unfold has_word in K1';cbn[eval lv];rewrite K1';reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in Tag;cbn in Tag;subst tag.
refine(mpt_fail_taken(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd);
[rewrite G0;reflexivity|intro E0;apply(f_equal w2n)in E0;vm_compute in E0;discriminate E0]. }
pose proof(mpt_fail_guard _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(seq_done _ _ _ _ Rest1)as(u2 & Inv & Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
assert(Pre1:choice_pre s1 h hp out sec live kinds lo key klen level vp vn node).
{ destruct Pre as(P1 & P2 & P3 & P4 & P5 & _ & _ & _ & _ & _ & _ & P12).
split;[exact P1|split;[exact P2|split;[exact P3|split;[exact P4|split;[exact P5|]]]]].
split;[apply W1;[discriminate|exact K]|split;[apply W1;[discriminate|exact Kl]|split;[apply W1;[discriminate|exact Lv]|]]].
split;[apply W1;[discriminate|exact Vp]|split;[apply W1;[discriminate|exact Vn]|split;[apply W1;[discriminate|exact N]|exact P12]]]. }
destruct(choice_pre_invalidate s1 u2 h hp out sec live kinds lo key klen level vp vn node C Pre1 In Inv)as(Pre2 & Loc2).
assert(W2:forall k0 w,has_word s1 k0 w ->has_word u2 k0 w)by(intros k0 w X;unfold has_word;rewrite Loc2;exact X).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Inv))as AtD.
assert(Go2:has_word u2(strlit "go")(n2w 0))by(apply W2,W1;[discriminate|exact Go]).
assert(K2:has_word u2(strlit "k")tag)by(apply W2;exact K1).
intros w Small Apart;change(memory u w=memory s w).
assert(Old:memory u2 w=memory s w).
{ destruct(invalidate_call_words s1 u2 node C (W1 (strlit "node") node ltac:(discriminate) N) Inv)as(_ & Words).
rewrite Words;destruct(decide _)as[Hit|_];[|reflexivity].
exfalso;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks node In);pose proof(trie_minimum_block(kinds node));pose proof(w2n_lt hp);
destruct Hit as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia. }
rewrite <-Old.
assert(G1:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(tag=n2w 1) then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold has_word in K2';cbn[eval lv];rewrite K2';reflexivity).
assert(G2:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(tag=n2w 2) then n2w 1 else n2w 0)))
by(pose proof K2 as K2';unfold has_word in K2';cbn[eval lv];rewrite K2';reflexivity).
destruct(kinds node)eqn:Kn;[contradiction| | |].
- cbn in Tag;subst tag;rewrite take_true in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtL.
exact(leaf_choice_older_words start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtL HAl Pre2 In Kn Go2 Disp w Small Apart).
- cbn in Tag;subst tag;rewrite take_false in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtE1;cbn in AtE1.
rewrite take_true in Disp by exact G2.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ u2 _ G2))as AtE;cbn in AtE.
exact(extension_choice_older_words start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtE HAl Pre2 In Kn Go2 Disp w Small).
- cbn in Tag;subst tag;rewrite take_false in Disp by exact G1.
rewrite take_false in Disp by exact G2.
pose proof Pre2 as(_ & _ & _ & _ & _ & _ & Kl2 & Lv2 & _).
assert(GL:eval u2(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen) then n2w 1 else n2w 0)))
by(pose proof Kl2 as A;pose proof Lv2 as Bq;unfold has_word in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
unfold ins_branch in Disp.
destruct(bool_decide(level=klen))eqn:EL.
+ rewrite take_true in Disp by exact GL.
exact(branch_value_older_words u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn Go2 Disp w Apart).
+ rewrite take_false in Disp by exact GL.
assert(NeL:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
apply(f_equal(fun m=>m w)(branch_down_older_words u2 u (path_code _ _ (proj1 M) _ _ AtD) Disp)).
Qed.
Theorem choice_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_choice s ->aligned 3 hp ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->has_word s(strlit "go")(n2w 0) ->
evaluate(ins_choice,s)=(None,t) ->forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre Go Run.
pose proof Pre as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N & Lc).
assert(G0:eval s(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0) then n2w 1 else n2w 0)))
by(pose proof N as N';unfold has_word in N';cbn[eval lv];rewrite N';reflexivity).
unfold ins_choice in Run,At.
destruct(bool_decide(node=n2w 0))eqn:E.
- apply(proj1(bool_decide_spec _))in E;subst node.
rewrite take_true in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtL;cbn in AtL.
intros w Low _;exact(new_leaf_older_words start s t h hp out sec live kinds lo key klen level vp vn M B AtL Pre Go Run w Low).
- rewrite take_false in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtK;cbn in AtK.
assert(In:live node).
{ destruct Lc as[Z|I];[|exact I].
subst node;exfalso;assert(X:n2w 0=@n2w 64 0)by reflexivity;apply(proj2(bool_decide_spec _))in X;congruence. }
exact(kind_choice_older_words start s t h hp out sec live kinds lo key klen level vp vn node M B AtK HAl Pre In Go Run).
Qed.
End QdcX.

Module QdcY.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Q0W Qer.
Import Qbml QkM QpJ Qs4 Qatc QeB Qbje Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import Qbyh QaiD Qff Qje QgJ Qaez QaZ QaB Qba QacM QcR.

Import Qa1E QdcX QkD Qac.
Theorem insertion_row_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node slot res:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start ins_row s ->
ins_inv s h hp out sec live kinds lo key klen level vp vn node slot res ->
evaluate(ins_row,s)=(None,t) ->
forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At(Pre & Sl & Rs & Lr & Cur) Run.
pose proof Pre as(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & Lc).
unfold ins_row in Run,At.
destruct(normal_decl _ _ _ _ _ _ Run)as(v1 & u1 & E1 & R1 & ->).
assert(v1=ValWord(n2w 0))as ->by(cbn in E1;congruence).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1 eq_refl))as At1.
destruct(normal_decl _ _ _ _ _ _ R1)as(v2 & u2 & E2 & R2 & ->).
assert(v2=ValWord(n2w 0))as ->by(cbn in E2;congruence).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2 eq_refl))as At2.
destruct(normal_decl _ _ _ _ _ _ R2)as(v3 & u3 & E3 & R3 & ->).
assert(v3=ValWord(n2w 0))as ->by(cbn in E3;congruence).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3.
destruct(normal_decl _ _ _ _ _ _ R3)as(v4 & u4 & E4 & R4 & ->).
assert(v4=ValWord(n2w 0))as ->by(cbn in E4;congruence).
pose proof(reached_child _ _ _ _ _ _ At3(dec_run _ _ _ _ _ _ E4 eq_refl))as At4.
destruct(seq_done _ _ _ _ R4)as(s5 & Ga & Rest).
pose proof(reached_child _ _ _ _ _ _ At4(seq_right_run _ _ _ _ Ga))as At5.
destruct(QaF5.assigned_value _ _ _ _ Ga)as(vg & Eg & ->).
assert(vg=ValWord(n2w 0))as ->by(cbn in Eg;congruence).
assert(W5:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->k<>strlit "go" ->
has_word s k w ->has_word(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))k w).
{ intros k w X1 X2 X3 X4 X5 W.
apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|exact W]]]]]. }
assert(Pre5:choice_pre(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0))
(set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))
h hp out sec live kinds lo key klen level vp vn node).
{ split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact K])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Kl])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Lv])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vp])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vn])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact N])|exact Lc]]]]]]. }
lazymatch type of Pre5 with choice_pre ?st _ _ _ _ _ _ _ _ _ _ _ _ _=>set(s5:=st)in * end.
assert(Go5:has_word s5(strlit "go")(n2w 0))by apply bind_same.
destruct(seq_done _ _ _ _ Rest)as(s6 & Ch & Tail).
pose proof(reached_child _ _ _ _ _ _ At5(seq_left_run _ _ _))as AtC.
assert(Site:ins_choice_site ins_choice=true)by(vm_compute;reflexivity).
destruct(reached_choice_aligned start s5 ins_choice hp M B Site AtC(proj1 Pool))as(HAl & _).
destruct(choice_row start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch)
as(hp' & more & ks & r & P6 & Q6 & G6 & U6 & O6 & R6 & L6 & Fr & Kp & Chs).
destruct(seq_done _ _ _ _ Tail)as(s7 & Wp & Rot).
pose proof Pool as(_ & _ & _ & _ & _ & _ & Blk & _).
assert(Par:slot<>n2w 0 ->exists parent,more parent /\child_slot_of ks parent slot /\r<>parent).
{ intros Nz;destruct Cur as[Z|(par & Ip & Cs & Np)];[contradiction|].
destruct(O6 par Ip)as(Mp & Kq);exists par;split;[exact Mp|split;[unfold child_slot_of in *;rewrite Kq;exact Cs|]].
destruct Fr as[->|Fr];[exact Np|].
intro E0;subst r;pose proof(proj1 Blk par Ip);pose proof(trie_minimum_block(kinds par));lia. }
assert(Sl6:has_word s6(strlit "slot")slot)by(apply Kp;[now left|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Sl])]).
assert(Rs6:has_word s6(strlit "result")res)by(apply Kp;[now right|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Rs])]).
pose proof(write_parent_cells s6 s7 h hp' out sec more ks slot r P6 Sl6 R6 Par Wp)as Cells.
intros w Small Apart.
assert(Same6:memory s6 w=memory s w)by(exact(choice_older_words start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch w Small Apart)).
assert(Same7:memory s7 w=memory s6 w).
{ destruct(classic(memory s7 w=memory s6 w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;destruct(Cells w Ne)as(n & In & L & R);destruct(U6 n In)as[Was|Above];[|lia].
exists n;destruct(O6 n Was)as(_ & Eq);rewrite Eq in R;auto. }
lazymatch type of Rot with evaluate(_,_)=(None,?last)=>change(memory last w=memory s w);
pose proof(pure_frame rotate_cursor ltac:(vm_compute;reflexivity) s7 last None
(eq_trans(evaluate_code_invariant _ _ _ _ Wp)(eq_trans(evaluate_code_invariant _ _ _ _ Ch)(path_code _ _ (proj1 M) _ _ AtC))) Rot)as Eq;
rewrite(f_equal (@memory 64 F)Eq:memory last=memory s7),Same7;exact Same6 end.
Qed.
Theorem insertion_loop_older_words {F}(start:state 64 F) h out sec lo key klen vp vn:
mapped start ->base_addr start=n2w sourceBase ->
forall s t hp live kinds level node slot res,reached QG.entry_call start(While descent_guard insert_row)s ->
ins_inv s h hp out sec live kinds lo key klen level vp vn node slot res ->has_word s(strlit "go")(n2w 1) ->
evaluate(While descent_guard insert_row,s)=(None,t) ->forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds level node slot res At Inv Go E w Small Apart.
assert(G:eval s descent_guard=Some(ValWord(n2w 1)))by(cbn[descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start insert_row(dec_clock s))
by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof Site as Site';pose proof Row as Row';rewrite insert_row_shape in Site',Row'.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
pose proof(insertion_row_older_words start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row' w Small Apart)as Same.
destruct(ins_row_step start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row')
as[Done|(hp' & more & ks & n' & sl' & lv' & rs' & Inv' & Gr & Go')].
+ pose proof Done as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Gz).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Gz;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exact Same.
+ assert(Next:reached QG.entry_call start(While descent_guard insert_row)u)
by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
change(memory u w=memory s w)in Same;rewrite <-Same;apply(IH(clock u)ltac:(lia)u eq_refl t hp' more ks lv' n' sl' rs' Next Inv' Go' E w).
* destruct Gr as(Rise & _);lia.
* intros(n & In & L & R);destruct Gr as(_ & Old & Born);destruct(Born n In)as[Was|Above];[|lia].
apply Apart;exists n;destruct(Old n Was)as(_ & Eq);rewrite Eq in R;auto.
Qed.
End QdcY.

Module QdcZ.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa QmP Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import Q2V Qs4 QMX.
Import Q2c QHf Q0u QS9 Q8v Q6K.
Import QIk QQr Q5u QOK Q7c Q2H Q8O.
Import QFt Q5K Qdj.
Import Q9K Q93 Q9J Q9g Q80 Q9f Q5h.
Import QabC QuI QQ4 QJv.
Import QacL QAw QaA Q53.
Import QaeC Q4a Q82 Qci.
Import Qaco QaeR QabD Q3Q Q5I Qh9 Qag.
Import alignment.
Import Qud QvE QQ4 Qh9 QabD QAw Qom QaM4 QsH QIk QOK Qanf.
Import Qa97 QHf Qaf.
Import QaEf QaMh Q82 Qat QJ3 Qes Q4a Q53 QcL QaQu Qa6 Qbfk QaWs Qu6 Qad.
Import Q5h QUk Qbho Qa96 Qbmk.
Import Qab2 Qvp Q0W Qer.
Import Qbml QkM QpJ Qs4 Qatc QeB Qbje Qln Qa4d Qa6M Qats QaY6 Qbfj QakJ QaC QeR.
Import Qbu1 Qbyg Qbjw Qbmj QbQ QhJ Quu.
Import Q5I Q3Q Ql0 Qme Qab QU Qarb Qau QxY.
Import Qbyh QaiD Qff Qje QgJ Qaez QaZ QaB Qba QacM QcR.

Import Qa1E QdcY Qaii Qats Q2H Qaja QXl QIt QZ.
Import QaOE QaT Qes.
 
Theorem insert_body_older_words {F}(start s t:state 64 F) h hp out sec live kinds lo key klen level vp vn node ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__mpt_insert_node)s ->
choice_pre s h hp out sec live kinds lo key klen level vp vn node ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At Pre Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
pose proof Pre as(Pool & Paths & V & Ks & Le & K & Kl & Lv & Vp & Vn & N & Lc).
assert(We:forall k w,k<>strlit "result" ->k<>strlit "slot" ->k<>strlit "go" ->has_word s k w ->has_word entry k w).
{ intros k w X1 X2 X3 W;unfold entry.
apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;[congruence|exact W]]]. }
assert(Inv:ins_inv entry h hp out sec live kinds lo key klen level vp vn node(n2w 0)(n2w 0)).
{ split;[|split;[|split;[|split]]].
- split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[apply We;[discriminate|discriminate|discriminate|exact K]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Kl]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Lv]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vp]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vn]|].
split;[apply We;[discriminate|discriminate|discriminate|exact N]|exact Lc].
- unfold entry;apply bind_other;[discriminate|apply bind_same].
- unfold entry;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]].
- now left.
- now left. }
assert(Go:has_word entry(strlit "go")(n2w 1))by(unfold entry;apply bind_same).
destruct(ins_loop start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0) Site Inv Go Loop)
as(hp' & more & ks & r & P & Q & Gr & R & L & _).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->).
exact(insertion_loop_older_words start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0) Site Inv Go Loop).
Qed.
Theorem insert_call_older_words {F}(start s t:state 64 F) h hp out node sec live kinds key len vp vn region:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->witness_path_graph_at s h hp out node sec live kinds ->
FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->
witness_paths s(w2n hp)region live kinds ->path_fresh_floor region<=w2n key ->aligned 3 key ->graph_key_buffer s(w2n hp)live kinds key len ->
has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->setter_value hp h kinds live vp vn ->
evaluate(insert_set_call,s)=(None,t) ->
forall w,w2n w<w2n hp ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros M B At H Old G Pair Region KLo KAl Buf P0 L0 Sv E.
destruct G as(Hp & Out & Room & Low & Above & Apart & Blocks & Floor & Mem & Handle & Valid & SP & PA).
destruct Handle as(_ & Sec).
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Hw:has_word entry(strlit "node")node /\has_word entry(strlit "key")key /\has_word entry(strlit "klen")len /\
has_word entry(strlit "level")(n2w 0) /\has_word entry(strlit "vptr")vp /\has_word entry(strlit "vlen")vn).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N & K & Kl & Lv & Vp & Vn).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1 & _)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pre:choice_pre entry h hp out sec live kinds region key len(n2w 0)vp vn node).
{ split;[exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec)))))))))|].
split;[exact Region|split;[exact Sv|split]].
- split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply path_allowed_fresh;exact(nibble_cells_above key len _ a KAl KLo Fit Ca)]].
- split;[change(w2n(@n2w 64 0))with 0;lia|].
exact(conj K(conj Kl(conj Lv(conj Vp(conj Vn(conj N Valid)))))). }
exact(insert_body_older_words start entry z h hp out sec live kinds region key len(n2w 0)vp vn node v M B Visit Pre Run).
Qed.
End QdcZ.

Module QcM6.
Import Qdk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbn QJ Qa0 Qbq Qbm QyD QxZ Qud Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnC Qba QaB Qhc QQ Qeh Qnj Qzv Qnm Qvf Qzu Qaj.
Import lemmas.
Import QzJ Qhi QwN Qme Ql0 QcR Qit Qix QiA QgJ.
Import Parameters.
Import QAF Qit QbX QaV Qck QaP Qhi Qan.
Import Qms Qx3 Qix QiA QmB QxL QhA.
Import QAX QBa QA9 Qap QbU QaG QeE QdD Qma QnK Qln QpJ QZ QaN QvX QcJ.
Import Parameters.
Import QmP QiA Qix QAW QA8 Qln QBw Qnr Qit Qax QeR QaB QaM QAk Qnv QbV Qp1.
Import QBE QyU Qeh QBv QBp Qxs Qvp QxY QhJ QaC Qyq Qer.

Import QDO QC8 QDB Qnj Qnm Qnv Qa0 QvE Qhi.
Import QDV QaI.
Import QbX Qay QaV QaF Qbn Qck Qnr.
Import QEd QD2 QEe QCo Qzk QCz QyV QEf Qaa Qms.
Import QEG QnK Qma QtF QeU QaN QcJ.
Import QCt.
Import QEN QJZ.
Import QOB QO4 QOY QJ3 QOJ Qat.
Import QaW QmP.
Import QMX Qa73 Qs4 Qanf.
Import Qa6E.
Import QHf Qbrh Q2H.
Import alignment.
Import QOK QIk QQr QxZ.
Import Qaii Qad Qu6 Qats Qarb Qa4d Qbjv QaIy.
Theorem setter_key_binding_room {F}(start st before:state 64 F)h hp bytes:
(forall hashed,40<=2*key_words hashed bytes) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
has_word st(strlit "m")h ->heap_ptr_at st hp ->has_word st(strlit "klen")bytes ->
child_run setter_body st setter_root_site before ->
exists next,heap_ptr_at before next /\w2n hp+40<=w2n next /\aligned 3 next.
Proof.
intros Size M B Site Hm Hp Klen Edge.
destruct(reached_setter_conversion start st M B Site) as(base & n & Ptr & Lim & K & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
unfold has_word in K,Klen;rewrite Klen in K;injection K as <-.
destruct(trie_key_encoding entry z hp bytes val C Hp Lim En Fit Exec)
as(hashed & More & (_ & Next & _ & _) & _).
exists(heap_next hp(n2w(2*key_words hashed bytes)));split;[exact Next|split;[|apply aligned_align]].
specialize(Size hashed).
lia.
Qed.
End QcM6.

Module QbGa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qaii Qb86 QakJ Qa1E Qb87 Qarb QJ Qaf QG QQ QvX Qms Qa0 QU QN QT QtF QOK Q2H QXl Qaja QaL Qat QaA QaT QaB QaY6 Qaez Qan QmP Qbq QeR Qma QaG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qab QbF9 Qg2 Qad QdcZ Qcvw QcM6 QJZ QIk.
Theorem positive_replay_setter_words {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret bytes:
(bytes=n2w 20 \/bytes=n2w 32) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
has_word s(strlit "klen")bytes ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next,heap_ptr_at t next /\aligned 3 next /\w2n hp+40<=w2n next /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros Width M B At H P L Pnz Lnz Val Graph Gap Room Paths Klen Run.
set(region:=OutsideInterval(key_workspace_end out)(w2n h)end_)in *.
assert(Fit:path_fresh_floor region<=w2n hp).
{ unfold region;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(setter_key_binding_room start s en h hp bytes ltac:(destruct Width as[->| ->];intros [];vm_compute;discriminate || reflexivity) M B At H (proj1 Graph) Klen Edge)as(next0 & Ptr0 & Room0 & AlTop).
pose proof Graph as(_ & Hash & _ & Above & _).
pose proof(setter_binding_older_words start s en h hp out M B At H (proj1 Graph) Hash ltac:(unfold key_workspace_end in Above;lia) Edge)as Older.
destruct(protected_key_binding start s en h hp out root sec live kinds vp vn region M B At H Graph Val Paths Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
pose proof(proj1 Data)as Ptr1;unfold heap_ptr_at in Ptr0,Ptr1;rewrite Ptr1 in Ptr0;injection Ptr0 as <-.
assert(Locs:has_word en(strlit "vptr")vp /\has_word en(strlit "vlen")vn).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _ (proj1 M) _ _ At) Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read)as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(returning_sequence p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:has_word caller(strlit "m")h /\has_word caller(strlit "root")old /\has_word caller(strlit "vptr")vp /\has_word caller(strlit "vlen")vn /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,has_word;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(take_false _ _ _ _ G)in Step.
destruct(witness_insert_set_region start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child).
pose proof(insert_call_older_words start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)as Outside.
destruct(setter_store_trace before endstate h r ret Hret Rret Store)as(Globals & _ & Writes).
destruct(insert_preserves_alignment caller before None (path_mapped _ _ _ _ M Visit)(ex_intro _ top(conj Ptr1 AlTop))Step Logic.I)as(top2 & H2 & Al2).
pose proof(proj1 Pool)as PoolHp;unfold heap_ptr_at in PoolHp;rewrite PoolHp in H2;injection H2 as <-.
exists next;split;[unfold heap_ptr_at;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=Some(ValWord next));rewrite Globals;exact(proj1 Pool)|split;[exact Al2|split;[lia|]]].
intros w Lo Hi Away Clear;change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite Outside by(first[lia|exact Clear]);exact(Older w Lo Hi).
Qed.


Theorem positive_account_setter_words {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
has_word s(strlit "klen")(n2w 20) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next,heap_ptr_at t next /\aligned 3 next /\w2n hp+40<=w2n next /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
exact(positive_replay_setter_words start s t h hp out root sec live kinds vp vn end_ ret (n2w 20)(or_introl eq_refl)).
Qed.
End QbGa.

Module QbU6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbrB QbGa QbF8 QbF7 Qg2 QbF9 Qa8i QbbR QaY7 QbjA QboL QaJd QaJb QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr Qa1E Qbjv QtF Qarb QboJ QbBT.
Import Qms Qap.
Theorem trie_update_framed_rows {F}(s t:state 64 F)h hp next out root r sec live kinds more ks p ret:
witness_path_graph_at s h hp out root sec live kinds ->witness_path_graph_at t h next out r sec more ks ->
ins_grown hp live kinds next more ks ->replay_path_origins s t hp live kinds more ks ->
aligned 3 next ->w2n hp+24<=w2n next ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
(forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w) ->
forall row,truncate_row s hp row ->key_workspace_end out<=w2n(table_address row) ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w) ->
truncate_row t next row /\forall w,replay_trie_cells t h next r sec more ks w ->table_cell_away next row w.
Proof.
intros G End Grow Origin AlEnd Space Run Words row Row Early Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);split.
- apply(replay_cache_segment_frame s t hp row next Row (proj1 Grow) D Byte).
intros b n w Seg C;destruct(replay_segment_interval s hp row b n w(proj1 Row)Seg C)as(Low & High).
assert(Off:~replay_trie_cells s h hp root sec live kinds w)by(intro It;exact(cache_segment_excludes_packet hp row w b n(Away w It)Seg C)).
apply Words;[lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(cache_segment_outside_live s h hp root sec live kinds row b n w);[destruct G as(_ & _ & _ & _ & _ & _ & Blocks & _);exact Blocks|exact Away|exact Seg|exact C]].
- apply(insertion_cache_cells s t h hp next out root r sec live kinds more ks row hp (proj1 Row) ltac:(pose proof G as(_ & _ & Hroom & Floor & _);unfold key_workspace_end in Floor;change(w2n sponge_frontier)with 2701132496 in Floor;lia) (N.le_refl _) ltac:(lia) AlEnd End Grow Origin Away).
Qed.
End QbU6.

Module QbU7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Parameters.
Import Qaii Qb86 QakJ Qa1E Qb87 Qarb QJ Qaf QG QQ QvX Qms Qa0 QU QN QT QtF QOK Q2H QXl Qaja QaL Qat QaA QaT QaB QaY6 Qaez Qan QmP Qbq QeR Qma QaG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6g Qa8h Qdk.
Import Qcvw QJZ QIk.
Import lemmas.
Import QcM6 Qad Qbmi Qbjv QaIy Qats.
Theorem zero_setter_path_origins {F}(start s t:state 64 F)h hp out root sec live kinds end_ ret low:
has_word s(strlit "klen")(n2w 20) ->
key_workspace_end out<=low ->low<=w2n hp ->
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")(n2w 0) ->has_word s(strlit "vlen")(n2w 0) ->
witness_path_graph_at s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths s(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval low (w2n h)end_)more ks /\
ins_grown hp live kinds next more ks /\w2n hp+40<=w2n next /\replay_path_origins s t hp live kinds more ks /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w.
Proof.
intros Klen FloorBound Below M B Sites At H P L Graph Gap Room Paths Run.
set(region:=InheritedOrFresh (w2n hp)(fun x=>witness_path_cells s live kinds(n2w x))).
assert(Origin:witness_paths s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:path_fresh_floor region<=w2n hp).
{ unfold region;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(returning_binding_route _ _ _ _ _ _ _ _ Run)as(en & last & Edge & Tail & ->).
destruct(setter_key_binding_room start s en h hp (n2w 20) ltac:(intros [];vm_compute;discriminate || reflexivity) M B At H (proj1 Graph) Klen Edge)as(top0 & Top0 & Big & Al0).
pose proof Graph as(_ & Hash & _ & Above & _).
pose proof(setter_binding_older_words start s en h hp out M B At H (proj1 Graph) Hash ltac:(unfold key_workspace_end in Above;lia) Edge)as Older.
destruct(protected_key_binding start s en h hp out root sec live kinds (n2w 0) (n2w 0) region M B At H Graph (zero_setter hp h kinds live) Origin Fit Edge)
as(Hm & top & len & Data & Value & Key & Fresh & Al & Buf & Grow & Region).
pose proof(proj1 Data)as Top1;unfold heap_ptr_at in Top0,Top1;rewrite Top1 in Top0;injection Top0 as <-.
assert(Locs:has_word en(strlit "vptr")(n2w 0) /\has_word en(strlit "vlen")(n2w 0)).
{ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path (path_code _ _ (proj1 M) _ _ At) Edge)as(pc & ls & rt & val & z & _ & _ & ->). unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr & Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & endstate & Read & Rest & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2 & z & Read2 & _ & Parent & _).
rewrite Read in Read2;injection Read2 as <-.
destruct(setter_root_read en v Read)as(handle & old & Handle & Cell & ->).
unfold has_word in Handle;rewrite Hm in Handle;injection Handle as <-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _);exact R. }
rewrite Cell in Stored;injection Stored as <-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in *;destruct(returning_sequence p q caller endstate ret eq_refl Rest)as(before & Step & Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:has_word caller(strlit "m")h /\has_word caller(strlit "root")old /\has_word caller(strlit "vptr")(n2w 0) /\has_word caller(strlit "vlen")(n2w 0) /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,has_word;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah & Ar & Ap & An & Ak).
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,caller)=(None,before))in Step;
assert(G:eval caller guard=Some(ValWord(n2w 1)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(take_true _ _ _ _ G)in Step.
destruct(witness_delete_set_region_framed start caller before h top out old sec live kinds hp len region M B Sites Visit Ah Ar Data Ak Region ltac:(lia) Fresh Al Buf Step)
as(r & Hret & Rret & next & more & ks & Pool & New & (Rise & Same & Born) & Child & Outside).
assert(Zone:witness_paths before(w2n next)(OutsideInterval low (w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Newer].
- rewrite n2w_w2n in Was;destruct Was as(oldnode & oldkey & oldlen & WA & WK & WP & WL & WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply path_allowed_fresh;cbn[path_fresh_floor];destruct Graph as(_ & _ & _ & Low & _);lia. }
destruct(publish_updated_floor_region before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool Zone Child Gap Store)as(Done & Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|split;[|]]].
2:{ split;[lia|]. split.
2:{ intros w Lo Hi Away Clear;destruct(setter_store_trace before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite (Outside w ltac:(lia) Clear);exact(Older w Lo Hi). }
destruct Pool as(_ & _ & _ & _ & _ & Apart & Blocks & _).
destruct(setter_store_trace before endstate h r ret Hret Rret Store)as(_ & _ & Writes).
assert(Change:writes_within(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:disjoint_cells(cells(witness_memory h next ks more))(fun a=>a=h)).
{ intros a(n & In & Lower & Upper) ->;destruct(Apart n In);lia. }
pose proof(frame_path_region before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n & k & l & In & K & Pk & Ln & Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated];
[rewrite n2w_w2n in Was;now left|now right]. }

split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End QbU7.

Module Qb9g.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcg QbR Qgh QgV Qcx Qay QaN QQ QJ QU QN QT Qbhp Qao.
Open Scope N_scope.
Local Abbreviation setter:=(function_body guestFn_mpt_set).
Local Example marked_setter:check_marks [] setter=true /\writes_other_heap setter=true /\excludes_site mem_init_mark after_memory_init setter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem returning_trie_setter_frontier {F}(s t:state 64 F) args body ls rt ret low:
code s=guest_table ->allocated_through low(globals s) ->QJ.entry_call s(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof.
intros C Init (vs & _ & Lookup & _) Run.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C ProofBatch0064.Qbhp.setter_decl Lookup)as ->.
destruct marked_setter as(K & Pure & No).
exact(returning_marked_heap_floor setter (set_locals ls(dec_clock s)) t low ret C K Pure No Init Run).
Qed.
End Qb9g.

Module QbU8.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import QQ Qb9g QxL QbR QcB QhL QaP Qcx Qan QJ Qaf QG QU QN QT Qms.
Open Scope N_scope.
Theorem reached_setter_return_heap {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->heap_in_range t.
Proof.
intros M B At Run;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(eq_trans(path_base_address _ _ _ _ At)B)as Bs.
pose proof(setter_site_heap start s setter_body M B eq_refl At)as Init.
destruct Qb9g.marked_setter as(Marks & Pure & _).
assert(Rel:releases_in_range_from setter_body s 0).
{ apply(all_release_values_valid setter_body s C Marks);intros lower Old key sh tail st Visit Low.
exact(reached_heap_observer setter_body s lower C Bs Old Init Pure _ st Visit eq_refl Low). }
exact(heap_run_post setter_body s 0 C Bs Rel (setter_body,s)(reached_root _ _)Pure _ t Run Logic.I (N.le_0_l _)Init).
Qed.
End QbU8.

Module Qb1s.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbrB QbGa QbF8 QbF7 Qg2 QbF9 Qa8i QbbR QaY7 QbjA QboL QaJd QaJb QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr Qa1E Qbjv QtF Qarb QboJ QbBT.
Import Qms Qap.
Import QbU6 QbU7 QbU8 Qdk.
Theorem account_setter_framed_graph {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->has_word s(strlit "klen")(n2w 20) ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\setter_value hp h kinds live vp vn)) ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))more ks /\
ins_grown hp live kinds next more ks /\replay_path_origins s t hp live kinds more ks /\
(forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w) /\
forall row,truncate_row s hp row ->key_workspace_end out<=w2n(table_address row) ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w) ->
truncate_row t next row /\forall w,replay_trie_cells t h next r sec more ks w ->table_cell_away next row w.
Proof.
intros M B Sites At H P L K Cases G Paths Run;pose proof G as(Hp & _ & Room & Floor & _).
assert(Answer:exists next r more ks,witness_path_graph_at t h next out r sec more ks /\
witness_paths t(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))more ks /\
ins_grown hp live kinds next more ks /\w2n hp+40<=w2n next /\replay_path_origins s t hp live kinds more ks /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory t w=memory s w).
{ destruct Cases as[(-> & ->)|(PN & LN & Val)].
- exact(zero_setter_path_origins start s t h hp out root sec live kinds (w2n h+16) ret _ K (N.le_refl _) ltac:(lia) M B Sites At H P L G ltac:(lia) Room Paths Run).
- destruct(positive_setter_path_origins start s t h hp out root sec live kinds vp vn (w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths Run)as(next & r & more & ks & End & Zone & Grow & Origin).
destruct(positive_account_setter_words start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths K Run)as(top & Ht & Al & Size & Words).
pose proof(proj1 End)as Final;unfold heap_ptr_at in Ht,Final;rewrite Final in Ht;injection Ht as <-.
exists next,r,more,ks;exact(conj End(conj Zone(conj Grow(conj Size(conj Origin Words))))). }
destruct Answer as(next & r & more & ks & End & Zone & Grow & Size & Origin & Words).
destruct(reached_setter_return_heap start s t ret M B At Run)as(top & Ht & _ & _ & Al).
pose proof(proj1 End)as Final;unfold heap_ptr_at in Final;rewrite Final in Ht;injection Ht as <-.
exists next,r,more,ks;split;[exact End|split;[exact Zone|split;[exact Grow|split;[exact Origin|split;[exact Words|]]]]].
exact(trie_update_framed_rows s t h hp next out root r sec live kinds more ks setter_body ret G End Grow Origin Al ltac:(lia) Run Words).
Qed.
End Qb1s.

Module Qci8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qarb Qa8i QbPv QaY7 QbbR QaJc QbbO Qb84 Qb1p QcJ Qap QhY Qb9a QaHb QakJ QHf Qaii QaJb QaJd Qb0 QtF.
Local Opaque evaluate guest_table.
Theorem allocated_account_contents {F}(s t last:state 64 F)cache h hp out root sec row live kinds region key a als art val xs body ls rt ret:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
table_address row=cache ->table_bytes row=20 ->truncate_row s hp row ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w) ->
w2n out+32<=w2n cache ->
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var key val(set_locals(locals s)t)in
List.nth_error xs 4=Some(Var Local key) ->
QJ.entry_call bound(strlit "encode_account")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
val=ValWord hp /\truncate_row last (heap_next hp(n2w 128))row /\
witness_path_graph_at last h (heap_next hp(n2w 128))out root sec live kinds /\witness_paths last(w2n(heap_next hp(n2w 128)))region live kinds /\
(forall w,replay_trie_cells last h (heap_next hp(n2w 128))root sec live kinds w ->table_cell_away (heap_next hp(n2w 128))row w) /\
exists bytes,1<=bytes<=110 /\ret=ValWord(n2w bytes) /\setter_value (heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al Addr Size Row G Paths Apart Early Alloc Run bound Arg Enter Enc.
destruct(allocated_account_region s t last h hp out root sec live kinds key a als art val xs body ls rt ret region
C Lim Al G Paths Alloc Run Arg Enter Enc)as(Ptr & Graph & Zone & Payload).
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ C Alloc ProofBatch0064.QbbO.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s)) t _ val C Narg Run)
as(old & Hp & Grow & _ & V & Mem & Glob).
rewrite Ptr in V;injection V as <-.
assert(Cb:code bound=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(checked_scalar_call_argument bound _ xs body ls rt _ _ _ 4%nat _ _ Cb Enter ProofBatch0064.QbbO.account_decl eq_refl Arg)
as(dst & -> & Ev & Dst).
change(FLOOKUP(locals s |+ (key,val))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[rewrite Ptr in Ev;injection Ev as <-|contradiction].
assert(Hash:FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord out)).
{ unfold bound;cbn[set_var set_locals globals];rewrite Glob,FLOOKUP_UPDATE;exact(proj1(proj2 G)). }
assert(Room:w2n hp+134<=dimword 64)by(assert(w2n heap_limit+134<dimword 64)by(vm_compute;reflexivity);lia).
destruct(returning_account_encoder_frame(set_locals ls(dec_clock bound))last hp ret Cb Dst Room
ltac:(intros ptr Found;change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr))in Found;rewrite Hash in Found;injection Found as <-;pose proof(w2n_lt cache);lia) Enc)as(buf & Buf & _ & Words).
change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord buf))in Buf;rewrite Hash in Buf;injection Buf as <-.
assert(Old:forall w,w2n out+32<=w2n w ->w2n w+8<=w2n hp ->memory last w=memory s w).
{ intros w L R;rewrite Words by(first[left;lia|right;lia]);exact(f_equal(fun m=>m w)Mem). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Enc)as(D2 & _ & Byte2 & _).
pose proof(Grow Lim)as Rise.
split;[exact Ptr|split;[|split;[exact Graph|split;[exact Zone|split;[|exact Payload]]]]].
- apply(replay_cache_segment_frame s last hp row (heap_next hp(n2w 128)) Row ltac:(lia) (eq_trans D2 D)(eq_trans Byte2 Byte)).
intros b n w Seg Cell;destruct(replay_segment_interval s hp row b n w(proj1 Row)Seg Cell);apply Old;rewrite ?Addr in *;lia.
- intros w In;apply(away_cell_later hp (heap_next hp(n2w 128)) row w ltac:(lia)),Apart.
pose proof G as(_ & _ & _ & _ & _ & _ & Blocks & _).
refine(same_graph_cells s last h hp _ root sec live kinds Blocks _ w In).
intros x Cell;destruct(graph_word_range s h hp out root sec live kinds x G Al(or_introl Cell));apply Old;unfold key_workspace_end in *;lia.
Qed.
End Qci8.

Module QbbS.
Import QtF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbjA QboM Qa1F Qbrz QqA QbF5 Qap QcJ QbN Qai QaHb QakJ QHf Qaii QaJb QaJd QaJc Qbhn Qao.
Import QcvM.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition account_replay_graph {F}(s:state 64 F)cache roots (upper:word 64) h out sec:Prop:=
exists hp r peer root live kinds,table_address r=cache /\table_address peer=roots /\table_bytes r=20 /\table_bytes peer=20 /\apart_from(instance_segments peer)r /\
truncate_row s hp r /\truncate_row s hp peer /\witness_path_graph_at s h hp out root sec live kinds /\
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
w2n upper<=w2n h /\(forall n,live n ->w2n upper<=w2n n) /\
forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp r w /\table_cell_away hp peer w.
Theorem constructor_opens_account_replay_graph {F}(start en s t:state 64 F)cache roots (upper:word 64) protect site args pc ls rt ret ws hp lo hi:
w2n upper<=w2n cache ->mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n ws+8<=w2n hp ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->replay_registry_interval en ws hi s ->
replay_table_pair cache roots protect s ->reached replay en site s ->calls_here site(strlit "mpt_from_witness")args ->
QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists h out,ret=ValWord h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
account_replay_graph t cache roots upper h out(n2w 1).
Proof.
intros U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval
(fence & row & peer & Ptr & Bound & A & D & Z & Sz & Row & Peer & Apart & _) At Here Enter Run.
destruct(constructor_separates_replay_tables start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)
as(h & out & root & live & kinds & Value & Hash & Graph & Paths & Nodes & Rows).
assert(Low:w2n upper<=w2n fence).
{ rewrite <-A in U;destruct(proj1 Row)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);lia. }
destruct(reached_replay_constructor_frontier start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)
as(h2 & scratch & rr & ll & ks & V & _ & _ & _ & Rise & _).
rewrite Value in V;injection V as <-.
destruct(Rows row Row)as(New & Away);destruct(Rows peer Peer)as(Next & Fresh).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(heap_next h(n2w 16)),row,peer,root,live,kinds;split;[exact A|];split;[exact D|];split;[exact Z|];split;[exact Sz|];split;[exact Apart|];split;[exact New|split;[exact Next|split;[exact Graph|split;[exact Paths|split;[lia|split;[intros n In;specialize(Nodes n In);lia|auto]]]]]].
Qed.
End QbbS.

Module QbPx.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qarb Qa8i QbPv QaY7 QbbR QaJc QbbO Qb84 Qb1p QcJ Qap QhY Qb9a QaHb QakJ QHf Qaii QaJb QaJd Qb0 QtF.
Local Opaque evaluate guest_table.
Import Qci8 QbbS.
Definition account_graph_contents {F}(s:state 64 F)cache roots (upper:word 64) h out sec hp r peer root live kinds:Prop:=
table_address r=cache /\table_address peer=roots /\table_bytes r=20 /\table_bytes peer=20 /\apart_from(instance_segments peer)r /\
truncate_row s hp r /\truncate_row s hp peer /\witness_path_graph_at s h hp out root sec live kinds /\
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
w2n upper<=w2n h /\(forall n,live n ->w2n upper<=w2n n) /\
forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp r w /\table_cell_away hp peer w.
Theorem allocated_account_tables_and_value {F}(s t last:state 64 F)cache roots upper h hp out root sec row peer live kinds key a als art val xs body ls rt ret:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
table_address row=cache ->table_address peer=roots ->table_bytes row=20 ->table_bytes peer=20 ->apart_from(instance_segments peer)row ->truncate_row s hp row ->truncate_row s hp peer ->
w2n (upper:word 64)<=w2n h ->(forall n,live n ->w2n upper<=w2n n) ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w /\table_cell_away hp peer w) ->
w2n out+32<=w2n cache ->w2n out+32<=w2n roots ->
QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var key val(set_locals(locals s)t)in
List.nth_error xs 4=Some(Var Local key) ->
QJ.entry_call bound(strlit "encode_account")xs body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
val=ValWord hp /\account_graph_contents last cache roots upper h out sec (heap_next hp(n2w 128))row peer root live kinds /\
exists bytes,1<=bytes<=110 /\ret=ValWord(n2w bytes) /\setter_value (heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al A B Z Sz AD R Q Base Nodes G Paths Apart Cmin Rmin Alloc Run bound Arg Enter Enc.
destruct(allocated_account_contents s t last cache h hp out root sec row live kinds _ key a als art val xs body ls rt ret C Lim Al A Z R G Paths
(fun w In=>proj1(Apart w In))Cmin Alloc Run Arg Enter Enc)as(Ptr & New & Graph & Zone & Sep & Payload).
destruct(allocated_account_contents s t last roots h hp out root sec peer live kinds _ key a als art val xs body ls rt ret C Lim Al B Sz Q G Paths
(fun w In=>proj2(Apart w In))Rmin Alloc Run Arg Enter Enc)as(_ & Updated & _ & _ & Away & _).
split;[exact Ptr|split;[|exact Payload]].
unfold account_graph_contents;split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Updated|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;exact(conj(Sep w In)(Away w In)).
Qed.
End QbPx.

Module Qci9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbrB QbGa QbF8 QbF7 Qg2 QbF9 Qa8i QbbR QaY7 QbjA QboL QaJd QaJb QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr Qa1E Qbjv QtF Qarb QboJ QbBT.
Import Qms Qap.
Import QbU6 QbU7 QbU8 Qdk.
Import Qb1s QbPx QbbS.
Theorem account_setter_owns_both_rows {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret cache roots upper row peer:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->has_word s(strlit "klen")(n2w 20) ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\setter_value hp h kinds live vp vn)) ->
key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->account_graph_contents s cache roots upper h out sec hp row peer root live kinds ->
evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
account_replay_graph t cache roots upper h out sec /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n upper ->memory t w=memory s w.
Proof.
intros M B Sites At H P L K Cases Cfloor Rfloor (A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart) Run.
destruct(account_setter_framed_graph start s t h hp out root sec live kinds vp vn ret M B Sites At H P L K Cases G Paths Run)
as(next & r & more & ks & End & Zone & Grow & Origin & Words & Fr).
destruct(Fr row R ltac:(now rewrite A)(fun w In=>proj1(Apart w In)))as(New & Left).
destruct(Fr peer Q ltac:(now rewrite D)(fun w In=>proj2(Apart w In)))as(Peer & Right).
pose proof G as(_ & _ & Room & _).
split.
- exists next,row,peer,r,more,ks;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact End|split;[exact Zone|split;[exact Base|split;[|intros w In;exact(conj(Left w In)(Right w In))]]]]]]]]]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
- intros w Floor Hi;apply Words;try lia;[intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia].
Qed.
End Qci9.

Module Qb9h.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaDL Qa8f QbPw.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition marker(p:prog 64):=match p with
|Seq (Assign Local i (Const n)) (Seq (While _ (DecCall k _ _ _ _)) _)=>bool_decide(k=strlit "s2")
|_=>false end.
Local Definition make(p:prog 64):=match p with
|DecCall key One f _ _=>bool_decide(key=strlit "state_mpt") &&bool_decide(f=strlit "mpt_from_witness")|_=>false end.
Local Definition parent(p:prog 64):=match p with
|Seq l r|If _ l r=>negb(marker l||marker r)
|While _ b|Dec _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(marker b)
|DecCall _ _ _ _ b=>negb(marker b)||make p
|_=>true end.
Local Example parents_checked:marker account_tail=true /\ marker replay=false /\forallb parent(subs replay)=true /\
List.filter make(subs replay)=[account_constructor].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem account_tail_parent {F}(en caller:state 64 F):
lreach replay en account_tail caller -> exists s,lreach replay en account_constructor s /\lchild account_constructor s account_tail caller.
Proof.
intros Path;remember account_tail as target eqn:T in Path.
destruct parents_checked as(M & Root & Check & Unique).
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
exists s;assert(Good:make p=true).
{ pose proof(proj1(forallb_forall _ _) Check p(lreach_sub _ _ _ _ Prior))as E.
remember account_tail as tgt eqn:Target in Edge;assert(H:marker tgt=true)by congruence.
destruct Edge;cbn[parent]in E;try rewrite H in E;try discriminate;try congruence.
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];congruence].
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];destruct(negb _)in H;congruence].
cbn[negb orb]in E;exact E. }
assert(In:List.In p(List.filter make(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact Good]).
rewrite Unique in In;destruct In as[<-|[]];auto.
Qed.
End Qb9h.

Module QbBV.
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
Import Qb9h QaDL QbbS Qauh Qaii Qae QakJ QtF QaJb QaJd Qb0 Qar Qac Qap QcJ QbN Qai QqA QajU Qad QJ Qaf Qa9 QQ QG QU QN QT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QbbS.
Lemma account_replay_graph_frame {F}(s t:state 64 F)cache roots upper h out sec:
state_frame t=state_frame s ->account_replay_graph s cache roots upper h out sec ->account_replay_graph t cache roots upper h out sec.
Proof.
intros Frame(hp & row & peer & root & live & kinds & A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart).
exists hp,row,peer,root,live,kinds;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(truncate_row_frame s t hp row Frame R)|split;[exact(truncate_row_frame s t hp peer Frame Q)|]]]]]]].
change(witness_path_graph_at(state_frame t)h hp out root sec live kinds /\witness_paths(state_frame t)(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
w2n upper<=w2n h /\(forall n,live n ->w2n upper<=w2n n) /\forall w,replay_trie_cells(state_frame t)h hp root sec live kinds w ->table_cell_away hp row w /\table_cell_away hp peer w).
rewrite Frame;exact(conj G(conj Paths(conj Base(conj Nodes Apart)))).
Qed.
Theorem account_tail_from_constructor_history {F}(start en s:state 64 F)cache roots upper ws lo hi protect:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->lreach replay en account_tail s ->
(forall caller,lreach replay en account_constructor caller ->clock s<clock caller ->replay_registry_interval en ws hi caller /\replay_table_pair cache roots protect caller) ->
exists h out,has_word s(strlit "state_mpt")h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\account_replay_graph s cache roots upper h out(n2w 1).
Proof.
intros M B P S Outer U Floor Space H Lim Fit Hi Ws Layout Visit Hist.
destruct(account_tail_parent en s Visit)as(caller & Earlier & Edge).
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;
inversion Edge;subst;
match goal with Enter:QJ.entry_call caller _ _ ?pc ?ls ?rt, Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>
assert(Time:clock t<clock caller)by(destruct Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_locals]in *;lia);
destruct(Hist caller Earlier Time)as(Reg & Pair);
destruct(constructor_opens_account_replay_graph start en caller t cache roots upper protect account_constructor args pc ls rt ret ws cache lo hi
U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair (lreach_reached _ _ _ _ Earlier)(conj eq_refl eq_refl) Enter Run)as(h & out & -> & Hash & Own) end.
exists h,out;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Hash|apply(account_replay_graph_frame u);[reflexivity|exact Own]]].
Qed.
End QbBV.

Module QcM7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbrB QbGa QbF8 QbF7 Qg2 QbF9 Qa8i QbbR QaY7 QbjA QboL QaJd QaJb QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr Qa1E Qbjv QtF Qarb QboJ QbBT.
Import Qms Qap.
Import QbU6 QbU7 QbU8 Qdk.
Import Qb1s QbPx QbbS.
Import Qci9 Qbdt QjT QbBV.
Theorem account_setter_call_both_rows {F}(start caller last:state 64 F) args body ls rt ret kind h hp out root sec live kinds vp vn cache roots upper row peer:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->
List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) ->
(exists e,List.nth_error args 3=Some e /\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e /\eval caller e=Some(ValWord vn)) ->
has_word caller(strlit "state_mpt")h ->
((vp=n2w 0 /\vn=n2w 0) \/(vp<>n2w 0 /\vn<>n2w 0 /\setter_value hp h kinds live vp vn)) ->
key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->account_graph_contents caller cache roots upper h out sec hp row peer root live kinds ->
QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
account_replay_graph last cache roots upper h out sec /\forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At Arg0 Arg2 (ep & Arg3 & E3) (el & Arg4 & E4) H Cases Cmin Rmin Contents Enter Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qbdt.setter_decl eq_refl Arg0)as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.Qbdt.setter_decl eq_refl Arg2)as(len & _ & Size & K).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.Qbdt.setter_decl eq_refl Arg3)as(ptr & _ & Ptr & P).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qbdt.setter_decl eq_refl Arg4)as(value & _ & Len & L).
change(has_word caller(strlit "state_mpt")handle)in Handle;unfold has_word in Handle,H;rewrite H in Handle;injection Handle as <-.
injection Size as <-;rewrite E3 in Ptr;injection Ptr as <-;rewrite E4 in Len;injection Len as <-.
set(st:=set_locals ls(dec_clock caller)).
destruct Contents as(A & D & Z & Sz & AD & R & Q & G & Paths & Base & Nodes & Apart).
assert(Input:account_graph_contents st cache roots upper h out sec hp row peer root live kinds).
{ unfold account_graph_contents;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(truncate_row_frame caller st hp row eq_refl R)|split;[exact(truncate_row_frame caller st hp peer eq_refl Q)|exact(conj G(conj Paths(conj Base(conj Nodes Apart))))]]]]]]]. }
exact(account_setter_owns_both_rows start st last h hp out root sec live kinds vp vn ret cache roots upper row peer M B Sites
(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)) Hm P L K Cases Cmin Rmin Input Run).
Qed.
End QcM7.

Module Qdc0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbrB QbGa QbF8 QbF7 Qg2 QbF9 Qa8i QbbR QaY7 QbjA QboL QaJd QaJb QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr Qa1E Qbjv QtF Qarb QboJ QbBT.
Import Qms Qap.
Import QbU6 QbU7 QbU8 Qdk.
Import Qb1s QbPx QbbS.
Import Qci9 Qbdt QjT QbBV.
Import QcM7 QaDL.
Import Qf3.
Theorem account_delete_both_rows {F}(start caller last:state 64 F)cache roots upper h out sec:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start account_delete_site caller ->
has_word caller(strlit "state_mpt")h ->key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->
account_replay_graph caller cache roots upper h out sec ->evaluate(account_delete_site,caller)=(None,last) ->
account_replay_graph last cache roots upper h out sec /\forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At H C R (hp & row & peer & root & live & kinds & Contents) Run.
destruct(call_none _ _ _ _ Run)as(pc & ls & rt & ret & fin & Enter & Exec & ->).
set(args:=[Var Local(strlit "state_mpt");Var Local(strlit "addr3");Const(n2w 20);Const(n2w 0);Const(n2w 0)]:list(exp 64)).
destruct(account_setter_call_both_rows start caller fin args pc ls rt ret (Some(None,None)) h hp out root sec live kinds (n2w 0)(n2w 0) cache roots upper row peer M B Sites At eq_refl eq_refl
(ex_intro _ (Const(n2w 0)) (conj eq_refl eq_refl)) (ex_intro _ (Const(n2w 0)) (conj eq_refl eq_refl)) H (or_introl(conj eq_refl eq_refl)) C R Contents Enter Exec)as(Graph & Words).
split;[apply(account_replay_graph_frame fin);[reflexivity|exact Graph]|exact Words].
Qed.
End Qdc0.

Module Qcja.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbBU Qa8f QaDL QaWt Qa6N Qa1D QbPs Qad QaSF QapZ Qa0r QbF3 QaEi QaQF QR1 Qa6O Qa8g Qa98 QVl QCt Qaii Qarb Qa8h QakJ QtF QaOP QaSE QbN Qai QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QU Qdb Qae.
Import Qbhp Qdk Qf3 QnC.
Import QciZ Qbdu Qer QIt Qao Qa2V Qac.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QatJ Qdc0 QbBV QbbS Qap QcJ QajA.
Theorem account_other_writers {F}(start en s:state 64 F)cache roots upper h out sec:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
key_workspace_end out<=w2n cache ->key_workspace_end out<=w2n roots ->
Qbdu.optional_account_frame account_tail s(fun st=>account_replay_graph st cache roots upper h out sec) ->
(forall p,p<>account_table_site ->ProofBatch0064.QaDL.plain_writer p=true ->normal_region_phrase account_tail s(fun st=>account_replay_graph st cache roots upper h out sec)p) /\
(forall key sh args tail (st u:state 64 F),lreach account_tail s(DecCall key sh(strlit "ws_get_account_optional")args tail)st ->lchild(DecCall key sh(strlit "ws_get_account_optional")args tail)st tail u ->account_replay_graph st cache roots upper h out sec ->account_replay_graph u cache roots upper h out sec).
Proof.
intros M B Sites Outer Visit H Floor FloorR Optional.
assert(Code:code s=guest_table)by exact(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)Visit).
split.
- intros p Different Mark caller t At Own Run.
assert(In:List.In p(List.filter ProofBatch0064.QaDL.plain_writer(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite ProofBatch0064.QatJ.writers in In;destruct In as[<-|[<-|[<-|[]]]].
+ contradiction.
+ assert(Handle:has_word caller(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.QaDL.account_checked)At);exact H).
exact(proj1(account_delete_both_rows start caller t cache roots upper h out sec M B Sites (reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ (ProofBatch0064.QajA.lexical_compose _ _ _ _ _ _ Visit At))) Handle Floor FloorR Own Run)).
+ destruct(assignment_call _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
pose proof(lreach_code _ _ _ _ Code At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C ProofBatch0064.QatJ.cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(function_body guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply assigned_call_clock;exact Run]]]. }
apply(account_replay_graph_frame z);[reflexivity|].
apply(cache_root_state_frame (set_locals ls(dec_clock caller))z val(fun st=>account_replay_graph st cache roots upper h out sec) C).
* intros a b Eq;exact(account_replay_graph_frame a b cache roots upper h out sec Eq).
* intros a b v Reach;exact(Optional a b v(reached_trans _ _ _ _ _ _ R Reach)).
* exact(account_replay_graph_frame caller (set_locals ls(dec_clock caller)) cache roots upper h out sec eq_refl Own).
* exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(lreach_code _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _ =>pose proof Enter as(vs & _ & Lookup & _)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0064.Qbdu.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:QJ.entry_call caller _ _ _ _ ?rt |- _ =>
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)
(bound_run key (shape_of val) _ args tail caller _ ls rt Enter))as Inner end.
apply(account_replay_graph_frame u0);[reflexivity|].
exact(Optional _ u0 val Inner H9 (account_replay_graph_frame caller (set_locals ls(dec_clock caller)) cache roots upper h out sec eq_refl Own)).
Qed.
End Qcja.

Module Qbyj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaDL QaWt Qa6N Qa1D QR1 QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QbQ Qac Qan0 QaZ QdR Q15 Qdb QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qa8f.
Definition account_replay_operation p:=account_mutation p || ProofBatch0064.QaDL.final_root p.
Local Definition children_clear(p:prog 64):=match p with While _ _=>false|_=>forallb(fun q=>negb(account_replay_operation q))(List.tl(subs p))end.
Local Example marked_children_clear:forallb(fun p=>negb(account_leaf p)||children_clear p)(subs account_tail)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_replay_at_operation {F}(en caller:state 64 F) p (P:state 64 F->Prop):
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
(forall q,account_leaf q=true ->normal_region_phrase account_tail en P q) ->
(forall key sh f args tail (st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->
P en ->lreach account_tail en p caller ->account_replay_operation p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(normal_region_at_site account_tail en P account_leaf account_bound Same Atomic Bind p caller (proj1 ProofBatch0064.QaDL.account_checked)Init At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change (negb(account_leaf q)||children_clear q=true) in Clear;rewrite Leaf in Clear;change (children_clear q=true) in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[children_clear]in Clear;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;
try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|
destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(account_replay_operation p)=true)in No;now rewrite Mut in No.
Qed.
End Qbyj.

Module Qdc1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QbrB QbGa QbF8 QbF7 Qg2 QbF9 Qa8i QbbR QaY7 QbjA QboL QaJd QaJb QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr Qa1E Qbjv QtF Qarb QboJ QbBT.
Import Qms Qap.
Theorem account_insert_joint_graph {F}(start s t:state 64 F)cache h hp out root sec row live kinds vp vn ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->
has_word s(strlit "m")h ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vn ->has_word s(strlit "klen")(n2w 20) ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
table_address row=cache ->table_bytes row=20 ->truncate_row s hp row ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
(forall w,replay_trie_cells s h hp root sec live kinds w ->table_cell_away hp row w) ->
key_workspace_end out<=w2n cache ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->
owned_cache_graph t cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L K PN LN Value Addr Size Row G Paths Away Early Run.
pose proof G as(Heap & _ & Room & _).
destruct(positive_setter_path_origins start s t h hp out root sec live kinds vp vn (w2n h+16)ret M B At H P L PN LN Value G ltac:(lia) Room Paths Run)
as(next & r & more & ks & End & Zone & Grow & Origin).
destruct(positive_account_setter_words start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Value G ltac:(lia)Room Paths K Run)
as(top & Last & AlEnd & Space & Words).
pose proof(proj1 End)as Final;unfold heap_ptr_at in Last,Final;rewrite Final in Last;injection Last as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exists next,row,r,more,ks;split;[exact Addr|split;[exact Size|split;[|split;[exact End|split;[exact Zone|]]]]].
- apply(replay_cache_segment_frame s t hp row next Row (proj1 Grow) D Byte).
intros b n w Seg C;destruct(replay_segment_interval s hp row b n w(proj1 Row)Seg C)as(Low & High).
assert(Off:~replay_trie_cells s h hp root sec live kinds w)by(intro It;exact(cache_segment_excludes_packet hp row w b n(Away w It)Seg C)).
apply Words;[rewrite Addr in Low;lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(cache_segment_outside_live s h hp root sec live kinds row b n w);[destruct G as(_ & _ & _ & _ & _ & _ & Blocks & _);exact Blocks|exact Away|exact Seg|exact C]].
- apply(insertion_cache_cells s t h hp next out root r sec live kinds more ks row hp (proj1 Row) ltac:(pose proof G as(_ & _ & Hroom & Floor & _);unfold key_workspace_end in Floor;change(w2n sponge_frontier)with 2701132496 in Floor;lia) (N.le_refl _) ltac:(lia) AlEnd End Grow Origin Away).
Qed.
End Qdc1.

Module QcM8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qdc1 Qbdt QboJ QaY7 Qci8 QbbR Qa6N QaWt Qf3 QaHb QakJ QtF Qarb QaJd QaJb.
Import Qaii QHf Qms Qa8i.
Theorem account_insert_call_joint {F}(start caller last:state 64 F)cache h hp out root sec row live kinds addr buf len vp bytes:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(account_insert_site addr buf len)caller ->
has_word caller(strlit "state_mpt")h ->has_word caller buf vp ->has_word caller len(n2w bytes) ->
1<=bytes<=110 ->setter_value hp h kinds live vp(n2w bytes) ->
table_address row=cache ->table_bytes row=20 ->truncate_row caller hp row ->
witness_path_graph_at caller h hp out root sec live kinds ->witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
(forall w,replay_trie_cells caller h hp root sec live kinds w ->table_cell_away hp row w) ->
key_workspace_end out<=w2n cache ->evaluate(account_insert_site addr buf len,caller)=(None,last) ->
owned_cache_graph last cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L Bound Value Addr SizeR Row Graph Paths Apart Early Exec.
destruct(call_none _ _ _ _ Exec)as(body & ls & rt & ret & fin & Enter & Run & ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64))in *.
set(vn:=n2w bytes:word 64)in *.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qbdt.setter_decl eq_refl eq_refl)
as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.Qbdt.setter_decl eq_refl eq_refl)
as(ptr & _ & Pointer & Vp).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.Qbdt.setter_decl eq_refl eq_refl)
as(size & _ & Size & Vn).
change(FLOOKUP(locals caller)(strlit "state_mpt")=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as <-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as <-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.Qbdt.setter_decl eq_refl eq_refl)
as(klen & _ & Ev & K).
change(Some(ValWord(n2w 20))=Some(ValWord klen))in Ev;injection Ev as <-.
destruct(positive_setter_extent hp h kinds live vp bytes ltac:(change(dimword 64)with 18446744073709551616;lia) Value)as(Pnz & Lnz & Ext).
set(entry:=set_locals ls(dec_clock caller)).
assert(R:truncate_row entry hp row)by(exact(truncate_row_frame caller entry hp row eq_refl Row)).
apply(owned_cache_graph_frame fin);[reflexivity|].
exact(account_insert_joint_graph start entry fin cache h hp out root sec row live kinds vp vn ret M B
(reached_child _ _ _ _ _ _ At(called_run (Some(None,None)) _ args caller _ ls rt Enter))
Hm Vp Vn K Pnz Lnz Value Addr SizeR R Graph Paths Apart Early Run).
Qed.
End QcM8.

Module Qcjb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcM8 Qarb Qci8 QbbR QaY7 QaWt Qa6N QbPw QaDL Qa8f Qa1D Qdv Qcj QbN Qai Qap QcJ QaHb QakJ QHf Qaii QaJb QaJd Qb0 QtF Qq4 QhL QgZ Qiu QdR.
Import QcM7 QbPx QbbS QbBV QboJ Qdk.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qf3.
Theorem normal_account_tables_insert {F}(start en s t:state 64 F)cache roots upper h out sec addr buf len xs:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached QG.entry_call start replay en ->
lreach replay en(account_encoding_block addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->
key_workspace_end out<=w2n cache ->w2n cache<=w2n roots ->account_replay_graph s cache roots upper h out sec ->
has_word s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->
evaluate(account_encoding_block addr buf len xs,s)=(None,t) ->account_replay_graph t cache roots upper h out sec.
Proof.
intros M B Sites En At Operand Early Order(hp & row & peer & root & live & kinds & Addr & Ad2 & Size & Sz2 & Sep & Row & Peer & G & Paths & Base & Nodes & Apart) Handle Diff Bh Lh Run.
destruct(ProofBatch0064.QaWt.binding_actual _ _ _ _ _ _ _ Run)as(a & als & art & ptr & mid & last & Alloc & Returns & E1 & EncRun & ->).
destruct(ProofBatch0064.QaWt.binding_actual _ _ _ _ _ _ _ EncRun)as(b & bls & brt & rv & z & endstate & Encode & Enc & E2 & SetRun & ->).
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W & I & Init).
destruct(source_selected_heap account_alloc W I Init eq_refl eq_refl start s (account_encoding_block addr buf len xs) M B eq_refl Actual)
as(top & Ptr & _ & Lim & Al).
pose proof(proj1 G)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(allocated_account_tables_and_value s mid z cache roots upper h hp out root sec row peer live kinds buf a als art ptr xs b bls brt rv
(path_code _ _ (proj1 M) _ _ Actual) Lim Al Addr Ad2 Size Sz2 Sep Row Peer Base Nodes G Paths Apart ltac:(unfold key_workspace_end in Early;lia) ltac:(unfold key_workspace_end in Early;lia) Alloc Returns Operand Encode Enc)
as(PtrVal & Ready & bytes & Width & Ret & Value).
pose proof(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in * end.
assert(Args:has_word caller(strlit "state_mpt")h /\has_word caller buf hp /\has_word caller len(n2w bytes)).
{ unfold caller,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah & Ap & An).
destruct(call_none _ _ _ _ SetRun)as(pc & ls & rt & ret & fin & Enter & Exec & ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64)).
destruct(positive_setter_extent (heap_next hp(n2w 128)) h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia) Value)as(Pnz & Lnz & Ext).
destruct Ready as(A & D & Z & Sz & AD & R & Q & Graph & Zone & Low & Ns & Away).
assert(Input:account_graph_contents caller cache roots upper h out sec (heap_next hp(n2w 128)) row peer root live kinds).
{ unfold account_graph_contents;repeat first [exact A|exact D|exact Z|exact Sz|exact AD|exact(truncate_row_frame z caller _ _ eq_refl R)|exact(truncate_row_frame z caller _ _ eq_refl Q)|exact Graph|exact Zone|exact Low|exact Ns|exact Away|split]. }
apply(account_replay_graph_frame fin);[reflexivity|].
exact(proj1(account_setter_call_both_rows start caller fin args pc ls rt ret (Some(None,None)) h (heap_next hp(n2w 128)) out root sec live kinds hp (n2w bytes) cache roots upper row peer M B Sites
(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ Site)) eq_refl eq_refl (ex_intro _ _ (conj eq_refl Ap)) (ex_intro _ _ (conj eq_refl An)) Ah (or_intror(conj Pnz(conj Lnz Value))) Early ltac:(lia) Input Enter Exec)).
Qed.
End Qcjb.

Module Qdc2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb9f QaY7 QaJb QaJd Qbmi Qbhn QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr QtF.
Import Classical.
Import Qs4.
Local Opaque evaluate.
Import Qa8i QbbS QtF.
Theorem account_graph_frame_writes {F}(s t:state 64 F)cache roots (upper:word 64) h hp next out root sec row peer live kinds p res:
table_address row=cache ->table_address peer=roots ->table_bytes row=20 ->table_bytes peer=20 ->apart_from(instance_segments peer)row ->truncate_row s hp row ->truncate_row s hp peer ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
w2n upper<=w2n h ->(forall n,live n ->w2n upper<=w2n n) ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->table_cell_away hp row a /\table_cell_away hp peer a) ->
heap_ptr_at t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(res,t) ->
(forall r,r=row \/r=peer ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
(forall a,replay_trie_cells s h hp root sec live kinds a ->memory t a=memory s a) ->
account_replay_graph t cache roots upper h out sec.
Proof.
intros A B Z Sz ApartTables Row Peer G Paths Base Floor Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
set(writes:=fun a=>~replay_trie_cells s h hp root sec live kinds a).
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Not;destruct(classic(replay_trie_cells s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_ & _ & _ & _ & _ & _ & Blocks & _).
exists next,row,peer,root,live,kinds;split;[exact A|];split;[exact B|];split;[exact Z|];split;[exact Sz|];split;[exact ApartTables|];split;[exact(replay_cache_segment_frame s t hp row next Row Grow D Byte (Tables row(or_introl eq_refl)))|split;[exact(replay_cache_segment_frame s t hp peer next Peer Grow D Byte (Tables peer(or_intror eq_refl)))|split;[exact End|split;[|split;[exact Base|split;[exact Floor|]]]]]].
- exact(frame_path_region s t h hp next out root sec live kinds _ writes Blocks Paths Change Nodes End).
- intros a In;destruct(Apart a(same_graph_cells s t h hp next root sec live kinds Blocks (fun a N=>Words a(or_introl N)) a In))as(R & Q).
split;apply(away_cell_later hp next);assumption.
Qed.
End Qdc2.

Module Qcjc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa8i QaY7 QaJb QaJd QaJc Qcvx Qci1 QbUZ Qbdu QqA Qa2V QpG QbS QbN Qai Qap QcJ QcX QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr QtF Qcvy QhY QaW Qah ProtectedGlobal.
Import QbPv QbbS Qdc2.
Theorem optional_account_both_tables {F}(start s t:state 64 F)cache roots upper h out sec ret:
w2n cache<=w2n roots ->
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start optional_account_body s ->w2n sponge_frontier<=w2n cache ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
account_replay_graph s cache roots upper h out sec ->evaluate(optional_account_body,s)=(Some(panSem.Return ret),t) ->
account_replay_graph t cache roots upper h out sec.
Proof.
intros Order M B Constants P S At Floor Scratch(hp & row & peer & root & live & kinds & Addr & PeerAddr & Size & Sz & AD & Row & Peer & G & Paths & Base & Nodes & Apart) Run.
destruct(optional_entry_heap start s M B At)as(old & Ptr & _ & Lim & Al).
pose proof(proj1 G)as H;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(key_workspace_end out)).
assert(Sp:w2n sponge_frontier<=lo)by(unfold lo,key_workspace_end;lia).
assert(Nib:forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(optional_scratch_order start s M B At out (proj1(proj2 G)) p Found);pose proof(Scratch p Found);unfold lo,key_workspace_end;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_ & _ & Room & Low & _);unfold lo;lia).
destruct(scoped_optional_account_frame_on_return true start s t hp lo 0 (Some(panSem.Return ret))
M B Constants P S At Run (N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))
as((top & Last & Grow & _) & Words).
eapply(account_graph_frame_writes s t cache roots upper h hp top out root sec row peer live kinds optional_account_body _ Addr PeerAddr Size Sz AD Row Peer G Paths Base Nodes Apart Last Grow);
[exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(optional_account_body,s)(path_code _ _ (proj1 M) _ _ At)eq_refl _ _ Run)|exact Run| |].
- intros r [->| ->] b n a Seg Cell;[destruct(replay_segment_interval s hp row b n a(proj1 Row)Seg Cell)|destruct(replay_segment_interval s hp peer b n a(proj1 Peer)Seg Cell)];apply Words;unfold lo;rewrite ?Addr,?PeerAddr in *;lia.
- intros a In;destruct(graph_word_range s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End Qcjc.

Module Qdc3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qa9 QJ QcR QfG Qac QaB QaZ.
Open Scope N_scope.
Local Opaque evaluate.

Import QR1.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis same:forall s t,state_frame t=state_frame s ->clock t<=clock s ->P s ->P t.
Local Abbreviation phrase := (normal_region_phrase root en P).
Hypothesis atomic:forall p,leaf p=true ->phrase p.
Hypothesis binding:forall key sh f args tail (s u:state 64 F),
bound f=true ->lreach root en(DecCall key sh f args tail)s ->
lchild(DecCall key sh f args tail)s tail u ->P s ->P u.

Local Lemma normal_region_while g b:ordinary_with_bytes b=true ->phrase b ->phrase(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(byte_flow_sound b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(same s (dec_clock s) eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in *;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.

Theorem clocked_region_sound p:normal_region_check leaf bound p=true ->phrase p.
Proof.
induction p;cbn[normal_region_check];match goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;
try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Ev & Body & ->).
lazymatch type of At with lreach _ _ (Dec _ ?sh _ _) _=>assert(Shape:sh=shape_of v) end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(same u (leave_local st u _) eq_refl (N.le_refl _) (IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(same st (set_var _ v st) eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)Body)).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;destruct(seq_done _ _ _ _ Run)as(u & Left & Right).
exact(IHp2 B _ _ (lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _ (lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A & B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O & B);apply normal_region_while;auto.
- rewrite andb_true_iff;intros(C & B)st t At Own Run.
destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & v & Edge & Body & ->).
exact(same v (leave_local st v _) eq_refl (N.le_refl _) (IHp B _ _ (lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem clocked_region_at_site q t:
normal_region_check leaf bound root=true ->P en ->lreach root en q t ->
(normal_region_check leaf bound q=true /\P t) \/
exists mark s,leaf mark=true /\lreach root en mark s /\P s /\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe & Own)|(m & u & Hit & Start & Entry & Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(same s (set_var x val s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(clocked_region_sound p (proj1 Safe) s u(lrs _ _ _ _ _ _ At(l_seql p q s)) Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+ exact(clocked_region_sound p Body (dec_clock s) u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia) Own)H2).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Qdc3.

Module Qcjd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaDL QaWt Qa6N Qa1D QR1 QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QbQ Qac Qan0 QaZ QdR Q15 Qdb QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qa8f.
Import Qbyj Qdc3.
Theorem clocked_account_operation {F}(en caller:state 64 F) p (P:state 64 F->Prop):
(forall a b,state_frame b=state_frame a ->clock b<=clock a ->P a ->P b) ->
(forall q,account_leaf q=true ->normal_region_phrase account_tail en P q) ->
(forall key sh f args tail (st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->
P en ->lreach account_tail en p caller ->account_replay_operation p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(clocked_region_at_site account_tail en P account_leaf account_bound Same Atomic Bind p caller (proj1 ProofBatch0064.QaDL.account_checked)Init At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)Qbyj.marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change (negb(account_leaf q)||Qbyj.children_clear q=true) in Clear;rewrite Leaf in Clear;change (Qbyj.children_clear q=true) in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[Qbyj.children_clear]in Clear;try discriminate;
match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;
try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|
destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(account_replay_operation p)=true)in No;now rewrite Mut in No.
Qed.
End Qcjd.

Module QaRB.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qat Qae Qad Qef QaX QaH QcE QcS QY Qar QaJc Qam.
Open Scope N_scope.
Local Lemma table_number_bounds a b c d h :
a+(2*b+1)*(8*c)<=d -> d<h -> 8*c<h.
Proof. nia. Qed.
Local Lemma capacity_fits x y h: x+(2*y+1)*8<=h ->2*y<=h.
Proof. lia. Qed.
Local Lemma table_number_eq x y m:x<m ->y<m ->x mod m=y mod m ->x=y.
Proof. intros L R;rewrite(N.mod_small x m L),(N.mod_small y m R);auto. Qed.
Lemma ready_instance_unique {F}(s:state 64 F)hp top r old:
reusable_instance_ready s hp r ->reusable_instance_ready s top old ->table_address r=table_address old ->r=old.
Proof.
destruct r as[addr size lanes [keys nodes ord half]],old as[addr' size' lanes' [keys' nodes' ord' half']].
intros (_ & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & (_ & _ & Kn & _ & Fits & Sz & Str & Ks & Ns & _ & Ord) & Header & _)
(_ & _ & _ & _ & _ & _ & _ & Prior & pos' & nx' & live' & slots' & (_ & _ & Kn' & _ & Fits' & Sz' & Str' & Ks' & Ns' & _ & Ord') & Header' & _) Eq.
cbn in Eq;subst addr'.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(Header' 80 _ ltac:(right;right;left;reflexivity)))as Cap'.
unfold leaf_table_slot in *;destruct Sz as(_ & Wsz),Sz' as(_ & Wsz'),Str as(_ & Wstr),Str' as(_ & Wstr'),Ks as(_ & K),Ks' as(_ & K'),Ns as(_ & Nw),Ns' as(_ & Nw'),Ord as(_ & O),Ord' as(_ & O').
cbn[table_address table_bytes table_lanes table_arrays_at array_keys array_nodes array_order]in *.
rewrite Wsz in Wsz';rewrite Wstr in Wstr';rewrite K in K';rewrite Nw in Nw';rewrite O in O';rewrite Cap in Cap'.
injection Wsz' as Size;injection Wstr' as Stride;injection Cap' as Capacity;injection K' as <-;injection Nw' as <-;injection O' as <-.
unfold array_capacity,Qar.table_stride in *;cbn[array_half table_arrays_at table_lanes]in *.
pose proof(w2n_lt hp);pose proof(w2n_lt top);pose proof(w2n_lt nodes).
assert(L1:8*lanes<dimword 64)by(exact(table_number_bounds _ _ _ _ _ Kn (w2n_lt nodes))).
assert(L2:8*lanes'<dimword 64)by(exact(table_number_bounds _ _ _ _ _ Kn' (w2n_lt nodes))).
pose proof(capacity_fits _ _ _ End)as Cap1;pose proof(capacity_fits _ _ _ Prior)as Cap2.
assert(Ehalf:2*half=2*half')by(apply(table_number_eq _ _ (dimword 64));[exact(N.le_lt_trans _ _ _ Cap1(w2n_lt hp))|exact(N.le_lt_trans _ _ _ Cap2(w2n_lt top))|exact Capacity]).
assert(Estride:8*lanes=8*lanes')by(exact(table_number_eq _ _ _ L1 L2 Stride)).
assert(Esize:size=size')by(exact(table_number_eq _ _ _ (N.le_lt_trans _ _ _ Fits L1)(N.le_lt_trans _ _ _ Fits' L2) Size)).
assert(Eh:half=half')by(clear -Ehalf;lia);assert(El:lanes=lanes')by(clear -Estride;lia);now rewrite Eh,El,Esize.
Qed.
End QaRB.

Module Qdc4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb9f Qa8i QbPv QaY7 QaJb QaJd Qbmi Qbhn QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr QtF Qq4 QhL QgZ Qdv.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QbbS QaRB QbFT.
Theorem account_cache_set_both_rows {F}(s t:state 64 F)cache roots upper h out sec key value ret hp:
account_replay_graph s cache roots upper h out sec ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n key+20+7<=w2n cache ->mapped s ->has_word s(strlit "t")cache ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
account_replay_graph t cache roots upper h out sec.
Proof.
intros(top & row & peer & root & live & kinds & A & B & Z & Sz & ApartTables & R & Q & G & Paths & Base & Nodes & Apart) Hp Al Lim Fit M T K V Run.
pose proof(proj1 G)as P;unfold heap_ptr_at in Hp,P;rewrite P in Hp;injection Hp as <-.
assert(KeyBound:w2n key+table_bytes row+7<=w2n(table_address row))by(now rewrite Z,A).
assert(Ht:has_word s(strlit "t")(table_address row))by(now rewrite A).
destruct(cache_update_with_graph s t h top out root sec live kinds row key value ret _ G Paths R Al Lim KeyBound M Ht K V (fun a In=>proj1(Apart a In))Run)
as(next & fresh & Ptr & Grow & Addr & Size & New & Graph & Zone & Sep).
destruct(older_set_with_peer s t top row peer key value ret R Q ApartTables P Al Lim KeyBound M Ht K V Run)as(Preserved & _).
pose proof(cache_heap_advance _ top next _ Preserved (proj1 Grow))as Peer.
assert(Both:replay_table_pair cache roots (fun _=>False)s).
{ exists top,row,peer;split;[exact P|split;[exact Lim|split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact R|split;[exact Q|split;[exact ApartTables|tauto]]]]]]]]]. }
destruct(replay_pair_set s t cache roots _ key value ret Both ltac:(intros z Pz;unfold heap_ptr_at in Pz;rewrite P in Pz;injection Pz as <-;exact Al)Fit M T K V Run)
as((stop & r & q & Hstop & _ & Ar & D & _ & _ & Rr & Qq & AD & _) & _).
pose proof(ready_instance_unique t next stop fresh r (proj1 New)(proj1 Rr)ltac:(congruence))as <-.
pose proof(ready_instance_unique t next stop peer q (proj1 Peer)(proj1 Qq)ltac:(congruence))as <-.
exists next,fresh,peer,root,live,kinds;split;[congruence|split;[exact B|split;[congruence|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;split;[exact(Sep w In)|]. apply(away_cell_later top next peer w(proj1 Grow)).
enough(Prev:replay_trie_cells s h top root sec live kinds w)by(exact(proj2(Apart w Prev))).
refine(same_graph_cells s t h top next root sec live kinds _ _ w In);[exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2 G)))))))|].
intros a Cell;apply(set_preserves_away_cell s t top row key value ret a (proj1 R) P Lim M Ht K V Run);exact(proj1(Apart a(or_introl Cell))).
Qed.
End Qdc4.

Module Qcje.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qb9f Qa8i QbPv QaY7 QaJb QaJd Qbmi Qbhn QaJc QaIy Qaii Qats QaG Qma QHf QIk QakJ QacM QZ QaX Qat QaHb QeB QQr QtF Qq4 QhL QgZ Qdv.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QbbS QbBV Qdc4.
Theorem account_cache_update_both_rows_history {F}(start en caller t:state 64 F)cache roots upper h out sec pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->
lreach replay en account_table_site caller ->has_word caller(strlit "cache")cache ->(forall x,lreach replay en account_cache_item x ->clock caller<=clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
account_replay_graph caller cache roots upper h out sec ->
QJ.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->account_replay_graph t cache roots upper h out sec.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct ProofBatch0064.QaoQ.cache_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller account_table_site M B eq_refl Site)as(top & Ptr & _ & Lim & Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in *.
destruct(checked_scalar_call_argument caller _ args pc ls rt _ _ _ 0%nat _ _ (proj1 Ms)Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(tab & -> & E & T).
change(has_word caller(strlit "cache")tab)in E;unfold has_word in E,Tab;rewrite Tab in E;injection E as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 1%nat _ _ (proj1 Ms)Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(key & _ & Ev & K).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ (proj1 Ms)Enter ProofBatch0064.QaoQ.table_decl eq_refl eq_refl)as(value & _ & _ & V).
pose proof(account_cache_item_key_history en caller cache key(path_mapped _ _ _ _ M Outer)At Ev Items)as Fit.
set(z:=set_locals ls(dec_clock caller))in *.
apply(account_cache_set_both_rows z t cache roots upper h out sec key value ret top);[exact(account_replay_graph_frame caller z cache roots upper h out sec eq_refl Prior)|exact Ptr|exact Al|exact Lim|exact Fit|exact Ms|exact T|exact K|exact V|exact Run].
Qed.
End Qcje.

Module QcvN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaWt Qa6N Qa1D QR1 QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QbQ Qac Qan0 QaZ QdR Q15 Qdb QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QaDL Qcja Qbyj QbbS QbBV Qcjb QatJ Qcjc Qf3 QajA Qbdu Qdk QbN Qai Qap QcJ QpG QbS QhY Qa2V QaoD.
Import QtF.
Import Qcjd Qcje QavV Qar QaP.
Import QaH.
Theorem account_operation_from_prior_items {F}(start en s caller:state 64 F)cache roots upper h out sec p:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->has_word s(strlit "cache")cache ->
key_workspace_end out<=w2n cache ->w2n cache<=w2n roots ->w2n sponge_frontier<=w2n cache ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->account_replay_graph s cache roots upper h out sec ->lreach account_tail s p caller -> account_replay_operation p=true ->account_replay_graph caller cache roots upper h out sec.
Proof.
intros M B Sites Constants P S Outer Visit Handle Cache Floor Order Sp Nib Items Init Path Mark.
assert(Table:forall a b,lreach account_tail s account_table_site a ->account_replay_graph a cache roots upper h out sec ->evaluate(account_table_site,a)=(None,b) ->clock caller<=clock b ->account_replay_graph b cache roots upper h out sec).
{ intros a b At Own Run EndTime;destruct(call_none _ _ _ _ Run)as(pc & ls & rt & ret & fin & Enter & Exec & ->).
assert(Tab:has_word a(strlit "cache")cache)by(unfold has_word;rewrite(lreach_lkeep (strlit "cache") account_tail s _ a ltac:(vm_compute;reflexivity)At);exact Cache).
assert(Before:clock caller<clock a)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Exec);cbn[set_locals dec_clock clock set_clock]in *;lia).
apply(account_replay_graph_frame fin);[reflexivity|exact(account_cache_update_both_rows_history start en a fin cache roots upper h out sec pc ls rt ret M B Outer (ProofBatch0064.QaDL.compose _ _ _ _ _ _ Visit At)Tab (fun x AtX Time=>Items x AtX ltac:(lia)) Own Enter Exec)]. }
assert(Opt:Qbdu.optional_account_frame account_tail s(fun st=>account_replay_graph st cache roots upper h out sec)).
{ intros a b ret At Exec Own;exact(optional_account_both_tables start a b cache roots upper h out sec ret Order M B Constants P S (reached_trans _ _ _ _ _ _ Outer(reached_trans _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) At))Sp Nib Own Exec). }
destruct(account_other_writers start en s cache roots upper h out sec M B Sites Outer Visit Handle Floor ltac:(lia)Opt)as(Plain & Optional).
set(OwnAt:=fun st:state 64 F=>clock caller<=clock st ->account_replay_graph st cache roots upper h out sec).
enough(Done:OwnAt caller)by(exact(Done(N.le_refl _))).
eapply(clocked_account_operation s caller p OwnAt);[intros a b E Time Before Active;apply(account_replay_graph_frame a);[exact E|apply Before;lia]| | |intros _;exact Init|exact Path|exact Mark].
- intros q Leaf st t At Before Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;pose proof(Before ltac:(lia))as Own;rename p into target;rename q into p.
destruct(account_alloc p)eqn:Alloc.
{ assert(H:has_word st(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.QaDL.account_checked)At);exact Handle).
assert(Seen:List.In p(List.filter account_alloc(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
pose proof(ProofBatch0064.QaDL.compose _ _ _ _ _ _ Visit At)as Actual.
let sites:=eval vm_compute in (List.filter account_alloc(subs account_tail))in change(List.In p sites)in Seen.
destruct Seen as[<-|[<-|[]]].
all:eapply(normal_account_tables_insert start en st t);[exact M|exact B|exact Sites|exact Outer|exact Actual|reflexivity|exact Floor|exact Order|exact Own|exact H|discriminate|discriminate|discriminate|exact Run].
}
destruct(ProofBatch0064.QaDL.plain_writer p)eqn:W.
{ destruct(classical_dec(p=account_table_site))as[->|Diff];[exact(Table st t At Own Run Time)|exact(Plain p Diff W _ _ At Own Run)]. }
destruct(ProofBatch0064.QaDL.final_root p)eqn:End.
{ destruct p;cbn[ProofBatch0064.QaDL.final_root]in End;try discriminate;destruct p1,p2;cbn in End;try discriminate;
destruct(seq_done _ _ _ _ Run)as(u & _ & Return);rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
destruct p;cbn[account_leaf]in Leaf;try solve[rewrite Alloc,W,End in Leaf;discriminate];try discriminate.
+ rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
+ destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);apply(account_replay_graph_frame st);[reflexivity|exact Own].
- intros key sh f args tail st u Check At Edge Before Time;pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ (lr0 _ _) Edge)))as Le;pose proof(Before ltac:(lia))as Own;unfold account_bound in Check;apply orb_true_iff in Check as[Read|Name].
2:{ apply bool_decide_spec in Name;subst;exact(Optional key sh args tail st u At Edge Own). }
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(lreach_code _ _ _ _ (lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)Visit)At)as C;rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qan0.replay_readers_sound f Read vs p ls _ Lookup (set_locals ls(dec_clock st)) z _ C R)as Eq end.
apply(account_replay_graph_frame st _ cache roots upper h out sec);[exact Eq|exact Own].
Qed.
End QcvN.

Module Qcjf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qa8f QaDL QaWt Q15 Qdb QdR QaSF QapZ Qa0r QaQF QaHb QbUY QqA QajU QbN Qai Qap Qad Qae Qaii QakJ QtF QJ Qaf Qa9 QQ QG Qaa Qan QN QT QU.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Local Definition constructor_mark(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Import Qbyj QajA.
Definition account_digest_site:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")].
Local Definition digest_mark(p:prog 64):=match p with
|Call _ f [Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "state_mpt") &&bool_decide(arg=strlit "out")|_=>false end.
Local Definition marker:=Eval vm_compute in List.hd Skip(List.filter ProofBatch0064.QaDL.final_root(subs account_tail)).
Local Example account_digest_sites:
inside_mark constructor_mark digest_mark replay=true /\List.filter constructor_mark(subs replay)=[account_constructor] /\
inside_mark ProofBatch0064.QaDL.final_root digest_mark account_tail=true /\List.filter ProofBatch0064.QaDL.final_root(subs account_tail)=[marker].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem account_digest_reached_operation {F}(en caller:state 64 F):
lreach replay en account_digest_site caller ->exists s,lreach replay en account_tail s /\lreach account_tail s marker caller /\account_replay_operation marker=true.
Proof.
intros At;destruct account_digest_sites as(C & Cs & R & Rs).
destruct(lexical_enclosing_site constructor_mark digest_mark replay en caller account_digest_site C At eq_refl)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Cs in In;destruct In as[<-|[]].
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
change(lreach(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before account_digest_site caller)in Path;
destruct(lreach_first _ _ _ _ Path)as[(D & _)|(next & u & Edge & Tail)];[discriminate D|].
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
destruct(lexical_enclosing_site ProofBatch0064.QaDL.final_root digest_mark account_tail _ caller account_digest_site R Tail eq_refl)as(q & atroot & Mark & Seen & Route).
assert(In:List.In q(List.filter ProofBatch0064.QaDL.final_root(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Seen)|exact Mark]).
rewrite Rs in In;destruct In as[<-|[]].
let last:=eval vm_compute in (match marker with Seq _ p=>p|_=>Skip end)in change(lreach(Seq account_digest_site last)atroot account_digest_site caller)in Route.
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad & _)|[Direct|(mid & _ & Bad)]];[discriminate Bad| |].
2:{ destruct(lreach_first _ _ _ _ Bad)as[(Eq & _)|(next & v & E & _)];[discriminate Eq|inversion E]. }
destruct(lreach_first _ _ _ _ Direct)as[(_ & ->)|(next & v & E & _)];[|inversion E].
eexists;split;[eapply lrs;[exact Visit|exact Edge]|split;[exact Seen|reflexivity]].
Qed.
End Qcjf.

Module Qb1t.
Import QtF.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaqN QaD Qkl QU QQ Qae QN QT QaT Qad Qaf QaA Qac Qat.
Import Parameters.
Import QawG QaoD Qaw4 QavV Qan0 Qauu QajU QatJ QaoQ QawH QR1 Qb0 QsA Qam Qar QaH QjT Qab Qaa QG Qan QJ Qa9 Qdb Qay.
Open Scope N_scope.
Import Qauh Qavz Qauv QajA Qq4 QaN Qbi Qd1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbjA QboM Qa1F Qbrz QqA QbF5 Qap QcJ QbN Qai QaHb QakJ QHf Qaii QaJb QaJd QaJc Qbhn Qao.
Import QcvM.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QbbS QaRB.
Local Example root_decl:FLOOKUP guest_table(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(function_body guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem account_digest_opens_rows {F}(en caller:state 64 F)cache roots upper h out args ls rt:
mapped en ->lreach replay en (Call(Some(None,None))(strlit "mpt_root")args)caller ->
args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] ->
has_word caller(strlit "new_roots")roots ->has_word caller(strlit "state_mpt")h ->
account_replay_graph caller cache roots upper h out(n2w 1) ->
QJ.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists hp root live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall w,replay_trie_cells body h hp root(n2w 1)live kinds w ->table_cell_away hp row w.
Proof.
intros M At -> Rs H (hp & r & peer & root & live & kinds & A & D & _ & _ & _ & R & Q & G & Paths & Base & Nodes & Apart) Enter body.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter root_decl eq_refl eq_refl)as(w & _ & Ev & Arg).
change(has_word caller(strlit "state_mpt")w)in Ev;unfold has_word in Ev,H;rewrite H in Ev;injection Ev as <-.
exists hp,root,live,kinds;split;[exact Arg|split;[exact G|split;[exact Nodes|]]].
intros row Row Cases x In;pose proof(truncate_row_frame body caller hp row eq_refl Row)as CallerRow.
destruct(Apart x In)as(ForR & ForQ);destruct Cases as[Addr|Local].
- rewrite(ready_instance_unique caller hp hp row r (proj1 CallerRow)(proj1 R)ltac:(congruence));exact ForR.
- unfold has_word in Rs,Local;rewrite Rs in Local;injection Local as Addr.
rewrite(ready_instance_unique caller hp hp row peer(proj1 CallerRow)(proj1 Q)ltac:(congruence));exact ForQ.
Qed.
End Qb1t.

Module QcM9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaWt Qa6N Qa1D QR1 QJ Qaf Qa9 QQ QG Qaa Qan QN QT Qdv Qcj QbQ Qac Qan0 QaZ QdR Q15 Qdb QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import QaDL Qcja Qbyj QbbS QbBV Qcjb QatJ Qcjc Qf3 QajA Qbdu Qdk QbN Qai Qap QcJ QpG QbS QhY Qa2V QaoD.
Import QtF.
Import Qcjd Qcje QavV Qar QaP.
Import QcvN Qcjf Qb1t Qauh QajU QqA Qad QaJd QaJb QaJc Qaii Qae QakJ Qb0.
Import QaH.
Import Qab.
Import QbBU Qa8f.
Theorem account_mutation_from_prior_history {F}(start en caller:state 64 F) (cache roots upper ws:word 64) lo hi protect p:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->reached QG.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
(forall s,lreach replay en account_tail s ->has_word s(strlit "cache")cache) ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
(forall st,lreach replay en account_constructor st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
lreach replay en p caller ->account_mutation p=true ->
exists h out,has_word caller(strlit "state_mpt")h /\FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\account_replay_graph caller cache roots upper h out(n2w 1).
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Scratch Order Nib Items History At Mut.
destruct(lexical_enclosing_site ProofBatch0064.QbBU.constructor_mark account_mutation replay en caller p (proj1 ProofBatch0064.QbBU.account_region) At Mut)as(q & before & Is & Make & Route).
assert(In:List.In q(List.filter ProofBatch0064.QbBU.constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Is]).
rewrite(proj2 ProofBatch0064.QbBU.account_region)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Route)as[(Eq & _)|(next & s & Edge & Path)];[subst p;discriminate Mut|].
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before next s)in Edge.
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
pose proof(lrs _ _ _ _ _ _ Make Edge)as Visit.
assert(Mark:account_replay_operation p=true)by(unfold account_replay_operation;rewrite Mut;reflexivity).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ Path))as Time.
destruct(account_tail_from_constructor_history start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit
(fun st Make Prior=>History st Make ltac:(lia)))as(h & out & Handle & Hash & Graph).
pose proof(account_operation_from_prior_items start en s caller cache roots upper h out(n2w 1) _ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:has_word caller(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.QaDL.account_checked)Path);exact Handle).
exists h,out;exact(conj H(conj Hash Done)).
Qed.
End QcM9.
