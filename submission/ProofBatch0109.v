From Candidate Require Import ProofBatch0046 ProofBatch0053 ProofBatch0021 ProofBatch0088 ProofBatch0084 ProofBatch0096 ProofBatch0101 ProofBatch0080 ProofBatch0079 ProofBatch0085 ProofBatch0006 ProofBatch0000 ProofBatch0023 ProofBatch0073 ProofBatch0072 ProofBatch0002 ProofBatch0039 ProofBatch0062 ProofBatch0057 ProofBatch0040 ProofBatch0011 ProofBatch0044 ProofBatch0004 ProofBatch0055 ProofBatch0105 ProofBatch0102 ProofBatch0099 ProofBatch0089 ProofBatch0033 ProofBatch0013 ProofBatch0001 ProofBatch0082 ProofBatch0054 ProofBatch0003 ProofBatch0064 ProofBatch0077 ProofBatch0100 ProofBatch0007 ProofBatch0032 ProofBatch0075 ProofBatch0094 ProofBatch0108 ProofBatch0103 ProofBatch0092 ProofBatch0093 ProofBatch0014 ProofBatch0098 ProofBatch0066 ProofBatch0097 ProofBatch0035 ProofBatch0034 ProofBatch0022 ProofBatch0056 ProofBatch0095 ProofBatch0058 ProofBatch0018 ProofBatch0061 ProofBatch0083 ProofBatch0045 ProofBatch0036 ProofBatch0024 ProofBatch0043 ProofBatch0107 ProofBatch0069 ProofBatch0012 ProofBatch0051 ProofBatch0047 ProofBatch0091 ProofBatch0048 ProofBatch0081 ProofBatch0078 ProofBatch0010 ProofBatch0037 ProofBatch0106 ProofBatch0063 ProofBatch0071 ProofBatch0026 ProofBatch0019 ProofBatch0009 ProofBatch0067 ProofBatch0070 ProofBatch0025 ProofBatch0076 ProofBatch0068 ProofBatch0005 ProofBatch0090.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.

Module Qz2900.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz993 Qzd6b Qz2a0 Qz1eef Qz1cba Qz1ef2 Qz1cc4 Qz22b1 Qz2576 Qz1a80 Qz1a87 Qz1a59 Qz1d6e Qz1a5b Qzdb Qz3 Qz2f5 Qz1 Qz1713 Qz16f4 Qz1a85 Qzd57 Qz17 Qz50 Qz51 Qz1a52 Qz5 Qz67b Qz1181 Qz9fd Qzf76 Qz9ae Qz6b0 Qz162 Qzd66 Qz889 Qz8c Qz4b.
Import Qz1a55 Qz1a6b Qz1ef9 Qz1ef5 Qz1ef6 Qzd62 Qze1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.


Theorem mark_created_catalog {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word s(strlit "addr")addr ->created_key s bs tx msg fence first addr ->
G s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G Map Ready Addr Safe Gs Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply return_zero_state in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(heap_ptr_at s hp)in Ptr.
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:table_address stored=table_address row)
by(pose proof(proj2 Slot)as Stored;change(gas_cell s tx 56=Word(table_address stored))in Stored;
change(gas_cell s tx 56=Word(table_address row))in Cell;congruence).
rewrite Val in Slot.
destruct(returning_mark_read s mid 56 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Ce:gas_cell en tx 56=Word(table_address row))
by(change(gas_cell(state_frame en)tx 56=Word(table_address row));rewrite Entry;exact Cell).
pose proof(created_key_row s bs tx msg fence first addr created_row hp row Safe Member eq_refl Cell Ptr (proj1 Live))as Query.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin (empty_locals mid) Exit).
refine(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first (table_address row) addr (n2w 1) value
Me (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Gs)
_ _ T K V Body).
- right;exists created_row;split;[exact Member|split;[do 3 right;now left|exact Ce]].
- exists hp,row;exact(conj Pe(conj eq_refl(conj(truncate_row_frame s en hp row Entry Live)(or_intror Query)))).
Qed.
End Qz2900.

Module Qz2901.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz993 Qzd6b Qz2a0 Qz1eef Qz1cba Qz1ef2 Qz1cc4 Qz22b1 Qz2576 Qz1a80 Qz1a87 Qz1a59 Qz1d6e Qz1a5b Qzdb Qz3 Qz2f5 Qz1 Qz1713 Qz16f4 Qz1a85 Qzd57 Qz17 Qz50 Qz51 Qz1a52 Qz5 Qz67b Qz1181 Qz9fd Qzf76 Qz9ae Qz6b0 Qz162 Qzd66 Qz889 Qz8c Qz4b.
Import Qz1a55 Qz1a6b Qz1ef9 Qz1ef5 Qz1ef6 Qzd62 Qze1d.
Import Qz2701 Qz2712 Qz271e Qzd6c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.


Lemma mark_created_replay {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
replay_extension s t bs tx msg.
Proof.
intros Map Ready Final Addr Run.
refine(replay_from_peers s t bs pl rows n bo arr tx log builder msg fence first (proj1 Ready) Final _
(proj1(evaluate_invariants _ _ _ _ Run))).
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply return_zero_state in Tail;subst t.
pose proof(proj1 Ready)as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First &
Bs & Ts & BlockRows & TxRows & WarmRows & OriginalGroup & Distinct & Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh created_row TxRows Member)as(pre & stored & post & Rows & (Slot & _)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h & row & Hp & Cell & Live).
change(heap_ptr_at s hp)in Ptr.
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
assert(Val:table_address stored=table_address row)
by(pose proof(proj2 Slot)as Stored;change(gas_cell s tx 56=Word(table_address stored))in Stored;
change(gas_cell s tx 56=Word(table_address row))in Cell;congruence).
rewrite Val in Slot.
destruct(returning_mark_read s mid 56 "addr" tx (table_address row)addr (proj1 Map)Ts Slot Addr Mark)
as(en & fin & value & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Map).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Ce:gas_cell en tx 56=Word(table_address row))
by(change(gas_cell(state_frame en)tx 56=Word(table_address row));rewrite Entry;exact Cell).
refine(read_peers_trans s en _ bs tx msg (read_peers_frame s en bs tx msg Entry) _).
refine(read_peers_trans en fin _ bs tx msg _ (read_peers_frame fin (empty_locals mid) bs tx msg Exit)).
refine(nonread_mutation_peers en fin bs pl rows n bo arr tx log builder msg fence first created_row _ value
_ Member ltac:(discriminate) ltac:(discriminate) Ce Me T _).
- exact(proj1(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Entry)(f_equal memaddrs Entry)(f_equal be Entry)Ready)).
- left;exists addr,(n2w 1);auto.
Qed.
End Qz2901.

Module Qz2902.
Import Qz9e3 Qz891.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz1ef2 Qz1cc4 Qz2578 Qz25ac Qz2404 Qz25ae Qz2414 Qz2451 Qz2416 Qz1d6e Qz1f1f Qz1f41 Qzd62 Qz1a85 Qz1bf Qz22 Qz1baa Qz12f9 Qz50 Qz1181 Qz9ec.
Import Qzdb Qz1979 Qz24fe Qz1a55 Qz24ff Qz2508 Qz244a Qz3 Qz1 Qz436 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz2509 Qz251a Qz21e4 Qz1a59.
Import Qz244b.
Import Qz22b1.
Import Qz251e Qz2526 Qz2529 Qz2ff Qz2524.
Import Qz28ff Qz2900 Qz1a6b.
Import Qz2901.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_catalog head cell dir floor packet stop input ctxt initial k sys d (s z:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)s ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension s z bs tx msg.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & (Mark & Arg & rv & Mk) & E & (Inc & Addr & ri & Run) & F) L0 PL Out BA FL Nib OriginHead SP FB Gs.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,state_frame y=state_frame x ->Rows x ->Cache x ->Rows y /\Cache y).
{ intros x y Eq R C;exact(conj(rows_frame_step x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R)
(cache_frame_eq x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra & Ca).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta & Ka).
destruct(initialized_dispatch_storage_key input ctxt initial k d _ a D Sd Da)as(base & BG & K).
pose proof(proj1 Ta)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in BG;injection BG as <-.
destruct(clear_layout bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb
M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb & Cb).
destruct(creation_destroy input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret
D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb & Kb & _).
destruct(Frame b c B Rb Cb)as(Rc & Cc).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc & Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(mark_created_layout c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv
Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv & Cv).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv & Pass & _).
destruct(Frame v e E Rv Cv)as(Re & Ce).
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first v e ca E Tv
(created_key_keep c v _ _ _ _ _ _ Pass Kc))as(Te & Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.

pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s a A Gs)as Ga.
assert(Clear:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b /\replay_extension a b bs tx msg).
{ refine((fun eff=>conj(proj1(proj1 eff))(proj2(proj2(proj2(proj2(proj2(proj1 eff))))))) (clear_effects input ctxt initial k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret
D Ma Sa Ga _ PL Before After ltac:(lia) BA ltac:(lia) Order Done _ _)).
- destruct Ra as(prior & (rn & State) & Fl);subst lo;exists prior;split;[exists rn,L;exact State|exact Fl].
- intros x y Mx Gx Lx Key Ev.
exact(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order Key Ev).
- intros x y r tab q Visit _ Gx Lx Sl T Key Ev.
exact(clear_delete boot head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
M0 Gx Lx PL Before After Out BA FL Sl T Key Visit Ev). }
destruct Clear as(Gb & Rb0).
pose proof(mark_created_catalog head c v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ca rv Mc Tc Arg Kc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop b c B Gb) Mk)as Gv.
pose proof(creation_nonce_catalog head cell dir floor packet stop input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock (path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De)) Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run
L0 PL Out BA FL Nib OriginHead SP FB (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v e E Gv))as(Gf & ReplayE).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop f z F Gf)|].
refine(replay_trans s a z bs tx msg (replay_frame s a bs tx msg A) _).
refine(replay_trans a b z bs tx msg Rb0 _).
refine(replay_trans b c z bs tx msg (replay_frame b c bs tx msg B) _).
refine(replay_trans c v z bs tx msg (mark_created_replay c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc (proj1 Tv) Arg Mk) _).
exact(replay_trans v e z bs tx msg (replay_frame v e bs tx msg E)
(replay_trans e f z bs tx msg ReplayE(replay_frame f z bs tx msg F))).
Qed.
End Qz2902.

Module Qz2903.
Import Qz9e3 Qz891.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz1ef2 Qz1ef1 Qz1cc4 Qz22b1 Qz2414 Qz2626 Qz2565 Qz1f40 Qz21b1 Qz20fd Qz1d6e Qz1f1f Qz1f41 Qz21ae Qz2157 Qzd62 Qz3 Qz436 Qz1a85 Qz1bf Qzdf8 Qzd57 Qzdfe Qz60f Qz7e Qz50 Qz5 Qz1181 Qz1d Qz9ec Qz162 Qz1c8.
Import Qz17 Qz2902 Qz1a55 Qz1a6b Qz1830.
Import Qz270b Qz11fa.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem guard_catalog head cell dir floor packet stop input ctxt initial k sys d (s a en z t:S) ca lower kb m (fp:word 64) root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)en ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->state_frame t=state_frame z ->
storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->mapped a ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\replay_extension a t bs tx msg.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old L0 PL Out BA FL Nib OriginHead SP FB Ga Ma.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws & item & L & Work & PW & Placed & LL & Ca & Gap & Ra).
destruct(cache_slot_below_block a ws bs item(proj1 Ca)Placed)as(Base & Span).
pose proof(reached_domain _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
assert(Pre:replay_extension a en bs tx msg).
{ pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(H & _ & Max & _).
refine(layout_replay a en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay _ (N.le_refl _) Dom Byte _).
- unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H.
- intros q I;apply Outside.
pose proof(lookup_layout_below a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I).
change(w2n hp<=scratchStart)in Max;lia. }
enough(TracePost:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\replay_extension en z bs tx msg).
{ split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t End (proj1 TracePost))|].
exact(replay_trans a en t bs tx msg Pre(replay_trans en z t bs tx msg (proj2 TracePost)(replay_frame z t bs tx msg End))). }
refine(trace_catalog head cell dir floor packet stop input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Tables K Floor Order High After Work Base Span Gap _ _ Trace L0 PL Out BA FL Nib OriginHead SP FB _).
- pose proof Ra as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+ constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|
rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+ intros key [<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
- refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a en Ma Dom Byte _ _ _ Ga).
+ intros key [<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Outside;lia.
Qed.
End Qz2903.

Module Qz2904.
Import Qz9e3 Qz891.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz23fa Qz242a Qz28dd Qz2623 Qz28ee Qz240c Qz2414 Qz25b5 Qz2437 Qz21ae Qz2b9 Qzdf8 Qz1cb1 Qzf5b Qz9ff Qz51 Qz1a51 Qz1d6a Qz1c8.
Import Qz28fe Qz2903 Qz1a55 Qz1a6b Qz1830.
Import Qz23f4 Qz261a Qz28e3 Qz2361 Qz2382 Qz235d Qz28e8 Qz2384 Qz22b1 Qz28df Qz28e0 Qz2405 Qz28e9 Qz261b Qz28ea Qz2386 Qz28de Qz28e2 Qz2565 Qz2388 Qz23ef Qz28ed Qz244d Qz242d Qz25f2 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz437 Qz13cd Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz473 Qzd57 Qz45b Qz1c94 Qz400 Qz45f Qz17 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz2db.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_open_catalog_case (head:S) cell dir floor packet limit (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit y /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_open_catalog head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
creation_launch_catalog_case head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_catalog_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Next. unfold creation_open_catalog_case.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
pose proof(guard_catalog head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz & Replay).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z y E Gz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(executing_stack_data z y ev rec (f_equal (@memory_globals _) E) Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit last y (eq_trans Back Exit) _).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
refine(Next a z last ev rec ca sender sp m v _ Gz).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qz2904.

Module Qz2905.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf61 Qzed7 Qz464 Qz1be Qz21c4 Qz21c5 Qz223b Qz1d6f Qz2322 Qz2317 Qz2258 Qz2257 Qz21c7 Qz223a Qz1ca3 Qz1bbd Qzdb Qz3 Qzfc9 Qz2da Qzd91 Qz46 Qze5 Qz2bf Qz248 Qz113c Qz1bed Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz48b Qz31f Qz7e Qz461 Qz51 Qz843 Qz484 Qz5 Qz1a2 Qz5f.
Import Qz2323 Qz1cab Qz1cac Qz1cb0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.




Import Qz2324.


Import Qz235e Qz235f Qz4b Qz1a3 Qzdf8 Qz162 Qz1.

Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).

Definition mapped_output_step:Prop:=
forall k size f args x hp en b ls rt val z,
fills_output k size f args=true ->
reached root h(panLang.Call(Some(None,None))f args)en ->
mapped x ->R x ->heap_ptr_at x hp ->w2n(heap_next hp size)<=w2n heap_limit ->
(w2n hp<=w2n heap_limit ->w2n hp+w2n size<=w2n(heap_next hp size)) ->
memory en=memory x ->globals en=globals x |+(strlit "heap_ptr",ValWord(heap_next hp size)) ->
memaddrs en=memaddrs x ->be en=be x ->has_word en k hp ->
Qz7e.entry_call en f args b ls rt ->
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.

Lemma output_quiet k size f args:fills_output k size f args=true ->evm_quiet_fn f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;
apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.

Lemma mapped_pair_from_output:mapped h ->mapped_output_step ->pair_rule root h R.
Proof.
intros M Step k size f args tail Fill Same Tail x r t At Live E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold output_pair in E,At;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock x=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call x(strlit "alloc")[panLang.Const size] b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
2:{ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(evm_free_sound(b,set_locals ls(dec_clock x))(proj1 Mx)
(quiet_callee x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity)) _ _ B ex eq_refl). }
destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(Sh & Ret);apply bool_decide_spec in Sh,Ret.
set(en:=set_var k v(set_locals(locals x)u))in *.
set(call:=panLang.Call(Some(None,None))f args)in *.
assert(Site:reached root h(Seq call tail)en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
destruct(evaluate(Seq call tail,en))as[o last]eqn:Run in E;injection E as <- <-.
match goal with |-R ?out=>refine(Same last out eq_refl eq_refl eq_refl _) end.
injection A as <-.
assert(Fd:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u size v(proj1 Mx)eq_refl B)as(hp & Ptr & Room & Limit & -> & Mem & G) end.
destruct(evaluate_invariants _ _ _ _ B)as(D & _ & Byte & _).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Site).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(call,en))as[out mid]eqn:Write in Run.
assert(AtC:reached root h call en)by(eapply reached_child;[exact Site|constructor]).
assert(Post:out=None /\R mid).
{ assert(Good:launch_flow out)by(destruct out;[injection Run as <- <-;exact Flow|exact Logic.I]).
unfold call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|injection Write as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|injection Write as <- <-;contradiction].
destruct(clock en=?0)eqn:Clk in Write;[injection Write as <- <-;contradiction|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:Qz7e.entry_call en f args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try solve[injection Write as <- <-;contradiction].
- destruct(negb _)in Write;[injection Write as <- <-;contradiction|].
injection Write as <- <-;split;[reflexivity|].
match goal with |-R ?w=>refine(Same z w eq_refl eq_refl eq_refl _) end.
refine(Step k size f args x hp en p l sh val z Fill AtC Mx Live Ptr Limit Room Mem G D Byte _ Ent Body).
unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- injection Write as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(evm_free_sound(p,set_locals l(dec_clock en))(proj1 Men)
(quiet_callee en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill)) _ _ Body ex eq_refl). }
destruct Post as(-> & I).
exact(Tail mid _ last (reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write)) I Run Flow).
Qed.
End Output.
End Qz2905.

Module Qz2906.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qz21c5 Qz2579 Qz2377 Qz2345 Qz20fd Qz21c8 Qz225a Qz21c1 Qz2363 Qz235f Qz2322 Qz224f Qz1f41 Qzd62 Qz16f4 Qz436 Qze5 Qz113c Qzd57 Qz17 Qz5 Qz5f Qz4b.
Import Qz28d1 Qz28d0 Qz1a55 Qz2905 Qz2874 Qz2ff Qz46 Qzdb Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation Has:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Context (head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Q:=(operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem creation_catalog_buffers h early second:
w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->
w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
mapped h ->output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
pair_rule (creation_cut early second) h (fun x=>
((copy_watch s x bs tx msg fence first ev rec watch /\
(Has x /\Q x) /\setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
paid_tables bs pl rows n bo arr tx log buf msg fence first x /\target_cells s x ev msg) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words s x rec).
Proof.
intros SP PL FL O BA FB M Steps;apply(mapped_pair_from_output _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit Mx (((W & (Lx & Qx) & Rest) & Bg) & Rx) H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp (heap_next hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill (cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound. }
destruct(fresh_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Run (path_mapped _ _ _ _ M Visit)).
refine(conj(conj(conj Wz(conj(conj _ _)RestZ))BgZ)Rz).
- exact(fresh_creation_layout bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Gap Floor Before After start kb x z hp _ Out Lx).
- apply(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z Mz).
destruct Out as[Ptr EndU Al Span Keys Dom Byte Old _].
refine(world_catalog head start x z hp _ bs pl rows n bo arr tx log buf cell dir address msg fence first floor packet stop lo kb
Mx Ptr EndU Al Span Dom Byte _ Before ltac:(lia) FL O BA FB _ _ _ Lx
(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Qx)).
+ intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+ intros;apply Old;lia.
+ destruct Lx as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H0 & _ & _ & BT & TF & FM & MT & FH & _) & _) & _).
pose proof(heap_fold x hp p Ptr H0)as ->;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ destruct Lx as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & p & _ & _ & _ & (H0 & _ & _ & BT & TF & FM & MT & FH & _) & _) & _).
pose proof(heap_fold x hp p Ptr H0)as ->;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Prefix.
End Qz2906.

Module Qz2907.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c5 Qz2324 Qz22b1 Qz225b Qz225a Qz232e Qz21c1 Qz2433 Qz2432 Qz242d Qz25d9 Qz25d4 Qz223f Qz224f Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz1569 Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz1cab Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz1a2.
Import Qz250f Qz2517 Qz1a6b Qz1a55 Qz21ae Qz1830.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem create_account_catalog head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run PL O BA Low SP Nib OriginHead LayoutX Gx.
assert(Key:exists addr,has_word(set_locals ls(dec_clock x))(strlit "addr")addr /\readable_key bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(readable_create_argument h x ev bs tx msg fence first site args p ls rt Mh (proj1(proj1(proj1 Cell))) At Here Enter _ _).
2:{ unfold gas_cell;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
destruct Mode as[Mode|(Al & Wide & owns & R & Own)].
+ assert(KeyArg:lookup_key en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(beacon_get_account input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
PL Before ltac:(lia) O BA Low SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)
_ PL Before After O BA Low SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T))).
destruct(storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX)
as(ws & it & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End Qz2907.

Module Qz2908.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2378 Qz21c5 Qz237e Qz2618 Qz237d Qz2324 Qz2874 Qz23c2 Qz2377 Qz21b1 Qz20fd Qz21c8 Qz225a Qz21c1 Qz235f Qz2433 Qz242d Qz2322 Qz232f Qz25f2 Qz21c6 Qz223f Qz2240 Qz224f Qz21c7 Qz285e Qz1f41 Qz21ae Qz2157 Qzd62 Qzdb Qz3 Qz2f5 Qz1569 Qz437 Qz2da Qz13ce Qz436 Qz1bf Qze5 Qz113c Qz22 Qzd57 Qz1bed Qz1c94 Qz400 Qz1cab Qz45f Qz1f24 Qzf1e Qzf42 Qz17 Qzdfe Qz944 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz51 Qz1a3 Qz435 Qz5 Qz1d Qz5f.
Import Qz28d1 Qz2906 Qz2907 Qz28d3 Qz1a6b Qz1a55 Qz1830.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_catalog_prefix head cell dir floor packet stop input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz235f.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target SP Nib OriginHead PL FL O BA FB Gs.
pose proof(operand_catalog_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(operand_catalog_seed head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(operand_catalog_here head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.

pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Out:output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(address_frames_suffice s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second
Mh _ Floor create_address_frame create2_address_frame).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start d frame_dispatch_call M0 Base ltac:(vm_compute;reflexivity) At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs & Cp).
pose proof(proj2(reached_keeps_key _ _ Cs frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(reached_keeps_key _ _ Cp frame_dispatch_call d _ h(proj1 Md)eq_refl Handler))as B.
unfold keccak_scratch_layout;rewrite A,B;exact Scratch.
}
pose proof(creation_catalog_buffers s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls))) Fr Gap Floor Before After start kb Layout head cell dir floor packet stop h early second SP PL FL O BA FB Mh Out)as Pair.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\operand_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,setup_plain x z ev ->(Links ev x /\Tables x /\target_cells s x ev msg) ->(Links ev z /\Tables z /\target_cells s z ev msg)).
{ intros x z (Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(target_trans s x z ev msg Saved(target_plain x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G) Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(linked_driver_heap_words x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G) Dom Byte Low Slots). }

set(a:=watch)in *.
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 ((Lx & Qx) & T);exact(conj(conj(refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(ShiftQ x z (proj1 D0) Qx))(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(HereQ pre(proj2 Lp)). }
refine(checked_pair_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand
Extra Shift h early second Mh _ Pair h r pre (reached_root _ _) _ Run Flow).
2:{
split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(conj(storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)(SeedQ h Mh (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x /\calls_here q f args).
{ destruct early;[exact(reached_cut_call ca_mark _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0 & Visit & Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(account_message s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args
(proj1 M0) Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(readable_create_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
split.
2:{ exact(SeedQ z (mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ Mh Visit))
(create_account_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body PL O BA FL SP Nib OriginHead (proj1 Lx0) (HereQ x (proj2 Lx0)))). }
destruct (proj1 Lx0) as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof I0 as((_ & ((_ & CC) & _) & _) & _).
pose proof Lz as((_ & ((Rz & Cz) & _) & _) & _).
destruct(live_cache_unique x ws item w q (proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX (proj1 Lx0))|].
exact(SeedQ z (mapped_preserved _ _ _ _ Body Mx)
(setup_expand_catalog head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site' args p ls rt v (proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good (HereQ x (proj2 Lx0)))). }
2:{ exact(record_trans s x z rec Rx (record_extend start x z site' ev rec args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good)). }
split.
- destruct(setup_expand start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links) _)).
destruct(paid_tables_expand _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap (proj1(proj2 Wa0)) Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(target_trans s x z ev msg Saved(conj Low High))).
- exact(proj2(light_extend start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

Qed.
End Loss.
End Qz2908.

Module Qz2909.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1cb6 Qz1ef1 Qz20fd Qz1ef3 Qz1f41 Qz21ae Qzd62 Qz3 Qz2f5 Qz1 Qz1caf Qz2df Qz1bf Qz473 Qzd57 Qz45b Qz1ca8 Qz17 Qz90 Qz10 Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz13e8 Qz1919 Qz5 Qzc Qz4b.
Import Qz1a55 Qz1a6b Qz13e7.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma launch_catalog_dispatch (head s u:S) op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let Q:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(source_work_total statement_steps frame_dispatch_call s)as(j & W).
pose proof(reached_dispatch_entry _ s s u(n2w op)(proj1 M)(reached_root _ _) Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
destruct(frame_call_execution s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return value),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_return _ s _ z op rv C Cen Hop DL Run)|exact(call_handler_return4 _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t (set_locals (locals s) z) Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
- assert(Body:exists h t,reached frame_dispatch_call s(function_body(opcode_decl op))h /\
state_frame h=state_frame s /\evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\state_frame z=state_frame t).
{ destruct K as[C|A];[exact(create_handler_exception _ s _ z op exn C Cen Hop DL Run)|exact(call_handler_exception4 _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(mapped_preserved _ (dispatch_entry s(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn (proj1 Mz) eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t entry Fin Layout)as Qe.
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last u End).
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry last Mz Dom Be Keys _ _ Qe).
+ set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (builder_index_name true) allow _ (function_body guestFn_frame_exception,entry)(proj1 Mz) _ _ _ Exec);vm_compute;reflexivity.
+ intros q Bound;apply Words;lia.
Qed.
End Qz2909.

Module Qz290a.
Import Qzea5.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz21c5 Qz20b5 Qz2327 Qz2324 Qz235d Qz28e4 Qz28e5 Qz28e6 Qz1a44 Qz28e7 Qz21b3 Qz2316 Qz20fe Qz225a Qz21c1 Qz235f Qz2447 Qz2430 Qz2322 Qz1f41 Qz21ae Qz2387 Qz1843 Qzd62 Qz3 Qz1cad Qz13ce Qz436 Qz1bf Qz2b2 Qze5 Qzd8a Qz473 Qz1ba9 Qzd57 Qz45b Qz1ad0 Qz1cab Qzf42 Qz191 Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz64.
Import Qz242d.
Import Qz2388 Qz13a3 Qz2e3.
Import Qz45f Qz1a55 Qz1a6b Qz2908 Qz2909 Qz1830.
Import Qz2100 Qz25ef.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_catalog_case (head:S) cell dir floor packet stop (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem creation_catalog_dispatch cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
input_nibble_order start pl ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
creation_catalog_case head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0 & Marks & _).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_catalog_dispatch head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Ms ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->launch_flow result ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(creation_catalog_prefix s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root Path) PL FL O BA FB Gs). }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact(Catalog y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre y Y (Catalog pre None Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(startup_stack_data pre y ev rec(f_equal (@memory_globals _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _ (Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qz290a.

Module Qz290b.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c5 Qz23a1 Qz232a Qz22b1 Qz21b1 Qz2316 Qz20fd Qz225b Qz225a Qz232e Qz244d Qz242d Qz25d9 Qz25d4 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qzed4 Qz60f Qz7e Qz9ff Qz50 Qz1a3 Qz1a51 Qz5 Qz1d Qz64.
Import Qz13e7 Qz250f Qz2517 Qz1a6b Qz1a55 Qz21ae Qz1830 Qz2ff.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem creation_sender_catalog head cell dir floor packet stop input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1d.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post PL O BA FL SP Nib OriginHead Gpre.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
assert(Gg:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop g).
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre g
_ (proj1(proj2 Frame))(proj1(proj2(proj2 Frame))) _ _ _ Gpre).
- change(mapped(state_frame pre));rewrite E;exact(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Site)).
- intros key _;unfold g;cbn[globals set_locals dec_clock];exact(f_equal (fun gs=>FLOOKUP gs key) (proj1 Frame)).
- unfold g;cbn[globals set_locals dec_clock];exact(f_equal (fun gs=>FLOOKUP gs (builder_index_name true)) (proj1 Frame)).
- intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;intuition lia|lia]. }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z post eq_refl).
pose proof Le as((_ & ((R & _) & _) & (Ix & _) & _) & _).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(beacon_get_account input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target val
D M0 Sys Path U P Gg PL Before ltac:(lia) O BA FL SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
+ assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns Rt.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ Rt (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;intuition lia|lia]. }
destruct(created_key_reads g bs tx msg fence first target Key (proj2(proj2(proj1 Ix))))as(Kp & Kb).
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head g z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target val
D M0 Sys Path U P Gg _ PL Before After O BA FL SP Nib OriginHead Kp Kb Addr Run (N.le_trans _ _ _ Time T))).
destruct Layout as(_ & _ & items & _ & _ & _ & _ & _ & _ & Seed).
destruct(R items Seed)as(prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base].
Qed.
End Loss.
End Qz290b.

Module Qz290c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21c5 Qz232c Qz232b Qz2330 Qz2316 Qz225a Qz232e Qz2322 Qz285e Qz1f41 Qz21ae Qzd62 Qz3 Qz1 Qz1cad Qz13ce Qze5 Qzd57 Qz7 Qz17 Qz2ff Qz7e Qz50 Qz51 Qz843 Qzf83 Qzf0b Qz5 Qz64.
Import Qz28d4 Qz1a6b Qz1a55 Qz28de.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Theorem creation_warm_catalog (start x t:S) ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n log<=floor ->w2n log<=w2n arr+128 ->G x ->G t.
Proof.
intros a M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write Layout Low O Gx.
destruct(creation_site x ev rec 112 Fr Gap (proj1(proj2 Wa)) eq_refl)as(_ & _ & _ & _ & Cell).
unfold warm_call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:Qz7e.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:has_word(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z (set_locals (locals x)z) eq_refl).
exact(setup_warm_catalog head x z ev warm_args p l sh val bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet limit
Before Low O ltac:(lia) M Fr (proj1(proj1(proj1 Cell))) Lx Enter Body (ex_intro _ ca(conj Arg Safe)) Gx).
Qed.
Definition catalog_warmed_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\
G w /\record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem reach_warm_catalog (start:S) kb (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_warming post last o ->w2n log<=floor ->w2n log<=w2n arr+128 ->G post ->catalog_warmed_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm Low O Gp.
destruct(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word in Kw;rewrite (discard_call_locals _ _ _ _ Call) in Kw;exact Kw).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _(conj _ Rest)))))))).
all:pose proof(storage_layout_frame start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
- exact(creation_warm_storage s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call
Lu0).
- exact(creation_warm_catalog start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Low O
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit post u Eq Gp)).
Qed.
End Loss.
End Qz290c.

Module Qz290d.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz464 Qz21c5 Qz22b0 Qz225a Qz232e Qz233f Qz1f41 Qze5 Qz22 Qzdfe Qz1aa7 Qz51 Qz1a51 Qzf0b.
Import Qz1cb5 Qz2f9 Qz2a0 Qz2346 Qz1979 Qz1a55 Qz212d Qz249e Qz233e Qz1a6b Qz1d6e Qz9b7 Qzd62 Qz3 Qz1 Qz250e Qz437 Qz436 Qz191e Qzd57 Qzea5 Qz186f Qz17 Qz946 Qz195 Qz2ff Qz60f Qz60 Qz7e Qz50 Qzc2c Qza12 Qz2041 Qz1a3 Qz5 Qzae9 Qz1d Qz1830.
Import Qz9ff.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.
Theorem resident_alive_catalog head cell dir floor packet stop input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
Held en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->G en ->G z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held (owns & R & Own) Live Run G PL O BA Low SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:runtime_tables_owning x bs tx msg fence first owns)
by(exact(runtime_tables_heap_frame en x _ _ _ _ _ _ R eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(address_queries x bs tx msg fence first target (ex_intro _ owns(conj Rx Own)) Al Read)as(Tk & Bk).
assert(Gy:G y).
{ refine(resident_catalog_optional bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
main sys (path_mapped _ _ _ _ M0 Sys) _ x y target _ At
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Ge)
Tk Bk eq_refl B).
intros x0 y0 rv AtW Gx Read0.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x0 D Hit)as(bs' & nib & BG & Nib0 & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_block_read x0 D Sys AtW)as Eq.
pose proof(reached_return_time _ _ _ _ AtW)as Cut;rewrite Read0 in Cut;cbn[snd]in Cut.
exact(beacon_read_witness input ctxt s0 k lower head x0 y0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D M0 Hit U P Gx PL Before ltac:(lia) O BA Low SP Nib0 (Nib nib(eq_trans(eq_sym Eq)Nib0)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib0)) Read0 ltac:(lia)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
lazymatch goal with |- G ?fin => apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last fin eq_refl) end.
refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y last My Dom Byte _ _ _ Gy).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal (fun m=>m q)(f_equal fst Data)).
Qed.
End Qz290d.

Module Qz290e.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz21c5 Qz2331 Qz232b Qz28de Qz21b1 Qz2316 Qz20fd Qz225a Qz232e Qz2340 Qz261c Qz25d4 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz13d6 Qz13ce Qz436 Qze5 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
Import Qz1a6b Qz1a55 Qz290c Qz290d Qz1830.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_alive_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat v /\(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_alive_catalog input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
catalog_warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
catalog_alive_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & LayoutX & Gw & _ & High & (owns & R & Own) & Run & Exit) PL O BA LowFloor SP Nib OriginHead.
destruct(run_alive w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(resident_alive input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block w ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q (proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:setter_band en z ws bs).
{ exact(resident_alive_band ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
- apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit z v eq_refl).
exact(resident_alive_catalog head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read PL O BA LowFloor SP Nib OriginHead
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Gw)).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qz290e.

Module Qz290f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz2344 Qz2342 Qz232b Qz28df Qz2343 Qz2318 Qz225a Qz25f2 Qz21c6 Qz1f41 Qzd62 Qzdb Qz1 Qze5 Qz1c32 Qzd57 Qz17 Qzed4 Qz2ff Qz7e Qz50 Qz1a3 Qzf0b Qz5.
Import Qz2331 Qz1a55 Qz290e Qz28e0 Qz28c4.
Import Qz223e Qz259b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_deploy_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem reach_deploy_catalog start kb post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
catalog_alive_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\Cat v /\reached after_sender post after_alive v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last /\refund_path v last /\rejection_tail v last ev) \/
catalog_deploy_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & Lv & Cv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Cv(conj At(conj Rec(conj Fields _)))))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
split.
{ exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))). }
split;[exact(refund_trans v final last (gas_refund_path v final ev Fr (conj G(conj D(conj B W))))(refund_same final last Exit))|].
refine(packet_reject_join v final last ev _ (packet_reject_frame _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(watch_refund orig v b t m f i ev cont a Frame Space Away v final G D B _
(conj Watch(refund_same v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[refund_frame_fields List.In]in *;tauto.
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(refund_storage start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path v u ev Fr Move) Lv)as StoredU.
assert(Cu:Cat u).
{ exact(refund_catalog head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(path_mapped _ _ _ _ M At) Cv (gas_refund_path v u ev Fr Move) ltac:(now rewrite(proj1 Move))). }
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End)))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qz290f.

Module Qz2910.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz21c5 Qz22b0 Qz21b1 Qz20fd Qz225a Qz232e Qz234b Qz25d9 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz436 Qze5 Qz22 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz51 Qzc2c Qz1a3 Qzf0b Qz5 Qz1d.
Import Qz2517 Qz1a6b Qz1a55 Qz1830.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Definition deploy_checks:=match function_body guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_account_catalog head cell dir floor packet limit input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
let Cat:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->Cat en ->
exists x last,Cat x /\reached (function_body guestFn_account_deployable) en deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored (owns & R & Own) Live Run Cat PL O BA LowFloor SP Nib OriginHead Ge.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(resident_account input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys (reached_trans _ _ _ _ _ _ Visit ReadSite) U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Cm:Cat mid).
{
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries e bs tx msg fence first target
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Al (proj2(proj2 Ix)))as(Tk & Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
refine(proj1(resident_get_account_live input ctxt s0 k lower sys head e mid bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address lo target value
D M0 Sys At U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit en e eq_refl Ge) _ PL Before After O BA LowFloor SP Nib OriginHead Tk Bk eq_refl Get (N.le_trans _ _ _ Time T))).
destruct Layout as(_ & _ & items & _ & _ & _ & _ & _ & _ & Seed).
pose proof Le as((_ & ((Rows & _) & _) & _) & _).
destruct(Rows items Seed)as(prior & (rn & State) & Base).
exists prior;split;[exists rn,items;exact State|exact Base]. }
exists x,last;split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit mid x eq_refl Cm)|].
refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(owning_state_frame mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block en ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries e bs tx msg fence first target
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Al (proj2(proj2 Ix)))as(Tk & Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(resident_getter_band input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top (proj1 Ix) Work Sponge Tk Bk eq_refl Get (N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
Qed.
End Qz2910.

Module Qz2911.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz21c5 Qz2344 Qz2342 Qz232b Qz28e0 Qz28e1 Qz234d Qz2316 Qz225a Qz232e Qz1f41 Qz21ae Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qzd57 Qz17 Qzdfe Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
Import Qz1a55 Qz1a6b Qz290f Qz2910 Qz1830.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_checked_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat x /\(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_checks_catalog input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
catalog_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
catalog_checked_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Stored & Cw & Rec & Fields & (owns & R & Own) & Run & Exit) PL O BA LowFloor SP Nib OriginHead.
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(deploy_account_catalog head cell dir floor packet limit input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Qz21ae.storage_layout_frame start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read PL O BA LowFloor SP Nib OriginHead
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit w en eq_refl Cw))
as(x & exit & Cx & SiteX & KeyX & Held & Lx & StoredX & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj Cx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qz2911.

Module Qz2912.
Import Qz9e3 Qz891 Qz1a4a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qz21c5 Qz2344 Qz2342 Qz232b Qz22b0 Qz28e2 Qz2354 Qz261e Qz21b1 Qz2316 Qz20fd Qz225a Qz232e Qz2358 Qz25d4 Qz1f41 Qz235b Qz2157 Qzd62 Qzdb Qz3 Qz1 Qz1cad Qz13ce Qz436 Qze5 Qzd57 Qz17 Qz1aa7 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d Qz64.
Import Qz1a55 Qz1a6b Qz249e Qz2911 Qz28f7 Qz1830.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_collision_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat z /\(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem reach_collision_catalog input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
catalog_checked_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
catalog_collision_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Stored & CatX & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End) PL O BA LowFloor FB SP Nib OriginHead.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0 (proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>Cat u /\C u /\Hold u /\setter_band x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (Ca & I & H & Band & Keep).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit a b E Ca)|].
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by (split;[exact CatX|];exact(conj L(conj R(conj (fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Cm & Lm & Rm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(deploy_mark_band ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(resident_block_mark head m y bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first ca r
(path_mapped _ _ _ _ Mx Mark) Cm Kb Km Write)as Cy.
assert(Oy:Ok y)by (split;[exact Cy|];exact(conj Ly(conj(Res owns Rm)(conj (fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(Ca & La & Ra & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(root_paid_band ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(root_catalog head cell dir floor packet limit input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls Layout La Read PL O BA LowFloor FB SP Nib OriginHead Ca)as Cb.
exact(Move b exit Eb(conj Cb(conj Lb(conj(Held owns Ra)(conj (fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Cz & Lz & Rz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj Cz(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End)))))))))).
- pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia) High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qz2912.

Module Qz2913.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23ee Qz28e3 Qz2344 Qz2342 Qz232b Qz28e0 Qz23ef Qz225a Qz242d Qz25f2 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qze5 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qz1a3 Qzf0b Qz5.
Import Qz1a55 Qz2912 Qz28c4.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_nonce_entry (start:S) kb (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Cat en /\(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_nonce_catalog start kb (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz7e.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
catalog_collision_run s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
catalog_nonce_entry start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Stored & Cp & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(collision_sender x z p ls rt val addr C Ent A (proj1 M) At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp (proj1(proj1 St)) F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:has_word u(strlit "sender_address")addr)by(unfold has_word;rewrite Loc by(right;reflexivity);exact Sender).
destruct(nonce_run u stop hit addr o (path_mapped _ _ _ _ Mp To) K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal (@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal (@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal (@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(gas_positions p p en ev rec Fr Gap (fun _ _=>eq_refl) G)as(Re & Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(refund_storage start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (gas_refund_path p en ev Fr G) Stored)as Storage.
pose proof(refund_catalog head p en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mp Cp
(gas_refund_path p en ev Fr G) ltac:(now rewrite(proj1 G)))as Ce.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj Storage(conj Ce(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End Qz2913.

Module Qz2914.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz21c2 Qz21c5 Qz22b1 Qz2437 Qz2345 Qz234a Qz21b1 Qz2316 Qz23f2 Qz20fd Qz225b Qz225a Qz232e Qz242d Qz1a59 Qz234b Qz25d9 Qz244c Qz25d4 Qz1f41 Qz2157 Qzd62 Qz3 Qz1 Qz13ce Qz436 Qze5 Qz22 Qzd57 Qz1192 Qz17 Qzdfe Qz1aa7 Qz60f Qz7e Qz9ff Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1d Qz162 Qz64.
Import Qzdb Qz46 Qz1a55 Qz1f42 Qz271d Qz1a6b Qz28f6 Qz1830 Qz2ff.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Theorem catalog_nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1d.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->Cat x ->
exists u last v,Cat u /\
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L (owns & R & Own) Run PL O BA LowFloor FB SP Nib OriginHead CatX.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(function_body guestFn_get_account)g ->
state_frame g=state_frame x ->has_word g(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\preserves_regions g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Key.
destruct(resident_account input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr (proj1 Key) (proj2(proj2 Key)) Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(created_key_reads g bs tx msg fence first addr Key (proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(executing_scratch_ptr g ev rec St)as(sp & Sp & Low & Cap).
destruct(resident_setter_post input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia) Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(paid_getter input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(key_facts_of_lookup g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(account_region_frame input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys Path) U P Get ltac:(lia) St RM Floor addr Kp Kb Addr). }
unshelve epose proof(nonce_to_commit x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(fresh_paid s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:readable_key bs tx msg fence first u addr).
{ apply(readable_key_keep z u _ _ _ _ _ addr Keep).
apply(readable_key_regions bs tx msg fence first g z addr Preserve).
exact(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode). }
assert(Cu:Cat u).
{
pose proof Layout as(_ & _ & catalogItems & _ & _ & _ & _ & _ & _ & Seed).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & ((Rows & _) & _) & ((Ix & _) & Fields & Links) & _) & _).
pose proof(Rows catalogItems Seed)as Rg.
destruct(row_transfer_tables g bs pl rows n bo arr tx log buf address msg fence first lo catalogItems Rg Ix Fields Links)as(Tables & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
pose proof(transfer_getter_catalog input ctxt s0 k head cell dir floor packet limit sys g z val lower bs pl rows n bo arr tx log buf address msg fence first lo catalogItems addr
D Sys Path U P Get (N.le_trans _ _ _ Time T) Floor Before After Tables Addr
(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode) Rg
PL O BA LowFloor SP Nib OriginHead (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit x g E CatX))as Gz.
destruct Out as[Ptr EndU Al Growth Keys Dom Byte Old _].
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
pose proof(proj1 Iy)as RM.
pose proof RM as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MT & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(runtime_world head z u hp top bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(mapped_preserved _ _ _ _ Get (path_mapped _ _ _ _ M Visit)) Ptr EndU Al Growth Dom Byte _ Before ltac:(lia) LowFloor O BA FB _ _ _ RM Gz).
- intros key I0;apply Keys;destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros;apply Old;lia.
- unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q (proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold heap_ptr_at in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After (f_equal (@memory_globals _) E) (f_equal (@memaddrs 64 _) E) (f_equal (@be 64 _) E) L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
enough(Band:setter_band g z ws bs)by exact(Band q0 ltac:(lia) High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get (N.le_trans _ _ _ Time T) Work Floor addr Kp Kb Addr Low Top (proj1(proj1 Ix))).
+ pose proof(created_key_keep x g bs tx msg fence first addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode)as Held.
destruct(created_key_reads g bs tx msg fence first addr Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top (proj1(proj1 Ix)) Work Floor Kp Kb Addr Get (N.le_trans _ _ _ Time T)). }
exists u,last,v;split;[exact Cu|].
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qz2914.

Module Qz2915.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d6d Qz2da Qz1bed Qz46 Qze5 Qz13ce Qz1b14 Qzdb.
Import Parameters.
Import Qz28c5 Qz223e Qz21c5 Qz1c32 Qz225a Qz21c1 Qzf1e Qz2068 Qz25f2 Qz13e8 Qzd62 Qze5f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz28c6 Qz2014 Qz2722 Qz1a6b Qz11f6 Qz13d6 Qzef9 Qzd8a Qz1181 Qz210f Qz19a2 Qzd91 Qz843 Qz1a68 Qzf0a.

Lemma nonce_rejoin (origin u t:S) bs pl rows n bo arr tx log buf address msg fence first lo ev rec a:
let builder:=BuilderKeyBuffer buf in
frame_record ev ->w2n rec+104<=w2n ev ->
paid_context origin bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u ->
indexed_transfer_tables t bs pl rows n bo arr tx log builder msg fence first ->
executing_stack_state t ev rec ->
(forall q,scratchStart<=w2n q ->memory t q=memory u q) ->
message_warm_order t msg ->replay_extension u t bs tx msg ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros builder Fr Gap Live (Tables & _) St High Order Re.
pose proof(executing_stack_floor t ev rec St)as Lo.
pose proof(paid_context_joint origin u bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Lo Gap Live)as Joint.
destruct(Re(joint_to_reads u bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Keep).
refine(reads_to_head t ev rec bs pl rows n bo arr tx log builder msg fence first Tables Order Reads Fr Lo Gap (proj1 St) _).
destruct Live as((_ & (_ & aa & ak & _ & _ & A & B) & _) & _).
assert(E:forall i,i=168 \/i=176 ->gas_cell t ev i=gas_cell u ev i).
{ intros i I;apply High;destruct Fr as(L & H & _);change scratchEnd with 2965299200 in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold child_message_links;unfold load_table in *;unfold gas_cell in E,Keep;split;rewrite E,Keep by auto;assumption.
Qed.

Lemma rejection_head (pre t:S) bs pl rows n bo arr tx log builder msg fence first ev rec:
executing_stack_state pre ev rec ->
read_head bs pl rows n bo arr tx log builder msg fence first pre ->
rejection_tail pre t ev ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros St (Tables & c & r & aa & ak & Fr & Low & Gap & (E & R & _) & Linked) Tail.
pose proof(proj1 St)as(E0 & R0 & _);unfold active_child in *.
rewrite E0 in E;injection E as <-;rewrite R0 in R;injection R as <-.
pose proof(rejection_access pre t ev rec 168 bs tx msg fence first Fr Gap St (or_introl eq_refl) Tail)as(A & New & Path).
pose proof(proj1(rejection_access pre t ev rec 176 bs tx msg fence first Fr Gap St (or_intror eq_refl) Tail))as B.
destruct(refund_read_frame pre t Path)as(D & Byte & K).
pose proof(refund_below_scratch pre t Path)as Keep.
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;apply K;apply in_or_app;now left. }
split.
- exact(lookup_handles_heap_words pre t _ _ _ _ _ _ _ _ _ _ _ _ Tables Keys D Byte Keep).
- exists ev,rec,aa,ak;refine(conj Fr(conj Low(conj Gap(conj (proj1 New) _)))).
exact(linked_driver_heap_words pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Keys D Byte Keep ltac:(intros i [->| ->];assumption)).
Qed.
End Qz2915.

Module Qz2916.
Import Qz9e3 Qz891.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21e4 Qz239f Qz232b Qz28e9 Qz2565 Qz2566 Qz2437 Qz23ef Qz28eb Qz28ec Qz1d6f Qz225a Qz244e Qz242d Qz1a59 Qz1f41 Qz21ae Qzd62 Qzdb Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qze5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qzf0b Qz5 Qz1d6a Qz1181 Qz1d Qz9ec.
Import Qz1a55 Qz1a6b Qz2913 Qz2914 Qz271f Qz1830.
Import Qz2068 Qz2915.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Context (head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).

Definition catalog_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,Cat after /\ read_head bs pl rows n bo arr tx log builder msg fence first after /\
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem reach_catalog_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
catalog_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
exists hit,catalog_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Ce & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End) L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(catalog_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia) BA ltac:(lia) FB SP Nib OriginHead Ce)
as(u & t & v & Cu & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After Layout
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t /\replay_extension u t bs tx msg).
{ refine(transfer_commit_replay input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v
D M0 (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)) Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_ & _ & items & _ & _ & _ & _ & _ & _ & (prior & (rn & State) & Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct & Reads).
exists hit,u,after,stop,addr;split.
{ exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(read_frame bs pl rows n bo arr tx log builder msg fence first t after E
(nonce_rejoin s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High (proj1(proj1(proj2 Ct))) Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split;[exact(storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(Qz1d6f.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qz2916.

Module Qz2917.
Import Qzea5.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz21c5 Qz20b5 Qz2327 Qz2324 Qz235d Qz28e4 Qz28e5 Qz28e6 Qz1a44 Qz28e7 Qz21b3 Qz2316 Qz20fe Qz225a Qz21c1 Qz235f Qz2447 Qz2430 Qz2322 Qz1f41 Qz21ae Qz2387 Qz1843 Qzd62 Qz3 Qz1cad Qz13ce Qz436 Qz1bf Qz2b2 Qze5 Qzd8a Qz473 Qz1ba9 Qzd57 Qz45b Qz1ad0 Qz1cab Qzf42 Qz191 Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz64.
Import Qz242d.
Import Qz2388 Qz13a3 Qz2e3.
Import Qz45f Qz1a55 Qz1a6b Qz2908 Qz2909 Qz1830.
Import Qz2100 Qz25ef.
Import Qz2068 Qz28c5 Qz28b9.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_read_case (head:S) cell dir floor packet stop (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->readable_target bs tx msg fence first s ev ->
log_between s ev rec ->
(exists tail root stack,current_chain s ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
(forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior) ->
evaluate(creation_prefix second,h)=(None,pre) ->state_frame pre=state_frame en ->
caller_path create_mark(creation_binding second)u(creation_body second)h ->
Qz7e.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y.

Theorem creation_dispatch_reads cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
input_nibble_order start pl ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
creation_read_case head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0 & Marks & _).
destruct(layout_funded_chain start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(launch_dispatch_reads s t op bs pl rows n bo arr tx log builder msg fence first
Ms ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->launch_flow result ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(creation_catalog_prefix s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop
input ctxt s0 k sys s lower h pre false second result ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E) SP Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Root Path) PL FL O BA FB Gs). }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & _).
pose proof(paid_context_joint s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exact(conj(proj1 Jy)(proj1(proj2 Jy))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as(Live & Keep & Up & Read & LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev & _ & Emp & _).
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path0)as(z & Ze & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Read)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame y=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Fail)|Sender].
- pose proof(eq_trans (Throw ex Fail)(eq_trans Back (eq_sym Eq)))as Y.
pose proof(paid_context_joint s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
exact(read_frame bs pl rows n bo arr tx log builder msg fence first pre y Y (conj(proj1 J)(proj1(proj2 J)))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz64.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _ (Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qz2917.

Module Qz2918.
Import Qz9e3 Qz891.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import alignment.
Import Qz23f4 Qz261a Qz28e3 Qz2361 Qz2382 Qz235d Qz28e8 Qz2384 Qz22b1 Qz28df Qz28e0 Qz2405 Qz28e9 Qz261b Qz28ea Qz2386 Qz28de Qz28e2 Qz2565 Qz2388 Qz23ef Qz28ed Qz244d Qz242d Qz25f2 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz437 Qz13cd Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz473 Qzd57 Qz45b Qz1c94 Qz400 Qz45f Qz17 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz2db.
Import Qz1a55 Qz2904 Qz290a Qz290b Qz290c Qz290e Qz290f Qz2911 Qz2912 Qz2913 Qz2916 Qz28c4 Qz2f5 Qz13e7 Qz13e5 Qz1830.
Import Qz2068 Qz2915 Qz28c6 Qz259b Qz259d Qz2917.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_open_read_case (head:S) cell dir floor packet limit (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
forall second h y r ev rec after stop o ca sender,
function_body(opcode_decl op)=creation_body second ->
reached frame_dispatch_call s(creation_body second)h ->state_frame h=state_frame s ->
evaluate(creation_body second,h)=(r,y) ->finish_or_error r ->
(forall v,r=Some(panSem.Return v) ->state_frame t=state_frame y) ->
creation_exit y r stop o ->reached(creation_body second)h (nonce_tail false)after ->
evaluate(nonce_tail false,after)=(o,stop) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state after ev rec ->
indexed_transfer_tables after bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
has_word after(strlit "sender_address")sender ->readable_key bs tx msg fence first after sender ->
has_word after(strlit "contract_address")ca ->created_key after bs tx msg fence first ca ->
log_between after ev rec ->gas_cell after ev 216=panSem.Word(n2w 0) ->
(exists tail root stack,current_chain after ev rec tail /\nested_frames root stack ((ev,rec)::tail)) ->
Q after ->destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first after ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y.

Theorem creation_read_warm head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->creation_open_read_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_read_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold creation_read_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit) Gpre.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
pose proof(creation_sender_catalog s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_packet _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
exact(rejection_reads s _ y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep LivePost
(creation_packet_exit u en mid y _ last ev r Me F Out Exit Reject)).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(contract_allocation h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(heap_fold prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start _ frame_dispatch_call M Base ltac:(vm_compute;reflexivity)
(reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:keccak_scratch_layout h sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(reserve_address h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(creation_key_ready h u prior pre ca second bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp (Room Bound) Fr Floor Link Handle)as(Allocated & Safe).
pose proof(reach_alive_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(reach_warm_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Warm ltac:(lia) ltac:(lia) Gpost) PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead)as Alive.
destruct(reach_deploy_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Gv & ToV & Rec & Handles & Reject & Path & TailR)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
exact(rejection_reads s v y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Lv
(creation_packet_exit u en mid y v last ev r Me F Out Exit TailR)). }
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold gas_cell in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:gas_cell pre pm0 32=gas_cell s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold gas_cell in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(reach_checks_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia) BA ltac:(lia) SP Nib OriginHead)as Checks.
pose proof(reach_collision_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia) BA ltac:(lia) FB SP Nib OriginHead)as Collision.
pose proof(reach_nonce_catalog s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(reach_catalog_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)
as(hit & entry & after & stop & sender & Gaft & ReadA & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
exact(rejection_head after y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec St ReadA
(creation_packet_exit u en mid y after last ev r Me F Out Exit
(packet_reject_join after stop last ev (collision_packet after stop ev o Ma Flow RunA)
(packet_reject_frame _ _ _ Final)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step ReadA Gaft).
+ intros l L;rewrite Hi,Slots,(Fields 88 (or_intror eq_refl))in L by lia;exact(log_between_switch _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(creation_sender_zero _ _ _ (proj1 Me) _ _ Caller).
* unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(transport_spill_links s after ev rec _ _ (proj2(proj2 Chain)) (proj1(nested_link_cells _ _ _ _ _ Nest)) _).
intros q0 ([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End Qz2918.

Module Qz2919.
Import Qz9e3 Qz891.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz23fa Qz242a Qz28dd Qz2623 Qz28ee Qz240c Qz2414 Qz25b5 Qz2437 Qz21ae Qz2b9 Qzdf8 Qz1cb1 Qzf5b Qz9ff Qz51 Qz1a51 Qz1d6a Qz1c8.
Import Qz28fe Qz2903 Qz1a55 Qz1a6b Qz1830.
Import Qz23f4 Qz261a Qz28e3 Qz2361 Qz2382 Qz235d Qz28e8 Qz2384 Qz22b1 Qz28df Qz28e0 Qz2405 Qz28e9 Qz261b Qz28ea Qz2386 Qz28de Qz28e2 Qz2565 Qz2388 Qz23ef Qz28ed Qz244d Qz242d Qz25f2 Qz1f41 Qzd62 Qzdb Qz3 Qz1 Qz437 Qz13cd Qz13ce Qz16f4 Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qz2e3 Qzd8a Qz473 Qzd57 Qz45b Qz1c94 Qz400 Qz45f Qz17 Qzdfe Qz13a3 Qz90 Qz2ff Qz60f Qz1911 Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d Qz9ec Qz2db.
Import Qz2068 Qz2918 Qz2878 Qz210f Qzef9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition creation_launch_read_case (head:S) cell dir floor packet stop (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
forall (a z last:S) ev rec ca sender sp m v,
reached frame_dispatch_call s open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
scratchStart<=w2n rec /\executing_stack_state a ev rec /\executing_stack_state z ev rec /\
log_between a ev rec /\gas_cell a ev 216=panSem.Word(n2w 0) /\
(exists tail root stack,current_chain a ev rec tail /\nested_frames root stack ((ev,rec)::tail)) /\
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
gas_cell z m 152=gas_cell z ev 168 ->gas_cell z m 160=gas_cell z ev 176 ->
(exists e c,startup_stack last e c) ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first last.

Theorem creation_open_reads head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n sponge_frontier<=w2n pl ->
w2n bo+72<=w2n fence ->
(exists e c,startup_stack t e c) ->
creation_launch_read_case head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_open_read_case head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold creation_open_read_case.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ra Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(creation_open_storage a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)
as(sp & fp & m & en & fin & child & Back & Result & NextA & FlowA & RunA & Cm & Kind & Contract & Mark & Mem & Off & Size & Scalars & Low & Bound & Room & Parent & Gl & From & Cell & AtA & AtB & Outside & Kc & Sp & Fp).
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(creation_trace_run en fin m ca child (proj1 Me) Cm Kind Cell FlowA RunA)
as(z & last & Loc & Trace & Guard & Rest & Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor Layout
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
pose proof(guard_catalog head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz & Replay).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
pose proof(guard_reads a z bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec
Ra (proj1(proj1 Stack)) (proj1 Tz) Ready Fr Lo Gap Hi (proj1(proj1(proj2 Gz))) Replay)as Rz.
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
exact(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first z y E Rz). }
apply(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first last y (eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold gas_cell;rewrite (Hi (ev+n2w 168)%w) by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold gas_cell;rewrite (Hi (ev+n2w 176)%w) by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];[|congruence].
destruct Post as(e & c & S0).
exists e,c;exact(startup_stack_frame_eq t last e c (eq_sym(eq_trans (End w Ret)(eq_trans Back Exit))) S0). }
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Contract]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ NextA)
(reached_byte_order _ _ _ _ NextA) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qz2919.

Module Qz291a.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qzdb Qz3 Qz1 Qz150 Qz46 Qz2b2 Qze5 Qz17 Qzdc8 Qz2b4 Qzef7 Qzeed Qz4b7 Qzeba Qz5 Qz162 Qz5f.
Import Qz4ac Qz1c4b Qz13af Qz13ae Qz504.
Import Qz7e Qzd97 Qz1c4a Qz27a4 Qz843 Qzd91 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Lemma creation_open_handles input ctxt s0 k (s opened entry:S) m ev child cr aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0)(function_body guestFn_frame_open)s ->
mapped s ->guest_arenas s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->has_word s(strlit "msg")m ->has_word s(strlit "kind")(n2w 2) ->
gas_cell s m 152=panSem.Word aa ->gas_cell s m 160=panSem.Word ak ->
w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
frame_record child ->w2n cr+104<=w2n child ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
gas_cell entry child 168=panSem.Word aa /\gas_cell entry child 176=panSem.Word ak.
Proof.
intros D Site M (hp & fp & sp & (Hp & Fp & Sp) & Ord) Ev Ptr Room Msg Kind AA AK BA BK Open Fr Gap Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:arena_pointers s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
pose proof(returned_frame_open_length s opened ev m fp m _ _ M Ev Msg Fp Ptr Low (or_intror(N.le_refl _)) Room (load_cell_word s m 120) Open)as CodeRoom.
assert(LA:load_table(memory s)m 152=aa)by(unfold load_table;unfold gas_cell in AA;rewrite AA;reflexivity).
assert(LK:load_table(memory s)m 160=ak)by(unfold load_table;unfold gas_cell in AK;rewrite AK;reflexivity).
destruct(older_opened_snapshots input ctxt s0 k s opened m (n2w 2) (ValWord child) hp fp m D Site Kind Msg P Ord (N.le_refl _) Room CodeRoom
ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Open)as(c & [= <-] & _ & (CA & CK) & _ & _).
assert(Above:forall i,i=168 \/i=176 ->gas_cell entry child i=gas_cell opened child i).
{ intros i I;apply Keep;intros(j & J & Eq);apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Above by auto;rewrite !load_cell_word,CA,CK,LA,LK;auto.
Qed.
End Qz291a.

Module Qz291b.
Import Qz9e3 Qz891.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz239f Qz22b1 Qz2425 Qz2565 Qz2566 Qz2437 Qz2614 Qz2611 Qz23e2 Qz2610 Qz242d Qz1a59 Qz1f41 Qz2612 Qzd62 Qzdb Qz3 Qz4ac Qz1247 Qz12c7 Qz13ae Qz436 Qz46 Qze5 Qzd8a Qz22 Qzd57 Qz2f0 Qz17 Qz946 Qz2ff Qz60f Qz1ec9 Qz19d Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz1d.
Import Qz28c9 Qz28f9 Qz28fa Qz28fc Qz1a55 Qz1a6b Qz28b7 Qz1830 Qz21b3.
Import Qz1a68 Qz28cb Qz28ce Qz28cd.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context (msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma creation_child_reads head cell dir floor packet stop parent sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
active_child origin parent ->log_packet_head origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->input_floor_before start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->
beacon_reads entry bs tx msg ->paid_read_heap pre bs pl rows n bo arr tx log builder msg fence first final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Gentry Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_read_start pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(created_key_keep entry p _ _ _ _ _ _ (preserve_reservations_frame entry p _ _ _ _ _ E) C)as Key.
pose proof(creation_transfer_switch input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(transfer_switch_catalog head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Layout Initial Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key) Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(paid_prologue_reads pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ Low
(paid_read_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E (conj Init Reads)) Body Flow Cut _).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1247.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(proj2(KeepCatalog site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz291b.

Module Qz291c.
Import Qz9e3 Qz891.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz239f Qz2621 Qz2622 Qz241d Qz28ef Qz241e Qz241f Qz241c Qz2566 Qz21b1 Qz21b3 Qz20fd Qz260e Qz2451 Qz1a59 Qz25d4 Qz260d Qz2157 Qz2f5 Qzdc8 Qz1911 Qz50 Qz162 Qz5f.
Import Qz22b1 Qz23fa Qz242a Qz28dd Qz2623 Qz28ee Qz240c Qz2414 Qz25b5 Qz2565 Qz2437 Qz2388 Qz242d Qz1f41 Qz21ae Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz2e3 Qz1cb1 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qzf5b Qz7e Qz9ff Qz51 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1181 Qz1d Qz9ec Qz1c8.
Import Qz22 Qz28f0 Qz1a55 Qz28b7 Qz28fd Qz1830 Qz13e8 Qz13e7.
Import Qz2919 Qz291a Qz2878 Qz291b Qz28db Qz28cb Qz27a4 Qz243d Qz1a6b Qz270b Qz11fa Qzd8a Qz1c4a Qzd91 Qz843 Qz2f0.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst guest_table.
Theorem creation_launch_reads head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->input_nibble_order boot pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state boot))nibble_key ->input_floor_before boot pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
creation_launch_read_case head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _) L0 PL Out BA FL Nib OriginHead Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold creation_launch_read_case.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior) AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_start_site frame_dispatch_call s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_ & _ & LL & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Keys:forall key,In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Qz28f0.creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:destruct_layout_step s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(world_step s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H (Hp hp H) Al
(conj(N.le_refl _)Lim) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor).
assert(Ge0:beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) _ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(run_keeps_key key opening_calls _ (function_body guestFn_frame_open,op) (proj1 Mop) _ _ _ Open);
destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(run_keeps_key (builder_index_name true) opening_calls _ (function_body guestFn_frame_open,op) (proj1 Mop) _ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(head_linked z bs pl rows n bo arr tx log builder msg fence first ev ReadZ Ez)as(aa & ak & Linked).
destruct(linked_warm_bound z bs pl rows n bo arr tx log builder msg fence first ev aa ak Linked)as(BA0 & BK0).
destruct(creation_open_handles input ctxt s0 k op opened entry m ev child cr (load_table(memory z)ev 168) (load_table(memory z)ev 176) D
(reached_trans _ _ _ _ _ _ Site Path) Mop ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Ptr) Bound Msg Tag
ltac:(unfold gas_cell;rewrite Me;exact(eq_trans AA(load_cell_word z ev 168)))
ltac:(unfold gas_cell;rewrite Me;exact(eq_trans AK(load_cell_word z ev 176)))
BA0 BK0 Open Fc Gap Other)as(AddrA & AddrK).
assert(Mode:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Root (or_introl eq_refl))as Emp.
destruct(paid_start_debit input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call)
as(Ef & Cf & _ & KeepF).
assert(Reads:replay_extension z entry bs tx msg).
{ destruct(proj1 Tbl)as(p & old0 & fresh0 & warm0 & Lay).
pose proof(proj1 Lay)as Ptr0;unfold heap_ptr_at in Ptr0,H;rewrite H in Ptr0;injection Ptr0 as <-.
refine(layout_replay z entry bs pl rows n bo arr tx log builder msg fence first hp hp old0 fresh0 warm0 Lay (Hp hp H)
(N.le_refl _) (eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Reach)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach))) _).
intros q I;apply Lower;pose proof(lookup_layout_below z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I);lia. }
pose proof(creation_child_reads z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front Layout Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead Input FP FB Ge0 (proj1(Reads(head_reads z bs pl rows n bo arr tx log builder msg fence first ReadZ))))as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(L:forall i,i=168 \/i=176 ->gas_cell last child i=gas_cell entry child i).
{ intros i I;destruct(handle_outside_handler child cr i Fc Gap I)as(Away & Hi).
unfold gas_cell;rewrite(f_equal fst End:memory last=memory final).
apply KeepF;first[lia|now right|left;right;exists i;auto|exact Away]. }
refine(paid_rejoin z last bs pl rows n bo arr tx log builder msg fence first ev child cr _
(proj1(proj1(proj2 Gz))) (proj2(proj2 Linked)) _ _ Fc Bottom Gap
(eq_trans(L 168 (or_introl eq_refl))AddrA)(eq_trans(L 176 (or_intror eq_refl))AddrK)Post).
- refine(paid_read_data z bs pl rows n bo arr tx log builder msg fence first final last End _ _ Final).
+ rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
+ rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- unfold active_child;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
Qed.
End Qz291c.

Module Qz291d.
Import Qzea5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz25bd Qz2819 Qz282d Qz2097 Qz2845 Qz2833 Qz2834 Qz2831 Qz2830 Qz2063 Qz1f41 Qz1f55 Qz3 Qz437 Qz160b Qz436 Qz1c5 Qz1c6 Qz13c1 Qzd57 Qzf43 Qzf Qz17 Qz2a3 Qz60f Qz10 Qz7e Qz84d Qz1a3 Qz5 Qz1d Qzc Qz9ec Qz1830 Qz5f.
Import Qzd62 Qz2068 Qz27f8 Qz2848.
Import Qz2ff Qz2849 Qz2877 Qzdfe Qz250.
Import Qz28b6 Qz1979.
Import Qz2100 Qz20fe Qz20b5 Qz28b7 Qz21ae Qz28c8 Qz1a44 Qz2430 Qz1ad0 Qz1c3f Qz22f6 Qz2e3 Qz162 Qz50 Qz1bf Qz2c4 Qz1c2.
Import Qz1a6b Qz28dc Qz21b4 Qz21b3 Qz210f Qz1a55.
Import Qz291c Qz2919 Qz2918 Qz2917 Qz1911.
Import Qz1c99.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).


Lemma launch_boundary_reads input ctxt s0 k lower sys cut x y kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
storage_key_order bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->input_floor_before start pl ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->past_meter head cut ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->cut<clock x ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
reserved_full_head start y bs tx msg fence first ->banked_buffer_head start y ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
switch_writer after_destruct_reads (dec_clock x)y j ->
(cleanup_step (dec_clock x)y j ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y) ->
read_head bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first y.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Sep Bank Run W Case Rest.
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head x Pr))as Ma.
destruct(switch_launch (dec_clock x)y j Ma Run W Case)as[Finish|(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End)].
{ exact(Rest Finish). }
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:layout_funding start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
all:apply(read_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first u y End).
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl Joint)as J.
pose proof(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n sponge_frontier<=w2n bs)by lia.
refine(creation_dispatch_reads cell dir floor packet stop (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J
(orders_memory msg tx x en eq_refl (proj1(proj2 G))) (readable_same bs tx msg fence first x en eq_refl Ready)
L H SP PL ltac:(lia) ltac:(lia) BA Bo Nib
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G) _).
refine(creation_read_warm head cell dir floor packet stop (w2n b) input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Sys Path) SP Bo _).
refine(creation_open_reads head cell dir floor packet stop (w2n b) input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Sys Path) SP Bo
(ex_intro _ ev(ex_intro _ rec(startup_stack_frame_eq y u ev rec (eq_sym End) St))) _).
refine(creation_launch_reads head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib (initialized_system_nibble_origin input ctxt s0 k sys _ head D Sys Path) Input Pl Bo).
destruct J as(_ & (c & r & a & d & Fr & Lo & Gap & Stack & _) & _).
exists c,r;auto. }
2:{
destruct Bank as(ev & rec & tail & root & stack & (St & _) & _).
exact(paid_dispatch_head_reads cell dir floor packet stop (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path (reached_trans _ _ _ _ _ _ Iter Site) Time Fund ltac:(lia) KeyGap Paid Fetch Call After B
(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl Joint)
(orders_memory msg tx x en eq_refl (proj1(proj2 G))) (readable_same bs tx msg fence first x en eq_refl Ready)
(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)
SP eq_refl PL O BA Low Nib Input Pl Bo
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)
(ex_intro _ ev(ex_intro _ rec(startup_stack_frame_eq y u ev rec (eq_sym End) St)))). }
destruct Bank as(ev & rec & tail & root & stack & ((E & R & _) & _) & Nest & Spill & _).
destruct(proj2 Sep ev rec tail(conj E(conj R Spill)))as(owns & (hp & _ & _ & _ & Ptr & Al & Cap & _) & _).
assert(Hp:heap_ptr_at u hp)by(change(heap_ptr_at(state_frame u)hp);rewrite <-End;exact Ptr).
exact(quiet_dispatch_reads (w2n b) input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M (declaration_base guestAst _ s0 D) U P Sys Path (reached_trans _ _ _ _ _ _ Iter Site) Time Fund ltac:(lia) KeyGap Quiet Fetch Call After B
(joint_frame _ _ _ _ _ _ _ _ _ _ _ _ (dec_clock x) en eq_refl Joint)
(orders_memory msg tx x en eq_refl (proj1(proj2 G))) (readable_same bs tx msg fence first x en eq_refl Ready)
(storage_layout_frame _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout) SP
(ex_intro _ hp(conj Hp(conj Al Cap))) PL Input).
Qed.
End Switch.
End Qz291d.

Module Qz291e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1c53 Qz2830 Qz2061 Qz2430 Qz13d2 Qz13cd Qz1f52 Qz46 Qz1b09 Qz2e3 Qzd8a Qz13a3 Qz90 Qz1b10 Qzef9 Qz1b90 Qz5 Qz2cd Qz2db Qz162 Qz1b08.
Import Qz282f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Qz2832 Qz245d Qz2891 Qz2890 Qz1a6b Qz1f55 Qz17 Qzdb Qze5 Qz4b Qz13ce Qz1911 Qz1c99 Qz1c3f Qz1b19 Qz2892 Qz20ad Qz50 Qz13d6 Qz454.

Import Qz2893 Qz284c Qz1b12 Qz2894 Qz1219.
Definition resumed_payload (s t:S):Prop:=
forall child rec p r tail,current_chain s child rec ((p,r)::tail) ->
startup_stack t p r /\ bank_excludes_record t p r /\full_packet t p r /\tail_full t tail /\
exists l,bank_placement t p r l /\gas_cell t p 88=panSem.Word l.

Lemma return_partition (start s en z t:S) child top ev rec tail bs tx msg fence first hp:
reserved_full_head start s bs tx msg fence first ->
resumed_payload s t ->
current_chain s child top ((ev,rec)::tail) ->epilogue_protected s en ->
readable_launcher bs tx msg fence first s ->ordered_head s ->heap_ptr_at s hp ->
w2n msg+176<=scratchStart ->mapped z ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
saved_exit en z ev rec bs tx msg fence first ->
(return_view z ev rec ->return_origin s z ev hp) ->packet_state t ev rec tail.
Proof.
intros (((c & r & frames & root & stack & Live & Nest & Ch & _) & X) & CR)
Next Current (High & _) Read Old Hp Low M End Exit Origin.
destruct(Next child top ev rec tail Current)as(New & Ex & Full & Tail & l & Place & Slot).
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold active_child in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(chain_determined s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((old & _ & (_ & Tl & _) & _) & _).
pose proof(parked_below s c r _ bs tx msg fence first hp Current Read (CR c r _ Current) Hp)as Below.
inversion Nest as[|root' stack0 p' pr' tl ch rc NP Frc BelowC Gapc];subst.
destruct(nested_frame_geometry _ _ _ NP)as((Fr & Gap & _) & _).
pose proof(proj1 Frc)as Bottom.
assert(St:driver_stack_placed t).
{ exists ev,rec;refine(conj Fr(conj _ (conj Gap New)));lia. }
destruct(saved_exit_suffix en z t ev rec bs tx msg fence first Low M St End Exit)as((_ & Obs & _) & _).
assert(Post:forall a,return_observed ev rec a ->memory t a=memory z a).
{ intros a Watch.
destruct End as[F|(h & u & H & Run & U)].
- now rewrite(f_equal (@memory 64 _) F:memory t=memory z).
- assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(L:startup_stack u ev rec)by(change(startup_stack(state_frame u)ev rec);now rewrite <-U).
rewrite(f_equal (@memory 64 _) U:memory t=memory u),<-(f_equal (@memory 64 _) H:memory h=memory z).
exact(proj2(proj2(catch_observed h u ev rec Mh Fr Gap L Run)) a Watch). }
specialize(Origin(ex_intro _ t(ex_intro _ l(conj Full(conj Slot(conj Place Post)))))).
split;[exact Full|split;[exact Tail|]].
refine(ordered_active_sep t ev rec tail _ Full Tail).
refine(ordered_advance s t ev rec tail hp (proj1(proj1(Old c r _ Current))) _ _ _).
- intros p q I;exact(Below p q(or_intror I)).
- intros p q I.
destruct(nested_records_above _ _ _ _ _ NP p q I)as(Above & Fp).
refine(parked_allocations_high s t ev p q _ Fp Above (Tl p q(or_intror I))).
intros a A;rewrite Obs;[apply High;change(w2n heap_limit)with scratchStart;lia|].
split;[now right|intro Bad;subst a;rewrite frame_slot_offset in A by(pose proof(w2n_lt ev);lia);lia].
- intros b len Alloc;apply Origin.
exact(proj1(packet_header_band_back z t ev rec Fr Full (fun a W=>Post a(or_introl W))) b len Alloc).
Qed.
End Qz291e.

Module Qz291f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.
Import SourceSemantics.
Import Qzed7 Qz246c Qz4f8 Qzdb Qz3 Qz46 Qze5 Qzd8a Qz45b Qz7 Qz17 Qz4eb Qzedb Qzef9 Qz7e Qz96b Qzed3 Qz5 Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz1219.

Definition resumed_slots (s t:S) ev:Prop:=
(forall i,i=8 \/ i=88 \/ i=232 ->gas_cell t ev i=gas_cell s ev i) /\
exists sp cap,gas_cell t ev 16=panSem.Word sp /\gas_cell t ev 232=panSem.Word cap /\w2n sp<=w2n cap.

Lemma push_slots (s t:S) ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->parent_push_fits s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
(exists rv,r=Some(panSem.Return rv)) /\globals t=globals s /\resumed_slots s t ev.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top) Fit Width Run Flow.
unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(Full & _);lia. }
destruct(room_push_bank_fields s t ev base sp cap fp top rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit) Low Gap Hi Lo Floor Ordered Top Width Run)as(G & _).
split;[now exists rv|split;[exact G|split]].
- intros i I;unfold gas_cell;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ unfold outside_interval;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in *;change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]];discriminate Eq.
- destruct(room_push_placed s t ev base sp cap fp top rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit) Low Gap Hi Lo Floor Ordered Top Width Run)
as(b & h & c & _ & _ & _ & H & C & L & _).
exists h,c;auto.
Qed.

Lemma discard_push_slots (s t:S)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
parent_push_fits s ev ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
r=None /\globals t=globals s /\resumed_slots s t ev.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz7e.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
split;[reflexivity|exact(proj2(push_slots en z ev _ M Fr Ev Stack Bank Width Body Logic.I))].
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv & Bad) & _);discriminate Bad.
Qed.
End Qz291f.

Module Qz2920.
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
Import panSem.
Import lemmas.
Import SourceSemantics Parameters.
Import asm.
Import alignment.
Import ffi.
Import Qz1219 Qz1b12 Qzdb Qz13d2 Qz13cd Qz1b69 Qz46 Qz2e3 Qzd8a Qz17 Qz13a3 Qz1c41 Qz1b10 Qz60f Qz1c40 Qz206c Qzef9 Qz5 Qz1d Qz2cd Qz1b67.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Lemma resume_packet {F}(start s y:state 64 F) lower ev rec parent prev rest:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock s ->clock y<=clock s ->
packet_full_head start s ->current_chain s ev rec ((parent,prev)::rest) ->
observed_equal s y parent prev ->
startup_stack y parent prev ->bank_excludes_record y parent prev ->
packet_state y parent prev rest ->
(exists l,bank_placement y parent prev l /\gas_cell y parent 88=panSem.Word l) ->
packet_full_head start y.
Proof.
intros M Base U0 P0 Low Clk ((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & L & PB) & X)
Chain Obs St Ex Packet (l & Place & Slot).
assert(U:unpaired_releases_from Qz1d.entry_call start(lower+1)).
{ intros p s0 f args b ls sh Ok At C Q Time;exact(U0 p s0 f args b ls sh Ok At C Q ltac:(lia)). }
assert(P:saved_pair_words Qz1d.entry_call start(lower+1)).
{ intros tag a scratch frame At Time;exact(P0 tag a scratch frame At ltac:(lia)). }
pose proof St as(Act & Cur & _).
destruct(X ev rec _ Chain)as((old & _ & (_ & Tl & _) & _) & _ & _ & Parked).
destruct Chain as(E & R & Chain).
unfold active_child in E,Ec;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst frames.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_ & V & _);unfold gas_cell in *;congruence. }
subst p1.
destruct(nested_frame_geometry _ _ _ NP)as((FrP & GapP & _) & _).
assert(Obs16:forall i,List.In i[16;48;56] ->gas_cell y prev i=gas_cell s prev i).
{ intros i I;unfold gas_cell;apply Obs;apply(band_observes_link parent prev prev i GapP(or_introl eq_refl));
[destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(executing_resumed_parent start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(preserve_driver_chains start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY & LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro Collision;subst a;rewrite frame_slot_offset in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in *;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(parked_banks_observed s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_ & Ok);exact Ok. }
split.
- exists parent,prev,rest,root,stack0.
exact(conj(conj St(conj Ex Rec))(conj NP(conj SpY(conj LY PBy)))).
- intros q v tail (Q & V & Ch).
unfold active_child in Q,Act;rewrite Act in Q;injection Q as <-;rewrite Cur in V;injection V as <-.
pose proof(chain_determined _ _ _ _ Ch _ SpY)as Eq1;injection Eq1 as ->.
split;[exists l;exact(conj(conj St(conj Ex Rec))(conj Packet(conj Place Slot)))|].
exact(parked_packets_frame s y root stack0 parent prev rest NP (fun p b I=>Tl p b(or_intror I)) Parked High).
Qed.
End Qz2920.

Module Qz2921.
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

Import Qz1219 Qz1b12 Qz274c Qz2216 Qz1979 Qz1a55 Qz1a6b Qz2920 Qz245d Qz2304 Qz1f55 Qzdb Qz454 Qz34d Qz46 Qz250 Qz1c5 Qz1c6 Qz2e3 Qzd57 Qzf Qz17 Qz1c41 Qz1b10 Qz60f Qz1911 Qzef9 Qz50 Qz5 Qz1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz291f Qz245e Qz246c Qz150 Qz13c6 Qz2f5 Qz204c Qz13be Qz2b2 Qzd8a Qze5 Qz2cd Qz1b19 Qz843.

Lemma resumed_stack_shape (start x en z:S) child rec parent prev kind message rest rv bs pl rows n bo arr tx log buf msg fence first:
packet_full_head start x ->return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en ->
return_bank en parent prev ->
mapped en ->evaluate(Qz34d.finish_body,en)=(Some(panSem.Return rv),z) ->
active_child z parent ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->
w2n(load_table(memory x)rec 48)<=w2n prev ->resumed_slots en z parent ->
startup_stack z parent prev /\bank_excludes_record z parent prev /\
exists l,bank_placement z parent prev l /\gas_cell z parent 88=panSem.Word l.
Proof.
intros (_ & All) (Chain & Link & NZ & Fc & Lo & Gap & Above & Fr & Room & Act & Cur & EnLink)
(High & Keys & _) (_ & e & q & p & r & tag & m & (Ev & R & (ew & Empty) & _) & L & _ &
(base & old & cap & B & _ & C & _ & Limit & Bottom & End) & _)
(_ & Apart) M Run A Rc Mark (Keep & sp & cap' & H & Cp & Size).
unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-;rewrite Cur in R;injection R as <-.
destruct L as(Eq & _);rewrite(proj1 EnLink)in Eq;injection Eq as <-.
rewrite Keep,C in Cp by auto;injection Cp as <-.
destruct(All child rec _ Chain)as((l0 & ((_ & _ & a & b & E & D & _ & _ & _ & Tag) & _) ) & (l & Place & Slot) & _).
unfold active_child in E;rewrite (proj1 Chain) in E;injection E as <-;rewrite (proj1(proj2 Chain))in D;injection D as <-.
destruct Tag as[Bad|Valid];[rewrite(proj1(proj2(proj2 Link)))in Bad;injection Bad as Eq;contradiction|].
destruct(saved_words_valid _ _ Valid)as(_ & _ & Low & Ordered & _).
destruct(finish_frame_ptr en z rec rv (proj1 M) Cur Run)as(Fp & Top).
assert(Word:forall i,i<=56 ->load_table(memory en)rec i=load_table(memory x)rec i).
{ intros i Sm;unfold load_table;rewrite High;[reflexivity|].
change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia. }
rewrite Word in Fp,Top by lia.
assert(Bz:gas_cell z parent 8=panSem.Word base)by(rewrite Keep by auto;exact B).
assert(Cz:gas_cell z parent 232=panSem.Word cap)by(rewrite Keep by auto;exact C).
split.
- split;[exact A|split;[exact Rc|split]].
+ exists ew;rewrite(run_keeps_key _ _ empty_key_call_graph (Qz34d.finish_body,en)(proj1 M) eq_refl _ _ Run);exact Empty.
+ exists base,sp,cap,(load_table(memory x)rec 56),(load_table(memory x)rec 48).
refine(conj Bz(conj H(conj Cz(conj Size(conj Limit(conj Bottom(conj End(conj Top(conj Fp(conj Low(conj Ordered _)))))))))));lia.
- split.
+ exists base,cap,(load_table(memory x)rec 48);exact(conj Bz(conj Cz(conj Top(conj Mark(Apart base cap B C))))).
+ assert(Q:forall i,i=8 \/ i=88 \/ i=232 ->gas_cell z parent i=gas_cell x parent i).
{ intros i I;rewrite Keep by exact I;unfold gas_cell;apply High;change(w2n heap_limit)with scratchStart.
pose proof(proj1 Fr);pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in *.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split;[intros b c;rewrite !Q by auto;apply Place|rewrite Q by auto;exact Slot].
Qed.
End Qz2921.

Module Qz2922.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b06 Qz245d Qz2304 Qz34d Qz46 Qz1b09 Qzd8a Qz17 Qz13a3 Qz90 Qz1c41 Qz1b0a Qz1840 Qz5 Qz67b Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition parked_words (s t:S) p:Prop:=
forall b len,relocated_segment s p b len ->forall a,contained_word b len a ->memory t a=memory s a.

Lemma returned_tail_full (start x en z:S) child rec parent prev rest kind message bs tx msg fence first rv:
packet_full_head start x ->
return_parent x en child rec parent prev kind message rest ->
mapped en ->evaluate(Qz34d.finish_body,en)=(Some(panSem.Return rv),z) ->
saved_exit en z parent prev bs tx msg fence first ->
tail_full en ((parent,prev)::rest) ->
(forall p r,List.In(p,r)rest ->parked_words en z p) ->
tail_full z rest.
Proof.
intros ((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & _) ((E & R & Chain) & _) M Run Exit Packets Keep.
unfold active_child in Ec,E;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
pose proof(Packets parent prev (or_introl eq_refl))as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
refine(tail_full_reserved en z root stack0 parent prev rest hp NP (fun p r I=>Packets p r (or_intror I)) H
(proj1(evaluate_invariants _ _ _ _ Run)) _ _ (fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(resuming_marked_heap_floor Qz34d.finish_body en z low _ (proj1 M) _ _ _ A Run Logic.I);
vm_compute;reflexivity.
- intros a Above;apply(proj1(proj2(proj2 Exit))).
split;[now right|];intro Eq;subst a.
destruct(nested_frame_geometry _ _ _ NP)as((_ & Gap & _) & _).
rewrite frame_slot_offset in Above by(pose proof(w2n_lt parent);lia);lia.
Qed.
End Qz2922.

Module Qz2923.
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

Import Qz1219 Qz1b12 Qz274c Qz2216 Qz1979 Qz1a55 Qz245e Qz1a6b Qz291e Qz291f Qz2921 Qz246c Qz2304 Qz1f55 Qzdb Qz454 Qz34d Qz44c Qz25f Qz250 Qz1c5 Qz1c6 Qz1b09 Qz2e3 Qzd57 Qzf Qz17 Qzef9 Qz7e Qz50 Qz843 Qz1c99 Qz5 Qz2cd.
Import Qz2830 Qz282f.
Import Qz2922.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem payload_cleanup (x y:S) j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->
ordered_head x ->

finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz34d.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_bank en p r /\parked_return_entry bs pl rows n bo arr tx log buf msg fence first en /\
(exists rv,result=panSem.Return rv) /\resumed_slots en z p /\full_packet z p r /\
tail_full en ((p,r)::tail) /\(forall q pr,List.In(q,pr)tail ->parked_words en z q)) ->resumed_payload x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Ord Credit Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
2:{ destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_intror(ex_intro _ exn eq_refl)))as(_ & _ & (rv & Bad) & _);discriminate Bad. }
pose proof(Credit mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Exit & _).
destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Room & Entry & _ & Slots & PacketZ & AllEn & Keep).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1 & R1 & Sp).
pose proof Current as(C2 & R2 & Sp2).
rewrite C1 in C2;injection C2 as <-;rewrite R1 in R2;injection R2 as <-.
pose proof(chain_determined _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as <- <- <-.
assert(Older:tail_full y tail).
{ change(tail_full (state_frame y) tail);rewrite End,Back.
exact(returned_tail_full start x en z child rec p r tail kind m bs tx msg fence first rv
(proj1 Full) Parent Me Call Exit AllEn Keep). }
assert(Packet:full_packet y p r).
{ change(full_packet (state_frame y) p r);rewrite End,Back;exact PacketZ. }
pose proof(saved_mark_bound x rec p r kind m
(proj2(Ord child rec _ Current) child rec (or_introl eq_refl))
(proj1(proj2 Parent))(proj1(proj2(proj2 Parent))))as Mark.
pose proof(resumed_stack_shape start x en z child rec p r kind m tail rv bs pl rows n bo arr tx log buf msg fence first
(proj1 Full) Parent Protection Entry Room Me Call (proj1 Exit) (proj1(proj2 Exit)) Mark Slots)as Shape.
assert(Post:startup_stack y p r /\bank_excludes_record y p r /\exists l,bank_placement y p r l /\gas_cell y p 88=panSem.Word l).
{ change(startup_stack (state_frame y) p r /\bank_excludes_record (state_frame y) p r /\
exists l,bank_placement (state_frame y) p r l /\gas_cell (state_frame y) p 88=panSem.Word l).
rewrite End,Back;exact Shape. }
destruct Post as(St & Ex & L).
exact(conj St(conj Ex(conj Packet(conj Older L)))).
Qed.
End Cleanup.
End Qz2923.

Module Qz2924.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import Qz1f58 Qz22ff Qz1f4e Qz22fe Qzd62 Qz2a5 Qz1 Qz2bc Qz1715 Qz1a85 Qz2016 Qz1f52 Qze5 Qz1b09 Qz11f8 Qzd57 Qz260 Qz11fc Qz11fa Qz17 Qz1af8 Qzefa Qz1b90 Qzdea Qz5 Qz67b Qz9fd Qz1ad8.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma frozen_from_rows {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->apart_from(packet_allocations x parent)r) ->
packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & (rn & N & Cap & Dir & T & Rt & O & Ext & Cv) & Floor) Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q & I & E).
destruct Rt as(h & old & fresh & warm & Lay).
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(reusable_address_unique s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.

Theorem success_frozen_rows {F}(x s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf address msg fence first lo p:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
w2n log+journal_bytes<=w2n tx ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
evaluate(incorporate_success_call,s)=(None,t) ->
packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Current Older E.
destruct(packet_live_rows s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Current)
as(L0 & R0 & A0).
destruct(packet_live_rows x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Older)
as(L1 & R1 & A1).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 L1 R0 R1)
as(L & Rows & Sub).
assert(RowAway:forall r,List.In r L ->apart_from(packet_allocations s parent)r)
by(intros r I;exact(A0 r(proj1(Sub r I)))).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Ix))as(hp & old & fresh & warm & Lay & _).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
pose proof(protected_success_word s t child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Chain (or_introl eq_refl) Pk M Fr Above Ch Ix Logs Floor hp old fresh warm (conj Lay(proj2 Ix)) E)as Keep.
destruct(success_heap_growth s t hp M H A Max E)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Keys:forall k,List.In k [strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(full_globals_sound k _ (preserves_key_sound k 12) _ _ s t _ (proj1 M) E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a)
by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,apart_from(packet_allocations s parent)r ->
forall b len a,instance_segments r b len ->contained_word b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold contained_word in Cell;split;[lia|].
intros base0 k Alloc;pose proof(Away base0 k b len Alloc Seg)as Clear;unfold segment_apart in Clear;lia. }
refine(frozen_from_rows x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r I;exact(A1 r(proj2(Sub r I))). }
refine(success_rows_post s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _ (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) _ Pt Al Span).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros a [[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
* apply Early;unfold contained_word in B;lia.
* apply Early;unfold contained_word in T;lia.
* apply LK;right;right;now left.
* apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r (RowAway r Inner)b len a S W(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S)))).
* apply Early;unfold contained_word in J;lia.
Qed.
End Qz2924.

Module Qz2925.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz22fb Qz1925 Qz2924 Qz1d6e Qz1f41 Qz21af Qzd62 Qzefc Qzf0a Qz47e Qz3 Qz1 Qzf16 Qz1a85 Qz2016 Qze5 Qzd57 Qz17 Qz47f Qz50 Qz5 Qz162 Qzde9.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Section Storage.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Let builder:=BuilderKeyBuffer buf.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Local Abbreviation frozen:=(fun x s:state 64 F=>fun p=>packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).

Lemma frozen_heap (x s t:state 64 F) p hp top:
table_heap_frame s t hp top ->
(forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
frozen x s p ->frozen x t p.
Proof.
intros Frame Keys Live.
destruct(packet_live_rows x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L & Rows & Sep).
exact(frozen_from_rows x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L
(rows_heap_step s t hp top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Rows Frame Keys Before After) Sep).
Qed.

Lemma frozen_frame (x s t:state 64 F) p:
state_frame t=state_frame s ->frozen x s p ->frozen x t p.
Proof.
intros Frame Live.
destruct(packet_live_rows x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L & Rows & Sep).
exact(frozen_from_rows x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L
(rows_frame_step s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Before After Frame Rows) Sep).
Qed.

Lemma rollback_frozen (x s t:state 64 F) child bound account storage p:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->
frozen x s p ->frozen x t p.
Proof.
intros M Ch Fr Access Links Call Live.
destruct(packet_live_rows x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L & R0 & Sep).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).

pose proof(child_access_rows_frame s en bound child account storage eq_refl Access)as Ra.
assert(R1:floored_rows en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L)
by exact(rows_frame_step s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
refine(frozen_from_rows x (set_locals(locals s)last) p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L _ Sep).
refine(rows_frame_step last (set_locals(locals s)last) bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(access_rollback_rows en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After R1 Name Fr Ra Links Body).
Qed.

Lemma frozen_high (x s t:state 64 F) p:
memaddrs t=memaddrs s ->be t=be s ->
(forall key,List.In key storage_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
frozen x s p ->frozen x t p.
Proof.
intros D B G W Live.
pose proof Live as(_ & (_ & _ & _ & _ & _ & _ & (h & _ & _ & _ & H & A & Cap & _) & _) & _).
refine(frozen_heap x s t p h h _ _ Live).
- constructor;[exact H|unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|
apply G;cbn;tauto|apply G;cbn;tauto|exact D|exact B|].
intros;apply W;change(w2n h<=scratchStart)in Cap;lia.
- intros k I;apply G;cbn in I|-*;tauto.
Qed.
End Storage.
End Qz2925.

Module Qz2926.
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
Import Qzed7 Qz4f8 Qzdb Qz3 Qz485 Qz95e Qz120d Qz2be Qze5 Qz11f4 Qz4f4 Qzf21 Qzd8a Qz11f8 Qz45b Qz7 Qz17 Qz1210 Qz961 Qz487 Qzf20 Qzedb Qz47f Qz1211 Qz1c51 Qzef9 Qz7e Qz1c50 Qzed3 Qz5 Qz1216 Qz4b.
Import Qz287c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2329 Qz28a0 Qz2925 Qz246c Qz24f2 Qz21af Qzd62 Qzdb Qz485 Qz2a5 Qz120c Qz120d Qz2be Qz2016 Qz46 Qze5 Qzd8a Qz11f8 Qzd57 Qz45f Qz17 Qz487 Qz47f Qzef9 Qz5 Qz13e9 Qz2328 Qz1216.
Import Qz291f Qz96b Qz2cd Qz50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma slot_prefix (s u t:S) ev:
(forall i,i=8 \/ i=88 \/ i=232 ->gas_cell u ev i=gas_cell s ev i) ->
resumed_slots u t ev ->resumed_slots s t ev.
Proof. intros Keep (H & Z);split;[intros i I;rewrite H,Keep by exact I;reflexivity|exact Z]. Qed.

Lemma retdata_slots {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
forall i,i=8 \/ i=16 \/ i=88 \/ i=232 ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intros i I;unfold gas_cell;set(a:=(ev+n2w i)%w).
assert(Above:w2n ev<=w2n a)by(unfold a;rewrite frame_offset by(first[exact Fr|lia]);lia).
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;unfold a in Eq;cbn in J;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[right;change(w2n heap_limit<=w2n ev)in Low;lia|exact Sep].
Qed.

Theorem message_result_slots (s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
parent_push_fits s ev ->r=None /\resumed_slots s t ev.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I (or_introl V) SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(retdata_slots s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:parent_push_fits u ev)by(unfold parent_push_fits,cell_nat in *;rewrite !Keep by auto;exact Fit).
assert(Paid:r=None /\globals t=globals u /\resumed_slots u t ev).
{ destruct Q as[->| ->].
- exact(discard_push_slots u t [message_flag_argument 0] ev rec r Mu Fr (proj1 Iu) Fu Push Flow).
- exact(discard_push_slots u t [message_flag_argument 1] ev rec r Mu Fr (proj1 Iu) Fu Push Flow). }
split;[exact(proj1 Paid)|exact(slot_prefix s u t ev (fun i J=>Keep i ltac:(tauto))(proj2(proj2 Paid)))].
Qed.

Theorem creation_result_slots (s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in

mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
r=None /\resumed_slots s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i [8;16;232] ->gas_cell x ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(return_bank_frame s x ev rec Slots Bank)as Bk.
assert(Sx:startup_stack x ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
destruct(discard_push_slots x z [Var Local(strlit "av")] ev rec r Mx Fr Sx (proj1 Bk) Push Flow)as(E & _ & Z).
split;[exact E|].
change(resumed_slots s (state_frame t) ev);rewrite End.
refine(slot_prefix s x z ev _ Z).
intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz2926.

Module Qz2927.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz25bd Qz21b3 Qz1a55 Qz204f Qz1a6b Qz25cb Qz289b Qz291f Qz2926 Qz246c Qz1f4e Qz13e7 Qzd62 Qzf0a Qzdb Qz1 Qz120d Qz2be Qz2bc Qz150 Qz46 Qze5 Qz1b09 Qz2e3 Qzd8a Qz113c Qz11f8 Qzd57 Qz1ad0 Qz11fc Qz17 Qz1208 Qz47a Qz487 Qz47f Qz1ae8 Qz10 Qz1af8 Qz50 Qz13e8 Qz1b90 Qz5 Qze5f Qzc Qz1197 Qz1ad4.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem failed_arm_slots (s u v:S) child parent previous o:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\resumed_slots s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu (or_introl Zero) View Roll W)as(_ & Ja & Ia & _ & High & _).

destruct(message_result_slots c v failed_message_result parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) Mc Fr Ic FC Tail Flow (proj1 Bc))as(NoneR & Done).
split;[exact NoneR|refine(slot_prefix s c v parent _ Done)].
pose proof(mapped_preserved _ _ _ _ Roll Mu)as Ma.
pose proof(failed_accounting_frame a c parent None (proj1 Ma)(proj1(proj1 Ia)) Account)as Keep.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
intros j J;unfold gas_cell;rewrite Keep.
- apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma success_slots (u c:S) child parent previous:
let builder:=BuilderKeyBuffer buf in
frame_record parent ->mapped u ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->

reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,c) ->
forall i,i=8 \/ i=88 \/ i=232 ->gas_cell c parent i=gas_cell u parent i.
Proof.
intros builder Fr Mu Above Ch Iu Cu Pu Logs Fu Succ.
assert(Site:Qz1ae8.owned_success_layouts u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L (fun _=>False) _ _ _ _ _).
- intros q H;left;now left.
- intros q [].
- intros l d k T U V W X q [].
- intros base len Seg q []. }
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
destruct(owned_success_indexed_layout u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm
Mu Fr Above Ch (proj1 Iu) L (Site _ _ _ _ L) Succ)as(top & _ & _ & _ & Fields & _).
pose proof(proj1 L)as(H & Al & Max & _).
destruct(return_collection u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch H Max Al Pu Succ)as(_ & l & Sl & Sc & _).
intros i [->|[->| ->]];[apply Fields;cbn;tauto|congruence|apply Fields;cbn;tauto].
Qed.
Theorem accounting_slots (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\resumed_slots s v parent.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(failed_arm_slots s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

destruct(message_result_slots c v cleanup_result parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_intror eq_refl) Mc Fr Ic FC Tail Flow (proj1 Bc))as(NoneR & Done).
split;[exact NoneR|refine(slot_prefix s c v parent _ Done)].
intros i I;rewrite(success_slots u c child parent previous Fr Mu Above Ch Iu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Succ i I).
unfold gas_cell;now rewrite Mem.
Qed.
End Return.
End Qz2927.

Module Qz2928.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz1b06 Qz2a5 Qz2be Qz46 Qze5 Qz2bf Qz1b09 Qz1c2d Qz2b8 Qzd8a Qz17 Qz1b13 Qz7e Qz5 Qz11f1 Qz162 Qz2b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma copy_release_full (x s t:S) (ev rec:word 64) r:
mapped x ->frame_record ev ->active_child s ev ->
w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->evaluate(cleanup_release,s)=(r,t) ->full_packet x ev rec ->full_packet t ev rec.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(mapped_preserved _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(selected_copy_frame x s scratchStart (w2n rec)(proj1 Mx) End Range Copy)as K.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK1:FLOOKUP(globals s)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr")).
{ exact(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 8) cleanup_copy
ltac:(vm_compute;reflexivity) x s _ (proj1 Mx) Copy). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 8) cleanup_release
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run). }
refine(full_packet_frame x t ev rec Gi (eq_trans Dom Dx) _ _).
- intros low(h & Ph & B);exists h;split;[unfold heap_ptr_at;rewrite HK2,HK1;exact Ph|exact B].
- pose proof Gi as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros a A;rewrite HK.
+ apply K;destruct(active_cell_classify x ev rec hp a (full_pair _ _ _ Gi) Fe H A);lia.
+ destruct(parent_cells_low x ev rec hp a (full_pair _ _ _ Gi) Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qz2928.

Module Qz2929.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz1a59 Qz1f52 Qzf0b Qz5 Qz67b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition older_interval (s:S) parent bs tx msg fence first q:Prop:=
exists owns b len,runtime_tables_owning s bs tx msg fence first owns /\
owns b len /\w2n msg+176<=w2n b /\contained_word b len q /\
forall d k,packet_allocations s parent d k ->w2n b+len<=w2n d.

Definition keeps_older (s t:S) parent bs tx msg fence first:Prop:=
forall q,older_interval s parent bs tx msg fence first q ->memory t q=memory s q.

Lemma older_low (s:S) parent bs tx msg fence first q:
older_interval s parent bs tx msg fence first q ->w2n q+8<=scratchStart.
Proof.
intros(owns & b & len & (h & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
& Held & _ & (Lo & Hi) & _).
destruct(Bounds b len Held)as(_ & _ & Limit);change(w2n h<=scratchStart)in Max;lia.
Qed.

Lemma older_compose (s u t:S) parent bs tx msg fence first:
preserves_reservations s u bs tx msg fence first ->
(forall b len,packet_allocations u parent b len ->packet_allocations s parent b len) ->
keeps_older s u parent bs tx msg fence first ->keeps_older u t parent bs tx msg fence first ->
keeps_older s t parent bs tx msg fence first.
Proof.
intros Pass Back First Second q Old.
rewrite <-(First q Old);apply Second.
destruct Old as(owns & b & len & R & Held & High & Cell & Gap).
exists owns,b,len;split;[exact(Pass owns R)|split;[exact Held|split;[exact High|split;[exact Cell|]]]].
intros d k A;exact(Gap d k (Back d k A)).
Qed.
End Qz2929.

Module Qz292a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz2be Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz17 Qz7e Qz5 Qz11f1 Qz2b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_older (s t:S) ev r:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(cleanup_release,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
intros;apply HK;lia.
Qed.

Lemma copy_release_older ( x s t:S) (ev rec:word 64) r:
mapped x ->frame_record ev ->active_child s ev ->
w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->evaluate(cleanup_release,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory x a.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(mapped_preserved _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(selected_copy_frame x s scratchStart (w2n rec)(proj1 Mx) End Range Copy)as K.
intros a Low;rewrite(release_older s t ev r M Fe Ev Run a Low);apply K;now left.
Qed.
End Qz292a.

Module Qz292b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz291f Qzdb Qz485 Qz2f5 Qz1 Qz352 Qz34d Qz151 Qz2be Qz2bc Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qz47d Qz17 Qz487 Qz47f Qz7e Qz5 Qz47c Qz11f1 Qz2b7 Qz131.
Import Qz1b09 Qz2928.
Import Qz2929 Qz292a.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma slots_after (base0 x t:S) ev:
resumed_slots base0 x ev ->
(forall i,i=8 \/ i=16 \/ i=88 \/ i=232 ->gas_cell t ev i=gas_cell x ev i) ->
resumed_slots base0 t ev.
Proof.
intros (K & h & c & H & C & L) Keep;split.
- intros i I;rewrite Keep by tauto;apply K;exact I.
- exists h,c;rewrite !Keep by auto;auto.
Qed.

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma copy_release_slots (base0 x s t:S) (ev rec:word 64) r:
mapped x ->frame_record ev ->active_child s ev ->
w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->evaluate(cleanup_release,s)=(r,t) ->resumed_slots base0 x ev ->resumed_slots base0 t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(mapped_preserved _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(selected_copy_frame x s scratchStart (w2n rec)(proj1 Mx) End Range Copy)as K.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
refine(slots_after base0 x t ev Gi _).
intros i I;unfold gas_cell;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.

Lemma message_dispatch_slots (en s last:S) result parent prev kind bs tx msg fence first:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached Qz34d.finish_body en finish_dispatch s ->
frame_record parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)) ->
(forall p v o,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\resumed_slots en v parent /\full_packet v parent prev /\keeps_older en v parent bs tx msg fence first) ->
(exists rv,result=panSem.Return rv) /\resumed_slots en last parent /\full_packet last parent prev /\keeps_older en last parent bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=failed_message_arm \/p=returned_message_arm) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists failed_message_arm;now split;[left|].
- exists returned_message_arm;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u (Some q) Pick Flow)as(p & Which & Arm).
pose proof(proj1(Account p u _ Which Arm Flow))as Bad;discriminate Bad.
- destruct(Transfer u None Pick (or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }

destruct(Account p u None Which Arm (or_introl eq_refl))as(_ & Slots & Packet & Keep).
split;[now exists rv|split].
2:{ split.
2:{ intros q Old;rewrite(copy_release_older u t last parent prev _ (mapped_preserved _ _ _ _ Pick M)
Fr Ev Gap (Range p u Which Arm) Run Release (q:word 64) (older_low en parent bs tx msg fence first q Old)).
exact(Keep q Old). }
exact(copy_release_full u t last parent prev _ (mapped_preserved _ _ _ _ Pick M)
Fr Ev Gap (Range p u Which Arm) Run Release Packet). }
exact(copy_release_slots en u t last parent prev _ (mapped_preserved _ _ _ _ Pick M)
Fr Ev Gap (Range p u Which Arm) Run Release Slots).
Qed.
End Qz292b.

Module Qz292c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Parameters.
Import SourceSemantics.
Import Qz1b06 Qzed7 Qz1219 Qz1b12 Qz291f Qzdb Qz3 Qz46 Qze5 Qz1b09 Qzd8a Qz7 Qz17 Qz4eb Qzedb Qz1b10 Qz1b13 Qzef9 Qz7e Qz96b Qzed3 Qz5 Qz2cd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition return_log (s:S) ev rec:=exists l,gas_cell s ev 88=panSem.Word l /\bank_placement s ev rec l.

Lemma push_full (s t:S) ev rec rv:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->parent_push_fits s ev ->
return_log s ev rec ->full_packet s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->full_packet t ev rec.
Proof.
intros M Fr Ev (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top) Fit
(l & Slot & Place) Full Width Run.
unfold parent_push_fits,cell_nat in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(room_push_bank_fields s t ev base sp cap fp top rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit) Low Gap Hi Lo Floor Ordered Top Width Run)as(G & _).
pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
pose proof(full_pair s ev rec Full)as Pair.
refine(full_packet_frame s t ev rec Full (proj1(evaluate_invariants _ _ _ _ Run)) _ _).
- intros low;rewrite G;auto.
- intros a Own.
apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap (proj1 Fit) (proj2 Fit)
ltac:(pose proof(w2n_lt ev);lia) Width Run).
+ assert(Apart:(forall q,gas_cell s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as <-;exact Bound. }
destruct(bank_misses_packet s ev rec base (w2n cap) hp Pair Fr H Low Gap Apart a Own);unfold outside_interval;lia.
+ destruct(active_cell_classify s ev rec hp a Pair Fr H Own)as[Below|(_ & Away)];[|apply Away;cbn;auto].
intro Eq;subst a;destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Pf.
rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma discard_push_full (s t:S)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
full_packet t ev rec.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Bank Place Full Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz7e.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
pose proof(push_full en z ev rec _ M Fr Ev Stack Bank Place Full Width Body)as Post.
refine(full_packet_frame z _ ev rec Post eq_refl _ _);intros;assumption || reflexivity.
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv & Bad) & _);discriminate Bad.
Qed.
End Qz292c.

Module Qz292d.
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
Import Qz1b06 Qz2329 Qz2926 Qz292c Qz246c Qz24f2 Qzd62 Qz1bf6 Qzdb Qz485 Qz95e Qz120d Qz2be Qz46 Qze5 Qz11f4 Qz1b09 Qz1c2d Qzd8a Qz11f8 Qz17 Qz1210 Qz961 Qz487 Qz47f Qz1b00 Qz1211 Qzef9 Qz50 Qz96b Qz1c50 Qz5 Qz2cd Qz2328 Qz162 Qz1216 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma log_slots (s t:S) ev rec:
(forall i,i=8 \/ i=88 \/ i=232 ->gas_cell t ev i=gas_cell s ev i) ->
return_log s ev rec ->return_log t ev rec.
Proof.
intros Keep (l & Slot & Pl);exists l;split;[rewrite Keep by auto;exact Slot|].
intros base cap;rewrite !Keep by auto;apply Pl.
Qed.

Lemma data_apart (s:S) ev rec hp a:
full_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->owned_packet_cell s ev a ->
forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w.
Proof.
intros F Fr Hp A j J Eq;subst a.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct(parent_cells_low s ev rec hp _ (full_pair _ _ _ F) Fr Hp A)as[E|[E|E]];
try apply(f_equal w2n)in E;cbn in J;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma retdata_full (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
full_packet s ev rec ->full_packet t ev rec.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intro Full.
refine(full_packet_frame s t ev rec Full (proj1(evaluate_invariants _ _ _ _ Run)) _ _).
- intros low(h & Ph & B);unfold heap_ptr_at in Ptr,Ph;rewrite Ptr in Ph;injection Ph as <-.
exists top;split;[exact Hst|lia].
- intros a Own.
pose proof(data_apart s ev rec hp a Full Fr Ptr Own)as Sep.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
+ destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
+ pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[|exact Sep].
destruct(active_cell_shape_hp s ev rec hp a (full_pair _ _ _ Full) Fr Ptr Own)as[H|[H|[->| ->]]].
* now left.
* right;change scratchStart with (w2n heap_limit)in H;lia.
* right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit<=w2n ev)in Low;lia.
* right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit<=w2n ev)in Low;lia.
Qed.

Theorem message_result_full (s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
parent_push_fits s ev ->return_log s ev rec ->full_packet s ev rec ->full_packet t ev rec.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I (or_introl V) SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(retdata_slots s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:parent_push_fits u ev)by(unfold parent_push_fits,cell_nat in *;rewrite !Keep by auto;exact Fit).
intros Log Full.
pose proof(log_slots s u ev rec (fun i J=>Keep i ltac:(tauto)) Log)as L.
pose proof(retdata_full s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData Full)as F.
destruct Q as[->| ->].
- exact(discard_push_full u t [message_flag_argument 0] ev rec r Mu Fr (proj1 Iu) Fu L F Push Flow).
- exact(discard_push_full u t [message_flag_argument 1] ev rec r Mu Fr (proj1 Iu) Fu L F Push Flow).
Qed.

Theorem creation_result_full (s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in

mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_log s ev rec ->full_packet s ev rec ->full_packet t ev rec.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i [8;16;232] ->gas_cell x ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(return_bank_frame s x ev rec Slots Bank)as Bk.
assert(Sx:startup_stack x ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
intros Log Full.
assert(Lx:return_log x ev rec).
{ refine(log_slots s x ev rec _ Log);intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Fx:full_packet x ev rec).
{ pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
refine(full_packet_frame s x ev rec Full Dx _ _);[intros low;rewrite G;auto|].
intros a A;exact(Clear a(data_apart s ev rec hp a Full Fr H A)). }
change(full_packet (state_frame t) ev rec);rewrite End.
exact(discard_push_full x z [Var Local(strlit "av")] ev rec r Mx Fr Sx (proj1 Bk) Lx Fx Push Flow).
Qed.
End Qz292d.

Module Qz292e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz1b06 Qz2a5 Qz2be Qz46 Qze5 Qz2bf Qz1b09 Qz1c2d Qz2b8 Qzd8a Qz17 Qz7e Qz5 Qz162 Qz2b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_full (s t:S) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->
evaluate(cleanup_release,s)=(r,t) ->full_packet s ev rec ->full_packet t ev rec.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 8) cleanup_release
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run). }
refine(full_packet_frame s t ev rec Gi Dom _ _).
- intros low(h & Ph & B);exists h;split;[unfold heap_ptr_at;rewrite HK2;exact Ph|exact B].
- pose proof Gi as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros a A;apply HK.
destruct(parent_cells_low s ev rec hp a (full_pair _ _ _ Gi) Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qz292e.

Module Qz292f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz95c Qz3 Qz2f5 Qz1 Qz352 Qz2bc Qze5 Qz1b09 Qzd8a Qz1b1a Qz465 Qz17 Qz2ff Qz19d Qz1add Qz7e Qz461 Qz50 Qz51 Qz484 Qz172 Qz953 Qz5 Qz6b0 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
(* The scratch deletion table can lie below the parent. Growth allocates
   only below scratchStart, so the parent address is unnecessary here. *)

Lemma full_data {F}(x y:state 64 F) parent prev:
mapped x ->mapped y ->memory_globals y=memory_globals x ->
full_packet x parent prev ->full_packet y parent prev.
Proof.
intros M N Data Full.
refine(full_packet_frame x y parent prev Full (mapped_addrs x y M N) _ _).
- intros low;rewrite(f_equal snd Data:globals y=globals x);auto.
- intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.

Theorem returned_log_full {F}(start s t:state 64 F)parent prev hp:
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
reached incorporate_success_call start log_while s ->full_packet s parent prev ->
evaluate(log_while,s)=(None,t) ->full_packet t parent prev.
Proof.
intros M Fr Ev Hp Limit At Initial Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(I:=fun u:state 64 F=>forall x:state 64 F,mapped x ->memory_globals x=memory_globals u ->full_packet x parent prev).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->I x ->I y).
{ intros x y Data Old a Ma E;apply Old;[exact Ma|now rewrite E]. }
refine(preserves_ordinary_while incorporate_success_call start I log_loop_guard log_loop_body Same eq_refl _ s None t At _ Run Logic.I t (mapped_preserved _ _ _ _ Run Ms) eq_refl).
2:{ intros a Ma E;exact(full_data s a parent prev Ms Ma E Initial). }
unfold log_loop_body,log_parts_after_repayment;cbn[fst snd];apply preserves_seq.
- apply preserves_plain_call;[exact Same|reflexivity|].
intros x body ls rt r z Site Before Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs & Args & Look & Tick).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check Site)) Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _ [_;?arg]=_ =>cbn[extra.OPT_MMAP]in Args;change(eval x (Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;
destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as <-|discriminate Args]end.
assert(Fn:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x (strlit "log_append")(strlit "e")(strlit "log")(function_body guestFn_log_append) _ body ls rt ltac:(discriminate) Fn (proj1 Mx) Enter)as(-> & e & entry & Arg & Lg).
assert(AtBody:reached incorporate_success_call start (function_body guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(reached_success_cursor start _ _ hp M Hp Limit AtBody (proj1 collection_observers))as(cursor & H & Ord & Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in * end.
assert(Earg:has_word en(strlit "e")parent)by(unfold en,has_word;change(FLOOKUP((FEMPTY |+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(full_log_append en z parent prev entry cursor rv (Before en Mx eq_refl) Mx Fr H Hi Earg Lg Body)as Post.
intros a Ma E;exact(full_data z a parent prev (mapped_preserved _ _ _ _ Body Mx) Ma E Post).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v & _ & Def & _);rewrite(proj1 Mx)in Def.
exact(evm_safe_callee_sound 18 (strlit "log_append")(proj2(proj2(proj2 repayment_syntax))) v _ _ _ Def (set_locals ls(dec_clock x)) z exn (proj1 Mx) Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@read_only_observation F _ memory_globals (fun _=>false) _ _ _ x z r (path_code _ _ (proj1 M) _ _ Site) Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qz292f.

Module Qz2930.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz18a Qz1b0f Qz2a0 Qz292f Qz95c Qzdb Qzd9 Qz3 Qz2f5 Qz1afa Qz352 Qz2bc Qz46 Qze5 Qz1b09 Qz7f Qz1c2d Qzd8a Qz465 Qz17 Qz2ff Qz10 Qz1c30 Qz19d Qz7e Qz51 Qz843 Qz1c2c Qz172 Qz5 Qzc Qz6b0 Qz1ad8 Qzda Qz162 Qz8c Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match log_loop_tail with Seq _ (Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F) f args:
evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.

Lemma repayment_full (start s t:S) parent previous hp rv:
mapped start ->frame_record parent ->active_child start parent ->heap_ptr_at start hp ->w2n hp<=w2n heap_limit ->
reached incorporate_success_call start after_repayment s ->heap_ptr_at s hp ->aligned 3 hp ->full_packet s parent previous ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->full_packet t parent previous.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(decl_full _ _ _ _ _ _ _ _ _ At Run)as(x1 & u1 & A1 & B1 & Me1 & G1 & D1 & E1).
destruct(decl_full _ _ _ _ _ _ _ _ _ A1 B1)as(x2 & u2 & A2 & B2 & Me2 & G2 & D2 & E2).
destruct(decl_full _ _ _ _ _ _ _ _ _ A2 B2)as(x3 & u3 & A3 & B3 & Me3 & G3 & D3 & E3).
destruct(decl_full _ _ _ _ _ _ _ _ _ A3 B3)as(x4 & u4 & A4 & B4 & Me4 & G4 & D4 & E4).
lazymatch type of B4 with evaluate(_,?st)=_ =>set(entry:=st)in * end.
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached incorporate_success_call start(Seq log_while log_loop_tail)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(seq_return_after log_while log_loop_tail _ _ _ ltac:(intros a b v E;exact(byte_flow_sound log_while eq_refl a b _ E)) B4)as(mid & Loop & Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.

pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(return_after_store _ _ _ _ _ _ Tail)as(b & Store & Next).
assert(Check:keeps_key(strlit "ev")leaves_active incorporate_success_call=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) Check ATail)) Ev)as Emid.
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval mid _ parent 96 Emid) Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(returning_sequence union_site (panLang.Return(Const(n2w 0))) _ _ _ eq_refl Next)as(z & Call & End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply return_zero_state in End;subst u4.
destruct(source_work_total statement_steps union_site b)as(j & W).
destruct(discard_returned_grade _ _ _ _ _ Call W)as(vs & fn & ls & sh & val & fin & k & Args & Look & Body & _ & -> & _).
assert(Enter:Qz7e.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[] end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(function_body guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b (strlit "htab_union_into")(strlit "dst")(strlit "src") _ _ _ _ _ ltac:(discriminate) Fn (path_code _ _ (proj1 M) _ _ AU) Enter)as(-> & dst & src & D & S).
set(en:=set_locals ls(dec_clock b))in *.
assert(AUbody:reached incorporate_success_call start (function_body guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).

assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(deletion_destination start en parent dst (proj1 M) Ev AUbody D)as(caller & _ & Mem & _ & Eq).
assert(Target:gas_cell en parent 136=panSem.Word dst).
{ unfold gas_cell;rewrite Eq,Mem;apply Qz843.loaded_word. }
assert(Fe:full_packet entry parent previous).
{ refine(full_packet_frame s entry parent previous Full eq_refl _ _);intros;assumption || reflexivity. }

pose proof(returned_log_full start entry mid parent previous hp M Fr Ev Hp Hi ALoop Fe Loop)as Pmid.
destruct(checked_success_heap_growth log_while entry mid hp None ltac:(vm_compute;reflexivity) Men H Al Hi Loop Logic.I)
as(cursor & Ptr & Align & Span).
assert(Fen:full_packet en parent previous).
{ refine(full_packet_frame mid en parent previous Pmid De _ _).
- intros low;rewrite Ge;auto.
- intros a Own;apply Cell.
destruct(parent_cells_low mid parent previous cursor a(full_pair _ _ _ Pmid)Fr Ptr Own)as[->|[->|Low]].
+ intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+ intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+ intro Eq0;subst a;pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(path_mapped _ _ _ _ M AUbody)as Me.
pose proof(union_keeps_active en fin parent previous dst val Me Fr D Target Fen Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
refine(full_data fin t parent previous (mapped_preserved _ _ _ _ Body Me) (mapped_preserved _ _ _ _ Run Mu) _ Post).
unfold memory_globals;now rewrite Mt,Gt.
Qed.
End Qz2930.

Module Qz2931.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz18a Qz292f Qz2930 Qz1425 Qzdb Qz3 Qz1 Qz2bc Qz46 Qze5 Qz1b09 Qz1c2d Qz17 Qz1b00 Qz2ff Qz10 Qz2e4 Qz7e Qz51 Qz40a Qz1c2c Qz1a3 Qz5 Qz47c Qzc Qz1c2e Qz479 Qzda Qz162 Qz1c8 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem returned_collection_full (s t:S) parent prec hp0 child:
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->has_word s(strlit "child")child ->
heap_ptr_at s hp0 ->w2n hp0<=w2n heap_limit ->aligned 3 hp0 ->full_packet s parent prec ->
evaluate(incorporate_success_call,s)=(None,t) ->full_packet t parent prec.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(success_call_entered incorporate_success_call s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(source_work_total statement_steps incorporate_success_call s)as(k & W).
destruct(discard_returned_grade _ _ _ _ _ Run W)as(vs & body & ls & sh & rv & z & cost & Args & Lk & Call & Work & -> & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(en:=success_entry s child)in *;change(evaluate(function_body guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:has_word en(strlit "child")child)by(unfold has_word,en,success_entry;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(success_merge_cut_g en z parent child rv(proj1 Me)Evc Chc Sep)as(u & last & Cut & Mz & Gz & Dz & Bz & Cu & _ & At & _).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(scalar_frame_access en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(reached_trans _ _ _ _ _ _ Visit At)as Au.
destruct(success_prefix_good s u parent child after_repayment(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep & G & _ & _).
pose proof(reached_domain _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.

pose proof Fr as(Pf & _ & _);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->outside_refund parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:outside_refund parent(parent+n2w 136)%w /\outside_refund parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,allocated_through low(globals s) ->allocated_through low(globals u))by(intros low Lw;unfold allocated_through in *;rewrite G;exact Lw).

assert(KO:forall a,owned_packet_cell s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(parent_cells_low s parent prec hp0 a(full_pair _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(full_packet_frame s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:heap_ptr_at u hp0)by(unfold heap_ptr_at;rewrite G;exact H0).
pose proof(repayment_full s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as Post.
refine(full_data last _ parent prec (mapped_preserved _ _ _ _ Cut (path_mapped _ _ _ _ Ms Au)) (mapped_preserved _ _ _ _ Run Ms) _ Post).
unfold memory_globals;cbn [set_locals memory globals];rewrite Mz,Gz;reflexivity.
Qed.
End Qz2931.

Module Qz2932.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qzd6b Qz2329 Qz28a0 Qz246c Qz24f2 Qzd62 Qzefc Qzf0a Qz47e Qzdb Qz3 Qz485 Qz1bf9 Qz1 Qzf16 Qz120c Qz120d Qz2be Qz46 Qze5 Qzd8a Qz11f8 Qz45f Qz17 Qz487 Qz47f Qz1c2f Qz10 Qzef9 Qzd6c Qz1a51 Qzf0b Qz5 Qz67b Qzc Qz13e9 Qz2328 Qz162 Qz1216 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem result_older (s t:S) p ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a h,heap_ptr_at s h ->w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(retdata_heap_step s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp & top & Step & Saved).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as((Et & Ct & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

intros a h H Bound.
destruct Step as[Ptr _ _ Span _ _ _ _ Older].
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
change(w2n heap_limit)with scratchStart in Span.
rewrite(Keep a ltac:(lia));exact(Older a Bound).
Qed.

Theorem creation_result_older (s t:S) ev rec r bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i [8;16;232] ->gas_cell x ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(return_bank_frame s x ev rec Slots Bank)as Bk.
assert(Sx:startup_stack x ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite frame_slot_offset in A by lia;lia. }
intros a Fit;rewrite(f_equal (@memory _ _) End:memory t=memory z);exact(W a Fit).
Qed.

Lemma rollback_call_older {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call L owns Rt b len a Held Cell.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).
set(R:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(combine_runtime_regions s bs tx msg fence first owns R Rt L)as Rc.
destruct(owned_access_rollback en last bs tx msg fence first _ child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(runtime_tables_heap_frame s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
ltac:(right;left;left;left;split;reflexivity) ltac:(right;left;right;split;reflexivity) ltac:(right;right;split;reflexivity) Body Debit)
as(_ & Post & Keep & _).
exact(Keep b len a (or_introl Held) Cell).
Qed.
End Qz2932.

Module Qz2933.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz2880 Qz1a55 Qz2927 Qz292b Qz291f Qz2926 Qz246c Qz24f2 Qz1f4d Qz1f4e Qzd62 Qzdb Qz485 Qz2f5 Qz1 Qz120d Qz488 Qz352 Qz34d Qz151 Qz2be Qz2bc Qz46 Qze5 Qz2bf Qz1b09 Qz2b8 Qzd8a Qz11f8 Qz47d Qz17 Qz47f Qz1af8 Qz7e Qz50 Qz1b90 Qz5 Qz1ad9 Qz2328 Qz131.
Import Qz292c Qz292d Qz292e Qz2931 Qz11fc.
Import Qz2929 Qz292a Qz2932 Qz22fe Qz67b Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma creation_dispatch_slots (en s last:S) result parent prev child empty bs tx msg fence first (Q:word 64->Prop):
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qz34d.finish_body en finish_dispatch s ->
frame_record parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p x v o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result)) ->
reached Qz34d.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
o=None /\resumed_slots en v parent /\full_packet v parent prev /\(forall q,older_interval en parent bs tx msg fence first q ->Q q ->memory v q=memory en q)) ->
(exists rv,result=panSem.Return rv) /\resumed_slots en last parent /\full_packet last parent prev /\(forall q,older_interval en parent bs tx msg fence first q ->Q q ->memory last q=memory en q).
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
destruct(creation_arm_at Qz34d.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
pose proof(Account p (set_var(strlit "empty")(ValWord empty)s) v r eq_refl C CasesP Site Arm Flow)as(E0 & Live & Packet & Keep).
destruct Cases as[(-> & Release & rv & Return)|(E & -> & _)];[|congruence].
split;[now exists rv|].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
split;[refine(slots_after en v last parent Live _)|].
2:{ split.
2:{ intros q Old Sel;rewrite(release_older t last parent _ Mt Fr Ev Release q (older_low en parent bs tx msg fence first q Old)).
rewrite(f_equal memory Frame:memory t=memory v);exact(Keep q Old Sel). }
refine(release_full t last parent prev _ Mt Fr Ev Release _).
change(full_packet (state_frame t) parent prev);rewrite Frame;exact Packet. }
intros i I;unfold gas_cell;rewrite <-(f_equal memory Frame:memory t=memory v).
refine(run_memory_cell cleanup_release t _(proj1 Mt)_ (cleanup_release,t)(reached_root _ _)release_writes_checked _ last Release).
destruct release_checked as(Calls & Glob & Checked).
apply(frame_slots_separate _ _ _ _ _ _(proj1 Mt)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Checked).
intros j[<-|[]] Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem creation_success_slots (head u v:S) child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_log u parent previous ->o=None /\resumed_slots u v parent /\full_packet v parent previous /\keeps_older u v parent bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(mapped_preserved _ _ _ _ Succ Mu)as Mc.
intro L.
pose proof(success_slots bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu Logs Fu Succ)as S0.
destruct(creation_result_slots c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok)as(E & End).
split;[exact E|split;[exact(slot_prefix u c v parent S0 End)|]].
split.
2:{ intros q Old.
rewrite(creation_result_older c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok q
(older_low u parent bs tx msg fence first q Old)).
destruct Old as(owns & b & len & (h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
& Held & _ & (Lo & Hi) & BeforeParent).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & Lay).
pose proof(proj1 Lay)as(H & _).
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
destruct(Bounds b len Held)as(_ & _ & Limit).
refine(protected_success_word u c child parent previous bs pl rows n bo arr tx log builder msg fence first _
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm Lay Succ q _).
right;split;[lia|];intros d k Alloc;left;specialize(BeforeParent d k Alloc);lia. }
refine(creation_result_full c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok
(log_slots u c parent previous S0 L) _).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & Lay).
pose proof(proj1 Lay)as(H & Al & Max & _).
exact(returned_collection_full u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch H Max Al Pu Succ).
Qed.
End Qz2933.

Module Qz2934.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd6b Qz1b06 Qz1bf6 Qzefc Qzf0a Qz47e Qz3 Qz1bf9 Qz2a5 Qz1 Qzf16 Qz46 Qze5 Qz1b09 Qz17 Qz47f Qz1c2f Qz10 Qz1b90 Qz1b0a Qzd6c Qz1a51 Qz5 Qzc Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Lemma rollback_call_full {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first child bound account storage:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
forall p r,frame_record p ->full_packet s p r ->reserved_chain s bs tx msg fence first [(p,r)] ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->full_packet t p r.
Proof.
intros M Ch Fr Access Links Call L p r Fp Full (owns & Rt & Res) High.
pose proof Full as(tab & keys & nodes & ord & c & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
assert(Heap:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 10) rollback_child_call
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Call). }
refine(full_packet_frame s t p r Full (proj1(evaluate_invariants _ _ _ _ Call)) _ _).
- intros low(h & Ph & B);exists h;split;[unfold heap_ptr_at;rewrite Heap;exact Ph|exact B].
- intros a Own.
pose proof(full_pair s p r Full)as Pair.
destruct(active_cell_shape_hp s p r hp a Pair Fp H Own)as[Old|[Band|[->| ->]]].
2:{ apply High;lia. }
2,3:apply High;pose proof Fp as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
destruct(packet_heap_reserved s p r hp a Pair Fp H Own Old)as(b & len & Seg & Cell).
pose proof(proj1(Res p r (or_introl eq_refl) b len Seg))as Held.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(source_work_total statement_steps(function_body guestFn_rollback_child_access)en)as(k & Debit).
set(R:=message_table_regions bs pl rows n bo arr tx log builder fence first).
pose proof(combine_runtime_regions s bs tx msg fence first owns R Rt L)as Rc.
destruct(owned_access_rollback en last bs tx msg fence first _ child bound account storage ret k M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links
(runtime_tables_heap_frame s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))
ltac:(right;left;left;left;split;reflexivity) ltac:(right;left;right;split;reflexivity) ltac:(right;right;split;reflexivity) Body Debit)
as(_ & Post & Keep & _).
exact(Keep b len a (or_introl Held) Cell).
Qed.
End Qz2934.

Module Qz2935.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz1b06 Qz21b3 Qz25cb Qz292c Qz292d Qz2934 Qz246c Qzd62 Qzefc Qzf0a Qzdb Qz1 Qz120d Qz46 Qze5 Qz1b09 Qz1c2d Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz47f Qz10 Qz1b90 Qz5 Qzc Qz1ad4 Qz162 Qze1d.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem failed_arm_full (s u v:S) child parent previous o:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->return_log u parent previous ->
full_packet u parent previous ->full_packet v parent previous.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu (or_introl Zero) View Roll W)as(_ & Ja & Ia & _ & High & _).

intros Res Log Full.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p).
{ injection View as Mem Dom Be;intros;rewrite Mem;now apply High. }
assert(Fa:full_packet a parent previous).
{ injection View as Mem Dom Be.
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
exact(rollback_call_full u a bs pl rows n bo arr tx log builder msg fence first child bound x y
Mu Ch Fc Ru (child_message_links_frame s u child msg Mem Links) Roll (proj1(proj1(proj2 Iu)))
parent previous Fr Full Res Keep). }
pose proof(mapped_preserved _ _ _ _ Roll Mu)as Ma.
pose proof(failed_accounting_frame a c parent None (proj1 Ma)(proj1(proj1 Ia)) Account)as Wc.
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Ord:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
refine(message_result_full c v failed_message_result parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) Mc Fr Ic FC Tail Flow (proj1 Bc) _ _).
- refine(log_slots u c parent previous _ Log).
intros j J;unfold gas_cell;rewrite Wc.
+ apply Keep;rewrite Ord by lia;lia.
+ intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Ord in Eq by lia;lia.
- refine(full_packet_frame a c parent previous Fa (proj1(evaluate_invariants _ _ _ _ Account)) _ _).
+ intros low(h & Ph & B);exists h;split;[unfold heap_ptr_at;rewrite(failed_accounting_key a c None _ (proj1 Ma) Account);exact Ph|exact B].
+ pose proof Fa as(tab & keys & nodes & ord & cap & size & stride & _ & Ready & _).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp & H & _).
intros q Own;apply Wc;intros i I Eq;subst q.
destruct(parent_cells_low a parent previous hp _ (full_pair _ _ _ Fa) Fr H Own)as[E|[E|E]];
try apply(f_equal w2n)in E;cbn in I;rewrite !Ord in E by lia;lia.
Qed.
End Return.
End Qz2935.

Module Qz2936.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz25bd Qz21b3 Qz1a55 Qz204f Qz1a6b Qz25cb Qz2927 Qz2931 Qz2935 Qz292c Qz292d Qz1f4e Qz13e7 Qzd62 Qzdb Qz1 Qz2be Qz150 Qz46 Qz1b09 Qz2e3 Qzd8a Qz113c Qz11f8 Qzd57 Qz11fc Qz17 Qz1208 Qz47a Qz487 Qz47f Qz1af8 Qz50 Qz13e8 Qz1b90 Qz5 Qze5f Qz1197 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem accounting_full (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
full_packet v parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
assert(Lu:return_log u parent previous).
{ pose proof(proj1(proj1(proj1 Bx)))as(_ & All).
destruct(All child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(log_slots x u parent previous _ (ex_intro _ l(conj Slot Place))).
intros i J;unfold gas_cell;rewrite Mem;apply(proj1 Prot).
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Which as[->| ->].
- exact(failed_arm_full bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow Cu Lu Pu).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

refine(message_result_full c v cleanup_result parent previous o bs pl rows n bo arr tx log builder msg fence first
(or_intror eq_refl) Mc Fr Ic FC Tail Flow (proj1 Bc) _ _).
+ refine(log_slots u c parent previous _ Lu).
exact(success_slots bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Succ).
+ destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(H & Al & Max & _).
exact(returned_collection_full u c parent previous hp child Mu Fr Above (proj1(proj1 Iu)) Ch H Max Al Pu Succ).
Qed.
End Return.
End Qz2936.

Module Qz2937.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz21b3 Qz25cb Qz2932 Qz246c Qzd62 Qzefc Qzf0a Qzdb Qz2a5 Qz1 Qz120d Qze5 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qzed4 Qz47f Qz10 Qzf0b Qz5 Qz67b Qzc Qz1ad4 Qz162 Qze1d.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem failed_arm_word (s u v:S) child parent previous o:
let builder:=BuilderKeyBuffer buf in
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->return_bank u parent previous ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(failed_message_arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
forall owns,runtime_tables_owning u bs tx msg fence first owns ->
forall b len q,owns b len ->contained_word b len q ->memory v q=memory u q.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu (or_introl Zero) View Roll W)as(_ & Ja & Ia & _ & High & _).

intros owns Rt b len q Held Cell.
pose proof Rt as(h & os & fs & ws & H & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds b len Held)as(_ & _ & Limit).
assert(Below:w2n q+8<=w2n h)by(unfold contained_word in Cell;lia).
change(w2n h<=scratchStart)in Max.
assert(Keep:memory a q=memory u q).
{ injection View as Mem Dom Be.
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
exact(rollback_call_older u a bs pl rows n bo arr tx log builder msg fence first child bound x y
Mu Ch Fc Ru (child_message_links_frame s u child msg Mem Links) Roll (proj1(proj1(proj2 Iu)))
owns Rt b len q Held Cell). }
pose proof(mapped_preserved _ _ _ _ Roll Mu)as Ma.
assert(Hc:heap_ptr_at c h).
{ unfold heap_ptr_at;rewrite(failed_accounting_key a c None _ (proj1 Ma) Account).
rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 10) rollback_child_call
ltac:(vm_compute;reflexivity) u a _ (proj1 Mu) Roll);exact H. }
rewrite(result_older c v failed_message_result parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow q h Hc Below).
rewrite <-Keep;apply(failed_accounting_frame a c parent None (proj1 Ma)(proj1(proj1 Ia)) Account).
intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia].
Qed.
End Return.
End Qz2937.

Module Qz2938.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz25bd Qz21b3 Qz28aa Qz1a55 Qz204f Qz1a6b Qz25cb Qz2937 Qz2932 Qz1f4e Qz22fe Qz13e7 Qzd62 Qzdb Qz1 Qz2be Qz1f52 Qz150 Qz1b09 Qz2e3 Qzd8a Qz113c Qz11f8 Qzd57 Qz11fc Qz17 Qz1208 Qz47a Qz487 Qz47f Qz1af8 Qz50 Qz13e8 Qz1b90 Qz1a51 Qzf0b Qz5 Qz67b Qze5f Qz1197 Qz1ad8 Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem accounting_word (start head x s u v:S) child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
forall b len q,owns b len ->contained_word b len q ->
(forall d k,packet_allocations s parent d k ->w2n b+len<=w2n d) ->
memory v q=memory s q.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
intros owns Rt b len q Held Cell BeforeParent.
assert(Ru:runtime_tables_owning u bs tx msg fence first owns).
{ refine(runtime_tables_heap_frame s u _ _ _ _ _ _ Rt Dom Byte _ (fun a _=>ltac:(now rewrite Mem))).
intros k I;apply Keys;right;exact I. }
rewrite <-Mem.
destruct Which as[->| ->].
- exact(failed_arm_word bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow owns Ru b len q Held Cell).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).

destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(H & Al & Max & _).
destruct(success_heap_growth u c hp Mu H Al Max Succ)as(top & Pt & _ & Span).
assert(Below:w2n q+8<=w2n hp).
{ destruct Ru as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-.
destruct(Bounds b len Held)as(_ & _ & Limit);unfold contained_word in Cell;lia. }
rewrite(result_older c v cleanup_result parent previous o bs pl rows n bo arr tx log buf msg fence first
(or_intror eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow q top Pt ltac:(lia)).
refine(protected_success_word u c child parent previous bs pl rows n bo arr tx log builder msg fence first _
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu hp old fresh warm L Succ q _).
right;split;[exact Below|];intros d k Alloc;left.
specialize(BeforeParent d k (allocations_same u s parent d k (eq_sym Mem) Alloc)).
unfold contained_word in Cell;lia.
Qed.
End Return.
End Qz2938.

Module Qz2939.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz25bd Qz2883 Qz1a55 Qz204f Qz1a6b Qz2927 Qz292b Qz291f Qz2304 Qz34d Qzd57 Qz17 Qz2053 Qz50 Qz5.
Import Qz1b09 Qz2936.
Import Qz2929 Qz2938.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem message_finish_slots (start head x en z:S) child rec parent prev kind message rest result cell dir floor packet stop:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
return_parent x en child rec parent prev kind message rest ->epilogue_protected x en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped en ->G en ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(exists rv,result=panSem.Return rv) /\resumed_slots en z parent /\full_packet z parent prev /\keeps_older en z parent bs tx msg fence first.
Proof.
intros G Bx (Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn) H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).

change((exists rv,result=panSem.Return rv) /\resumed_slots en (state_frame z) parent /\full_packet (state_frame z) parent prev /\keeps_older en (state_frame z) parent bs tx msg fence first).
rewrite <-End.
refine(message_dispatch_slots en u last result parent prev kind bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(finish_output_window head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
destruct(accounting_slots bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm)as(N & Slots).
split;[exact N|split;[exact Slots|]].
split.
+ exact(accounting_full bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
+ intros q (owns & b & len & R & Held & _ & Cell & Gap0).
exact(accounting_word bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm owns R b len q Held Cell Gap0).
Qed.
End Return.
End Qz2939.

Module Qz293a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1eef Qz1cba Qz2464 Qz21eb Qz21ea Qz1924 Qz1979 Qz20fd Qz1a55 Qz1a59 Qz1a6b Qz1f39 Qz1f41 Qz22f7 Qzd62 Qzdb Qz2f5 Qz1 Qz48c Qz44f Qz191e Qz1a85 Qz1920 Qz15e6 Qzd57 Qz260 Qz17 Qz50 Qzefa Qz1684 Qzd6c Qz5 Qz67b Qz9fd Qz9ae Qz162.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R := (fun s prior=>rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Lemma registered_creation_replay prior e w:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame e=state_frame x ->witer Qz260.journal_guard Qz260.journal_body e w ->state_frame y=state_frame w ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Fe W Fw Rm.
apply(rollback_live_p_frame w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(rollback_live_p_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.

End Replay.

Import Parameters.
Theorem storage_creation_replay {F}(start x y e w:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
state_frame e=state_frame x ->witer Qz260.journal_guard Qz260.journal_body e w ->state_frame y=state_frame w ->
be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
epilogue_protected x y ->group_pass x y log ->
preserves_reservations x y bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
exists ws item,live_cache x ws item /\live_cache y ws item /\cache_locations pl bs msg item.
Proof.
intros M Low Before After Ord Fe W Fw Byte Key (_ & _ & Dom & Mono) Pass Preserve
(ws & item & L & Work & PW & Placed & Loc & C & Gap & prior & (rn & State) & Floor).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(registered_creation_replay x y bs pl rows n bo arr tx log address builder msg fence first prior e w M ltac:(lia) Ord Low Reg Before After Fe W Fw Rx)as Ry.
destruct(registered_replay_rows y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' & Rows & Only).
pose proof State as(_ & _ & _ & _ & (h & old & fresh & warm & Lay) & _ & Ext & Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each & _).
pose proof(proj1 C)as(hp & H & Al & Lim & Base & Cache).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & u & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first early span)
by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early /\len=span) \/cache_regions ws item b len ->
(forall a,contained_word b len a ->memory y a=memory x a) /\
(forall top r,heap_ptr_at y top ->reusable_instance_ready y top r ->registered_storage_table prior(table_address r) ->
forall c k,instance_segments r c k ->segment_apart b len c k)).
{ intros b len O.
refine(replay_protected_region x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q & I & A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q & Away).
assert(q=r)by exact(reusable_address_unique x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+ exact(Away _ _ _ _ E Seg).
+ pose proof(Away _ _ _ _ E Seg)as Clear.
unfold segment_apart,early,span in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+ pose proof(Gap c k b len ltac:(do 7 right;exists r;auto) S)as Clear.
unfold segment_apart in *;tauto. }
assert(New:live_cache y ws item).
{ pose proof Ry as(_ & _ & _ & _ & _ & _ & (stop & os & fs & wm & Ptr & Align & Bound & _) & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(cache_regions_frame x y hp stop ws item Cache Grow Key Dom Byte _).
+ intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj (proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold contained_word,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(cache_owned_return y ws item kb bs pl rows n bo arr tx log builder msg fence first New
(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r & I & Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & os & fs & wm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold segment_apart in *;tauto.
Qed.

Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Theorem creation_restore_layout(start x y:state 64 F) kb p:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
(p=failed_create_restore \/
(p=creation_finish_prefix /\exists child,has_word x(strlit "kind")(n2w 2) /\
has_word x(strlit "child")child /\gas_cell x child 160<>panSem.Word(n2w 0))) ->
evaluate(p,x)=(None,y) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb /\
exists ws item,live_cache x ws item /\live_cache y ws item /\cache_locations pl bs msg item.
Proof.
intros M Gx Lx Fit Before After Low Ord Which Run Layout.
assert(Path:exists e w,state_frame e=state_frame x /\
witer Qz260.journal_guard Qz260.journal_body e w /\state_frame y=state_frame w).
{ destruct Which as[->|(-> & child & K & Ch & Flag)].
- exact(handler_replay_path x y M Run).
- exact(failed_replay_path x y child M K Ch Flag Run). }
destruct Path as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x y e w M Gx Lx Fit Before After Low Ord E W T)as((_ & Pres) & Prot & _ & _ & Pass).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(storage_creation_replay start x y e w bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
M Low Before After Ord E W T Byte _ Prot Pass Pres Layout).
refine(run_keeps_key _ _ (proj1 decoder_keeps_ws) (p,x)(proj1 M) _ _ _ Run).
destruct Which as[->|(-> & _)];vm_compute;reflexivity.
Qed.
End Restore.
End Qz293a.

Module Qz293b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import Qzd6b Qz2464 Qz293a Qz1924 Qz1a7d Qz1d6e Qz3 Qz1715 Qz1a85 Qz2016 Qz1f52 Qze5 Qz15e6 Qzd57 Qz260 Qz17 Qz50 Qzefa Qz1684 Qzf0b Qz5 Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.
Lemma fixed_packet_journal {F}(p x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_allocations p parent b len ->journal_separated x tx log b len.
Proof.
intros(prior & Rm & Fl & Clear) Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & SlotO) & _) & _) & Hist & _).
rewrite Name in N;injection N as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite Slot in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.

(* Reconstitute separation for the same row identifiers at the new heap. *)
Lemma fixed_packet_from_rows {F}(p s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
(forall r,List.In r L ->apart_from(packet_allocations p parent)r) ->
packet_live p s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & (rn & N & Cap & Dir & T & Rt & O & Ext & Cv) & Floor) Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q & I & E).
destruct Rt as(h & old & fresh & warm & Lay).
pose proof(proj1(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(reusable_address_unique s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.

Lemma packet_restore {F}(p x en e w:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
state_frame e=state_frame x ->witer Qz260.journal_guard Qz260.journal_body e w ->
state_frame en=state_frame w ->group_pass x en log ->
(forall b len,packet_allocations p parent b len ->
exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns b len) ->
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live p en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\
(forall b len,packet_allocations p parent b len ->forall a,contained_word b len a ->memory en a=memory x a).
Proof.
intros M Tx Ord Low Regs Before After E W T Pass Own (prior & Rm & Fl & Clear).
assert(Keep:forall b len,packet_allocations p parent b len ->
tracked_group en log b len (registered_storage_table prior) /\
forall a,contained_word b len a ->memory en a=memory x a).
{ intros b len Old.
destruct(Own b len Old)as(owns & Rt & O).
pose proof Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Lo & Size & Fit).
assert(Sep:journal_separated x tx log b len).
{ apply(fixed_packet_journal p x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(registered_storage_table prior) Rm Rt O Sep (fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,heap_ptr_at x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold heap_ptr_at in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit. }
exact(Pass b len _ Lo Size FitAll G). }
split;[|intros b len A;exact(proj2(Keep b len A))].
exists prior;split;[|split;[exact Fl|]].
- exact(registered_creation_replay x en bs pl rows n bo arr tx log address builder msg fence first prior e w
M Tx Ord Low Regs Before After E W T Rm).
- intros hp r Hp Ready Reg b len c k Alloc Seg.
exact(tracked_apart en log b len _ hp r (proj1(Keep b len Alloc)) Hp Ready Reg c k Seg).
Qed.

Lemma packet_recovery {F}(p x y:state 64 F)parent child bs pl rows n bo arr tx log address builder msg fence first lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record child ->recovery_change x y child ->
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros Before After Fr R Live.
pose proof R as(G0 & D & B & W).
destruct(packet_live_rows p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)
as(L & Rx & Apart).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & ws & H & Al & Cap & _) & _) & _).
refine(fixed_packet_from_rows p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ Apart).
refine(rows_heap_step x y hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Rx _ ltac:(intros;now rewrite G0) Before After).
constructor;[exact H|unfold heap_ptr_at;now rewrite G0|exact Al|exact(conj(N.le_refl _)Cap)|now rewrite G0|now rewrite G0|exact D|exact B|].
intros a A;apply(recovery_low _ _ _ Fr R);change(w2n hp<=scratchStart)in Cap;lia.
Qed.
End Qz293b.

Module Qz293c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qzd6b Qz2464 Qz21eb Qz293b Qz21ea Qz2466 Qz2467 Qz2463 Qz1979 Qz1a55 Qzd62 Qzdb Qz3 Qz1 Qz1a6f Qz2462 Qz48c Qz486 Qz44f Qz34d Qz2016 Qz1f52 Qze5 Qzd8a Qz324 Qzd57 Qz17 Qz7e Qz50 Qz40a Qzf0b Qz5 Qz67b.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Context (origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96).
Let Own:=fun v:state 64 F=>runtime_tables_owning v bs tx msg fence first (packet_allocations origin parked).
Local Lemma journal_region:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.

Let LowFrame:=fun x y:state 64 F=>
(forall low,allocated_through low(globals x) ->allocated_through low(globals y)) /\
(forall b len,packet_allocations origin parked b len ->forall a,contained_word b len a ->
w2n a+8<=scratchStart ->memory y a=memory x a).

Theorem caught_deposit_low(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
Good s ->Own s ->LowFrame s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(recovery_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(recovery_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
destruct(handler_replay_path h u Mh Restore)as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }
assert(Rt:runtime_tables_owning h bs tx msg fence first(packet_allocations origin parked)).
{ exact(proj1(recover_records head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs) _ O). }
pose proof(proj2(packet_restore origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
Mh ltac:(lia) Ord Low journal_region Before After E W T Pass
(fun b len A=>ex_intro _ _ (conj Rt A))
(packet_recovery origin s h parked child bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96) Before After Fr Fee Prior)))as Words.
split.
- rewrite(proj1 Change),<-(proj1 Fee);exact(proj2(proj2(proj2 High))).
- intros b len A a Cell L;rewrite(recovery_low _ _ _ Fr Change a L),(Words b len A a Cell).
exact(recovery_low _ _ _ Fr Fee a L).
Qed.

Theorem deposit_low_frame (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
Good en ->Own en ->returned_deposit s en mid child message \/LowFrame en mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(failed_replay_path en mid child Me K Ch Fail Pre)as(e & w & E0 & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_ & High & _ & _ & Pass).
split;[exact(proj2(proj2(proj2 High)))|].
intros b len Alloc a Cell L.
exact(proj2(packet_restore origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
Me ltac:(lia) Ord Low journal_region Before After E0 W T Pass (fun c k T=>ex_intro _ _ (conj O T)) La) b len Alloc a Cell). }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_deposit_low en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qz293c.

Module Qz293d.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import HostMemory.
Import Qz1219 Qz21e4 Qz25bd Qz24fc Qz2469 Qz2751 Qz1979 Qz275d Qz2767 Qz1a55 Qz245e Qz2014 Qz242d Qz2468 Qz1f4f Qz1a6b Qz2927 Qz2933 Qz2939 Qz291f Qz2926 Qz245d Qz246c Qz24f2 Qz2304 Qz1f55 Qz13e7 Qzd62 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz1208 Qz47a Qzdfe Qz60f Qzef9 Qz7e Qz40a Qz13e8 Qz5 Qze5f Qz1d Qz1197 Qz1830 Qz4b.
Import Qz1b09.
Import Qz293c Qz292c Qz292d Qz2935 Qz2925 Qz254c Qz1a59 Qz2467 Qz1b0f Qz1c41 Qz1b10 Qz2016 Qz1f41 Qzd57 Qz50.
Import Qz2929 Qz2937 Qz2061 Qz1f52 Qzf0b Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition parked_source (s:S) (rest:list(word 64*word 64)) bs tx msg fence first q:Prop:=
exists p pr b len,List.In(p,pr)rest /\runtime_tables_owning s bs tx msg fence first (packet_allocations s p) /\
packet_allocations s p b len /\contained_word b len q.

Definition keeps_parked (s z:S) parent rest bs tx msg fence first:Prop:=
forall q,older_interval s parent bs tx msg fence first q ->parked_source s rest bs tx msg fence first q ->
memory z q=memory s q.

Theorem failed_creation_slots (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:
mapped s ->return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
metered_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
tail_separated s ((parent,prev)::rest) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
return_log s parent prev ->
(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_parked s z parent rest bs tx msg fence first.
Proof.
intros M Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink) Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed) Fail Fit Before After LogLow Addr Tail LogPlace.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj (proj1 Initial)(conj (proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
assert(Me:mapped en)by(change(mapped(state_frame en));now rewrite Frame).
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
pose proof(reserve_active_packet s bs tx msg fence first parent prev [] Chain Rlog)as Own0.
destruct(deposit_low_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parent
s en mid child message ew (proj1 M) Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre
(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s s en parent Frame
(Tail parent prev(or_introl eq_refl)))
(preserve_reservations_frame s en bs tx msg fence first Frame _ Own0))as[Bad|(Grow & LowCells)];[contradiction|].
pose proof(recovery_from_frame s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay
(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:joint_live bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc (or_introl eq_refl) B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_links s mid child child Safe Fc (or_introl eq_refl) msg Cells Links). }
pose proof(recovery_links s mid child parent Safe Fr (or_intror Above) msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(mapped_preserved _ _ _ _ Pre ltac:(change(mapped(state_frame en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Flag. }

change((exists rv,result=panSem.Return rv) /\resumed_slots s (state_frame z) parent /\full_packet (state_frame z) parent prev /\keeps_parked s (state_frame z) parent rest bs tx msg fence first);rewrite <-End.
refine(creation_dispatch_slots s u last result parent prev child ew bs tx msg fence first (parked_source s rest bs tx msg fence first) Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }

destruct(failed_arm_slots bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(E0 & Slots).
split;[exact E0|split].
2:{ pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
split.
2:{ intros q Old (park & pr0 & b & len & InRest & Own & Alloc & Cell).
destruct(deposit_low_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s park
s en mid child message ew (proj1 M) Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre
(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s s en park Frame
(Tail park pr0 (or_intror InRest)))
(preserve_reservations_frame s en bs tx msg fence first Frame _ Own))as[Bad|(_ & Cells0)];[contradiction|].
rewrite(failed_arm_word bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok _ ((proj1(proj2(proj2(proj2 Ix0)))) _ Own)
b len q Alloc Cell).
rewrite MemX,(Cells0 b len Alloc q Cell (older_low s parent bs tx msg fence first q Old)).
now rewrite(f_equal memory Frame:memory en=memory s). }
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;rewrite(f_equal globals Frame:globals en=globals s)in Grow.
destruct(Grow low Bound)as(h & H & B);exists h;split;[|exact B].
rewrite(f_equal globals X:globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
assert(Dx:memaddrs x=memaddrs s)by exact(eq_trans (f_equal (@memaddrs _ _)X)
(eq_trans(proj1(evaluate_invariants _ _ _ _ Pre))(f_equal (@memaddrs _ _)Frame))).
assert(KeepLow:forall b len,Qz1b0a.relocated_segment s parent b len ->
forall a,Qz67b.contained_word b len a ->Qz1b00.owned_packet_cell s parent a ->memory x a=memory s a).
{ intros b len Rel a C W;rewrite MemX,(LowCells b len (or_introl Rel) a C).
- now rewrite(f_equal memory Frame:memory en=memory s).
- destruct(reserved_allocated s parent prev b len a (full_pair _ _ _ Pk) Rel C)as(h & _ & Bound & Cap).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr Dx GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia) KeepLow)as(Cx & Px & _).
refine(failed_arm_full bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Cx _ Px).
refine(log_slots s x parent prev _ LogPlace);intros i I;unfold gas_cell;rewrite MemX;apply Slot;lia. }
refine(slot_prefix s mid y parent _ Slots).
intros i I;apply Slot;lia.
Qed.

Theorem normal_finish_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
return_log s parent prev ->
(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_parked s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow LogPlace.
destruct(normal_switch_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & ChildPay & _ & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Zero. }

change((exists rv,result=panSem.Return rv) /\resumed_slots s (state_frame z) parent /\full_packet (state_frame z) parent prev /\keeps_parked s (state_frame z) parent rest bs tx msg fence first);rewrite <-End.
refine(creation_dispatch_slots s u last result parent prev child ew bs tx msg fence first (parked_source s rest bs tx msg fence first) Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev (or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).

assert(Lx0:return_log x parent prev).
{ refine(log_slots s x parent prev _ LogPlace);intros i I;unfold gas_cell;rewrite MemX;apply Slot;lia. }
destruct(creation_success_slots head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok Lx0)as(E0 & Slots & PacketY & KeepY).
split;[exact E0|split;[refine(slot_prefix s x y parent _ Slots)|split;[exact PacketY|]]].
2:{ intros q Old _.
refine(older_compose s x y parent bs tx msg fence first (proj1(proj2(proj2(proj2 Ix0)))) _ _ KeepY q Old).
- refine(parked_allocations_high s x child parent prev _ Fr Ahead Pk).
intros a Bound;rewrite MemX;apply Hi;[destruct Fc as(Pf & _);lia|exact Bound].
- intros a (owns & b & len & Rt & O & H & C & _);rewrite MemX;exact(LowCells owns Rt b len O H a C). }
intros i I;unfold gas_cell;rewrite MemX;apply Slot;lia.
Qed.

Theorem normal_selection_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
return_log s parent prev ->
(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_parked s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LogPlace.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold active_child in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->gas_cell s child i=gas_cell before child i).
{ intros i Small;unfold gas_cell;apply High.
destruct Fr as(Lo & Hi & _);change(w2n heap_limit)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(LocS:readable_target bs tx msg fence first s child).
{ refine(readable_target_regions bs tx msg fence first before s child _ _ (WordKeep 112 ltac:(lia)) Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia. }
refine(normal_finish_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow LogPlace).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.

Theorem selected_finish_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
(kind=n2w 2 ->readable_target bs tx msg fence first before child /\gas_cell before child 112=panSem.Word message) ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev kind message rest ->
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(finish_body,s)=(Some result,z) ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
tail_separated s ((parent,prev)::rest) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_parked s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary Tail.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ enough(H:(exists rv,result=panSem.Return rv) /\resumed_slots s z parent /\full_packet z parent prev /\keeps_older s z parent bs tx msg fence first).
{ destruct H as(Rv & Sl & Pk & W);split;[exact Rv|split;[exact Sl|split;[exact Pk|]]].
intros q Old _;exact(W q Old). }
refine(message_finish_slots bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start head before s z
child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J & e & r & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite (proj1(proj2(proj2 EnLink))) in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
assert(LogPlace:return_log s parent prev).
{ pose proof(proj1(proj1(proj1 Boundary)))as(_ & All).
pose proof Return as(Chain & _ & _ & _ & _ & _ & _ & Fr & _).
destruct(All child rec _ Chain)as(_ & (l & Place & Slot) & _).
refine(log_slots before s parent prev _ (ex_intro _ l(conj Slot Place))).
intros i J;unfold gas_cell;apply(proj1 Protection).
destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n heap_limit)with scratchStart.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(classic(normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target & Msg).
exact(normal_selection_slots input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
Target Msg Parked Return Normal Room Pl Bo Flow LogPlace).
- pose proof Return as(Chain & _ & _ & _ & Lo & _).
destruct(epilogue_chain start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(failed_creation_slots before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest M Room Parked Return Flow _ Fail Fit Before After Low Addr Tail LogPlace).
exact(metered_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qz293d.

Module Qz293e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qzf61 Qzd6b Qz282e Qz1924 Qz1979 Qz2064 Qz2063 Qz2018 Qz2061 Qz1a55 Qz2430 Qz254c Qz1a6b Qz2304 Qz1f55 Qzd62 Qz44c Qz1f52 Qz25f Qz2e3 Qzd8a Qzd57 Qz1ad0 Qz17 Qz1c3f Qz50 Qz1b90 Qz5 Qz2cd Qz1b08 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem cleanup_tail_live (pre x ep en:S) child rec parent prev kind message rest:
mapped x ->G x ->G en ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame x=state_frame pre ->clock x<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
readable_launcher bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->
return_parent pre en child rec parent prev kind message rest ->
tail_separated en ((parent,prev)::rest) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
destruct(readable_same bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
destruct Target as((Act & Cur & Chain) & _ & _ & _ & Floor & Gap & Above & Fp & _).
assert(Ch:current_chain x child rec ((parent,prev)::rest)).
{ unfold current_chain;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(spill_chain_memory pre x _ _ _ (f_equal memory X) Chain))). }
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold active_child in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ (proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
intros p pr I.
destruct(saved_parent_index p pr rec _ I)as(childrec & Id).
destruct(Fields childrec p (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Ch Id)))))as((_ & _ & Logx) & _).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof(pass_end x ep en log Same Pass)as PassEnd.
assert(Single:reserved_chain x bs tx msg fence first [(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R);exists owns;split;[exact Rt|].
intros q h [Eq0|[]];injection Eq0 as <- <-;exact(R p pr(or_intror I)). }
pose proof(reserve_active_packet x bs tx msg fence first p pr [] Single Logx)as Own.
destruct(nested_records_above _ _ _ _ _ N p pr I)as(AboveP & Fr).
assert(Hi:above_active_frame x en child).
{ intros a H;apply(proj1 Hentry);change(w2n heap_limit)with scratchStart;lia. }
pose proof(parked_allocations_high x en child p pr Hi Fr AboveP (Tl p pr I))as Back.
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(packet_replay x ep en p bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)
M ltac:(lia) Addr Low Reg Before After Epi Same PassEnd _ Live).
intros b len Alloc;pose proof(Back b len Alloc)as Old.
split;[exact Old|exists(packet_allocations x p);auto].
Qed.
End Entry.
End Qz293e.

Module Qz293f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz1924 Qz1a7d Qz1979 Qz2064 Qz2063 Qz2018 Qz1a55 Qz2430 Qz1a6b Qz2304 Qz1f55 Qzd62 Qz455 Qz44c Qz1f52 Qz1b09 Qz2e3 Qzd8a Qz15e6 Qzd57 Qz1ad0 Qz17 Qz1c3f Qz50 Qz1b0a Qz5 Qz2cd Qz162 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import alignment.

Local Opaque evaluate guest_table.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem epilogue_packets (pre x ep en:S) child rec parent prev kind message rest:
mapped x ->G x ->G en ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
state_frame x=state_frame pre ->clock x<=clock pre ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre ->
banked_buffer_head start pre ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) ->
readable_launcher bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame en=state_frame ep ->
return_parent pre en child rec parent prev kind message rest ->
tail_full en ((parent,prev)::rest).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
destruct(readable_same bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
destruct Target as((Act & Cur & Chain) & _ & _ & _ & Floor & Gap & Above & Fp & _).
assert(Ch:current_chain x child rec ((parent,prev)::rest)).
{ unfold current_chain;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(spill_chain_memory pre x _ _ _ (f_equal memory X) Chain))). }
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold active_child in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ (proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R).
pose proof Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct Hentry as(H & _ & D & Grow).
refine(tail_full_reserved x en root stack child rec _ h N Tl Ph D Grow _ _).
- intros a A;apply H;change(w2n heap_limit)with scratchStart;lia.
- intros p pr b len I Rel.
destruct(R p pr (or_intror I) b len Rel)as(O & _).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof Live as(prior & Rm & Fl & Clear).
assert(Old:packet_allocations x p b len)by(now left).
destruct(Bounds b len O)as(Lo & Size & Fit0).
pose proof(packet_journal x p bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) b len Live Old)as Apart.
pose proof(tracked_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first prior owns b len
(registered_storage_table prior) Rm Rt O Apart (fun _ T=>T) (fun top q P Ready0 Q d m S0=>Clear top q P Ready0 Q b len d m Old S0))as Group.
assert(FitAll:forall u,heap_ptr_at x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold heap_ptr_at in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit0. }
exact(proj2(pass_end x ep en log Same Pass b len _ Lo Size FitAll Group)).
Qed.
End Entry.
End Qz293f.

Module Qz2940.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qzf61 Qzd6b Qz282e Qz1924 Qz1979 Qz2064 Qz2063 Qz2018 Qz2061 Qz1a55 Qz2430 Qz254c Qz1a6b Qz2304 Qz1f55 Qzd62 Qz44c Qz1f52 Qz25f Qz2e3 Qzd8a Qzd57 Qz1ad0 Qz17 Qz1c3f Qz50 Qz1b90 Qz5 Qz2cd Qz1b08 Qz4b.
Import Qz46 Qz293d Qz2922 Qz2830 Qz2929 Qz1b09 Qz1b0a Qzdb Qze5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz18bb Qzf0b Qz1a59.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma parked_relocated {F}(s t:state 64 F)ev parent previous:
above_active_frame s t ev ->frame_record parent ->w2n ev+280<=w2n previous ->
full_packet s parent previous ->
forall b len,relocated_segment t parent b len ->relocated_segment s parent b len.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell t p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(relocated_back_five s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma returned_parked (start x en z:S) child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
readable_launcher bs tx msg fence first x ->
return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->preserves_reservations x en bs tx msg fence first ->
ordered_head x ->keeps_parked en z parent rest bs tx msg fence first ->
forall p pr,List.In(p,pr)rest ->parked_words en z p.
Proof.
intros (Head & _) Ready Target Hentry Pass.
destruct(readable_same bs tx msg fence first x x eq_refl Ready)as(_ & _ & Fields & _).
pose proof(proj1 Target)as Ch.
destruct Target as(_ & _ & _ & _ & Floor & Gap & Above & Fp & _).
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold active_child in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ (proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
intros Order Kept p pr InRest b len Rel q Cell.
assert(I:List.In(p,pr)((parent,prev)::rest))by now right.
destruct(saved_parent_index p pr rec _ I)as(childrec & Id).
destruct(Fields childrec p (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Ch Id)))))as((_ & _ & Logx) & _).
assert(Single:reserved_chain x bs tx msg fence first [(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R);exists owns;split;[exact Rt|].
intros other h [Eq0|[]];injection Eq0 as <- <-;exact(R p pr(or_intror I)). }
pose proof(reserve_active_packet x bs tx msg fence first p pr [] Single Logx)as Own.
destruct(nested_records_above _ _ _ _ _ N p pr I)as(AboveP & Fr).
assert(Hi:above_active_frame x en child).
{ intros a H;apply(proj1 Hentry);change(w2n heap_limit)with scratchStart;lia. }
pose proof(parked_allocations_high x en child p pr Hi Fr AboveP (Tl p pr I))as Back.
pose proof(runtime_table_restriction en bs tx msg fence first _ _ Back (Pass _ Own))as Re.
assert(Alloc:packet_allocations en p b len)by now left.
apply Kept.
- exists (packet_allocations en p),b,len;split;[exact Re|split;[exact Alloc|split]].
+ destruct Single as(o & Rt & R).
exact(proj2(R p pr (or_introl eq_refl) b len (parked_relocated x en child p pr Hi Fr AboveP (Tl p pr I) b len Rel))).
+ split;[exact Cell|].
intros d k ParentAlloc.
exact(proj2(proj1(proj1(Order child rec _ Ch))) d k
(parked_allocations_high x en child parent prev Hi Fp Above (Tl parent prev (or_introl eq_refl)) d k ParentAlloc)
p pr InRest b len (Back b len Alloc)).
- exists p,pr,b,len;exact(conj InRest(conj Re(conj Alloc Cell))).
Qed.
End Qz2940.

Module Qz2941.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import HostMemory.
Import asm.
Import extra.
Import Qz21e4 Qz25bd Qz2313 Qz2532 Qz276b Qz276c Qz1979 Qz1a55 Qz2430 Qz1a6b Qz291e Qz2923 Qz293d Qz3 Qz436 Qz250 Qz1c5 Qz1c6 Qzd57 Qzf Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz2830 Qz282f.
Import Qz293e Qz31c.
Import Qz242d Qzdb Qz293f Qz2940.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem finish_payload input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start pre ->
readable_launcher bs tx msg fence first pre ->
w2n msg+176<=scratchStart ->
ordered_head pre ->
evaluate(frame_iteration,dec_clock pre)=(None,post) ->enters_loop frame_guard post=true ->
cleanup_step(dec_clock pre)post j ->resumed_payload pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Ord Iter On Clean.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
refine(payload_cleanup start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank (proj1 Sep) Ord Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(path_clock_bound _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(cleanup_tail_live start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest (path_mapped _ _ _ _ Mp Site)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)
Gen (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same Return)as Tail.
pose proof(epilogue_packets start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest (path_mapped _ _ _ _ Mp Site)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)
Gen (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same Return)as Packets.
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
refine(conj Room(conj Entry _)).
assert(Loc:kind=n2w 2 ->readable_target bs tx msg fence first pre child /\gas_cell pre child 112=panSem.Word message).
{ intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child (proj1 Chain))|].
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct(selected_finish_slots input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary Tail)as(Rv & Sl & Pk & Keep).
refine(conj Rv(conj Sl(conj Pk(conj Packets _)))).
exact(returned_parked start pre en z child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Sep Ready Return Protection Pass Ord Keep).
Qed.
End Qz2941.

Module Qz2942.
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

Import Qz1219 Qz1b12 Qz274c Qz2216 Qz1979 Qz1a55 Qz1a6b Qz2920 Qz245d Qz2304 Qz1f55 Qzdb Qz454 Qz34d Qz46 Qz250 Qz1c5 Qz1c6 Qz2e3 Qzd57 Qzf Qz17 Qz1c41 Qz1b10 Qz60f Qz1911 Qzef9 Qz50 Qz5 Qz1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition resumed_packet (x y:S):Prop:=
forall child rec p r tail,current_chain x child rec ((p,r)::tail) ->
startup_stack y p r /\ bank_excludes_record y p r /\packet_state y p r tail /\
exists l,bank_placement y p r l /\gas_cell y p 88=panSem.Word l.

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem resume_cleanup (x y:S) lower j:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock x ->
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->packet_full_head start x ->
resumed_packet x y ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
packet_full_head start y.
Proof.
intros Mstart Base U0 P0 Time M Gx Lx Fit Small Before After Low Addr Bank Full Next Credit Run On Clean.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->packet_full_head start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
pose proof Parent as(Chain & _ & _ & _ & Lo & ChildGap & Above & Fr & Gap & _).
destruct(Next child rec p r tail Chain)as(St & Ex & Pk & Slot).
assert(Placed:driver_stack_placed y)by(exists p,r;refine(conj Fr(conj _ (conj Gap St)));lia).
destruct(saved_exit_suffix en z y p r bs tx msg fence first Small (mapped_preserved _ _ _ _ Call Me) Placed Suffix Exit)
as((_ & Obs & _) & _).
refine(resume_packet start x y lower child rec p r tail Mstart Base U0 P0 Time _ Full Chain _ St Ex Pk Slot).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock y<=clock x-1)in Ct;lia.
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n heap_limit)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt p);lia)|];lia. }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz2942.

Module Qz2943.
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

Import Qz2098 Qz2741 Qz2216 Qz1979 Qz2097 Qz1a55 Qz1a6b Qz245d Qz2304 Qz1f55 Qzdb Qz454 Qz13d6 Qz34d Qz25f Qz250 Qz1c5 Qz1c6 Qzd57 Qzf Qz17 Qz13a3 Qz1911 Qz7e Qz50 Qz5 Qz2d4.
Import Qz44c.
Import Qz25bd Qz2894 Qz2893 Qz274c Qz2830 Qz2430 Qz1c99 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz291e Qz2942 Qz2e3 Qz2cd Qzd8a.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem partition_cleanup (x y:S) hp j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->
resumed_payload x y ->
readable_launcher bs tx msg fence first x ->ordered_head x ->heap_ptr_at x hp ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz34d.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_view z p r ->return_origin x z p hp) ->resumed_packet x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->resumed_packet x y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1 & R1 & Sp).
pose proof Current as(C2 & R2 & Sp2).
rewrite C1 in C2;injection C2 as <-;rewrite R1 in R2;injection R2 as <-.
pose proof(chain_determined _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as <- <- <-.
destruct(Next child rec p r tail (proj1 Parent))as(St & Ex & _ & _ & Slot).
refine(conj St(conj Ex(conj _ Slot))).
exact(return_partition start x en z y child rec p r tail bs tx msg fence first hp
Full Next (proj1 Parent) Protection Read Old Heap Small (mapped_preserved _ _ _ _ Call Me) Suffix
Exit
(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz2943.

Module Qz2944.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import HostMemory.
Import asm.
Import extra.
Import Qz21e4 Qz25bd Qz274c Qz2313 Qz2532 Qz276a Qz276b Qz1979 Qz1a55 Qz2430 Qz1a6b Qz3 Qz436 Qz1c5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz276c Qz28b3 Qz28b4 Qz28b5 Qz2830 Qz2216 Qz250 Qz1c6 Qzf Qz4b Qz162.
Import Qz289d Qz1a59.
Import Qz291e Qz2942 Qz2943.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem finish_partition input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start pre ->
readable_launcher bs tx msg fence first pre ->
w2n msg+176<=scratchStart ->ordered_head pre ->
resumed_payload pre post ->
evaluate(frame_iteration,dec_clock pre)=(None,post) ->enters_loop frame_guard post=true ->
cleanup_step(dec_clock pre)post j ->resumed_packet pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp & o & f & w & Ptr & _ & Cap & _).
refine(partition_cleanup start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j
Mp Gp Lp Fit Small Before After Low Addr Bank (proj1 Sep) Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(epilogue_origin start pre en z child rec parent prev kind message rest bs tx msg fence first hp (proj1 Sep) Return Protection Ptr Cap _).
intros h H.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
apply (forget_backing en z parent h bs tx msg fence first).
refine(selected_finish_origin input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0 & _ & _ & _ & H0 & _ & Limit & _);unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child (proj1 Chain))|].
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qz2944.

Module Qz2945.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1c53 Qz1a59 Qz1a6b Qz245b Qz2304 Qzdb Qz13d2 Qz13cd Qz46 Qze5 Qz1b09 Qzd8a Qz90 Qz1c41 Qz1c99 Qz1b90 Qz1b0a Qz5 Qz2cd Qz2db Qz1b08 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma parked_segment_back {F}(s t:state 64 F)ev parent previous:
above_active_frame s t ev ->frame_record parent ->w2n ev+280<=w2n previous ->
full_packet s parent previous ->
forall b len,relocated_segment t parent b len ->relocated_segment s parent b len.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell t p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }

apply(relocated_back_five s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.

Lemma return_ancestors (start x en y:S) child rec parent prev rest kind message bs tx msg fence first:
reserved_full_head start x bs tx msg fence first ->packet_full_head start y ->
return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->preserves_reservations x en bs tx msg fence first ->
saved_return_fields en y parent prev bs tx msg fence first ->
reserved_chain y bs tx msg fence first [(parent,prev)] ->
reserved_full_head start y bs tx msg fence first.
Proof.
intros ((B & Per) & All) Next Par (High & _) Pass ((A & Cur & _) & Obs & Pres & _) (own & Rt & Single).
pose proof Par as(Cs & _ & _ & _ & Lo & Gap & CAbove & Fr & Room & _).
destruct(Per child rec _ Cs)as((l & _ & (_ & Full & _) & _) & _).
destruct(All child rec _ Cs)as(X & Old & Reg).
split;[exact Next|].
intros p b others (Ep & Rp & Sp1).
destruct B as(c & r & tail & root & stack & ((Ec & Rc & _) & _) & N & Sp & _).
pose proof Cs as(E & R & Chain).
unfold active_child in Ec,E,A,Ep;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
assert(O:observed_equal x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n heap_limit)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(nested_link_cells _ _ _ _ _ NP)as(Links & _).
pose proof(transport_spill_links x y parent prev _ _ SpP Links O)as Sy.
pose proof(chain_determined _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists(fun a n=>own a n \/ X a n);split.
- exact(join_reservations y bs tx msg fence first own X Rt (Pres X(Pass X Old))).
- intros q v [Same|I] base len Rel.
+ destruct(Single q v (or_introl Same) base len Rel);auto.
+ destruct(nested_records_above _ _ _ _ _ NP q v I)as(Above & Fq).
assert(Hi:above_active_frame x y parent).
{ intros a H;apply O;split;[now right|intro Bad;subst a].
rewrite frame_slot_offset in H by(pose proof(w2n_lt parent);lia);lia. }
destruct(Reg q v (or_intror(or_intror I)) base len
(parked_segment_back x y parent q v Hi Fq Above (Full q v (or_intror I)) base len Rel));auto.
Qed.
End Qz2945.

Module Qz2946.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1c53 Qz1a59 Qz1a6b Qz245b Qz2304 Qzdb Qz13d2 Qz13cd Qz46 Qze5 Qz1b09 Qzd8a Qz90 Qz1c41 Qz1c99 Qz1b90 Qz1b0a Qz5 Qz2cd Qz2db Qz1b08 Qz4b.
Import Qz2e3 Qz284b Qz2430 Qz230d Qzf0b Qz1f52 Qz289d Qz1f4f Qz245d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.


Lemma unique_segment (s:S) ev b len d size:
relocated_segment s ev b len ->relocated_segment s ev d size ->b=d /\len=size.
Proof.
intros(t & k & n & o & c & P & K & N0 & O & C & Small & _ & -> & End)
(v & x & y & z & q & V & X & _ & Z & Q & Bound & _ & -> & Last).
rewrite P in V;injection V as <-.
rewrite K in X;injection X as <-.
rewrite O in Z;injection Z as <-.
rewrite C in Q;injection Q as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|lia].
Qed.

Lemma reserve_single (s z t:S) child top ev rec tail bs tx msg fence first hp:
current_chain s child top ((ev,rec)::tail) ->
readable_launcher bs tx msg fence first s ->
reserved_chain s bs tx msg fence first ((child,top)::(ev,rec)::tail) ->
full_packet t ev rec ->
preserves_reservations s t bs tx msg fence first ->
preserves_reservations z t bs tx msg fence first ->
(forall b len,packet_allocations t ev b len ->packet_allocations z ev b len) ->
backed_origin s z ev hp bs tx msg fence first ->
reserved_chain t bs tx msg fence first [(ev,rec)].
Proof.
intros Chain (_ & _ & Saved & _) (X & Rt & Old) (tab & k & n & o & c & size & stride & Sl & Ready & _) Pass Last Back Origin.
destruct(classic(exists b len,relocated_segment t ev b len))as[(b & len & Seg)|None].
2:{ exists X;split;[exact(Pass X Rt)|].
intros p r [E|[]] b len Rel;injection E as <- <-;exfalso;apply None;now exists b,len. }
assert(One:w2n msg+176<=w2n b /\exists owns,runtime_tables_owning t bs tx msg fence first owns /\owns b len).
{ destruct(Origin b len (Back b len (or_introl Seg)))as[[Del|(l & cap & Slot & D & C & Sm & Low & ->)]|(_ & New)].
- destruct(Old ev rec (or_intror(or_introl eq_refl)) b len Del)as(O & H).
split;[exact H|exists X;exact(conj(Pass X Rt)O)].
- destruct(Saved top ev ltac:(exists child,top,((ev,rec)::tail);split;[exact Chain|now left]))as((_ & _ & Logs) & _).
destruct(Logs l b cap Slot D C Sm Low)as(H & Y & R & O).
split;[exact H|exists Y;exact(conj(Pass Y R)O)].
- destruct(Pass X Rt)as(h & _ & _ & _ & Ptr & _).
destruct(New(proj1(ready_extent t ev tab k n o c size stride Sl Ready h Ptr b len Seg)))as(H & Y & R & O).
split;[exact H|exists Y;exact(conj(Last Y R)O)]. }
destruct One as(H & Y & R & O);exists Y;split;[exact R|].
intros p r [E|[]] d width Rel;injection E as <- <-.
destruct(unique_segment t ev b len d width Seg Rel)as[<- <-];auto.
Qed.
End Qz2946.

Module Qz2947.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1c53 Qz2830 Qz2061 Qz2430 Qz13d2 Qz13cd Qz1f52 Qz46 Qz1b09 Qz2e3 Qzd8a Qz13a3 Qz90 Qz1b10 Qzef9 Qz1b90 Qz5 Qz2cd Qz2db Qz162 Qz1b08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Qz2832 Qz245d Qz2891 Qz2890 Qz1a6b Qz1f55 Qz17 Qzdb Qze5 Qz4b Qz13ce Qz1911 Qz1c99 Qz1c3f Qz1b19 Qz2892 Qz20ad Qz50 Qz13d6 Qz454.


Import Qz2945 Qz2946 Qz2304 Qz289d Qz1a59 Qz245b Qz1c41 Qz2247.
Lemma reserve_return (start s en z t:S) child top ev rec tail bs tx msg fence first hp kind message:
reserved_full_head start s bs tx msg fence first ->
packet_full_head start t ->
return_parent s en child top ev rec kind message tail ->epilogue_protected s en ->
readable_launcher bs tx msg fence first s ->
w2n msg+176<=scratchStart ->mapped z ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
saved_exit en z ev rec bs tx msg fence first ->
preserves_reservations s en bs tx msg fence first ->
backed_origin en z ev hp bs tx msg fence first ->
reserved_full_head start t bs tx msg fence first.
Proof.
intros Old Next Parent Prot Read Low M End Exit Pass Origin.
pose proof Next as((e & q & rest & rt & st & Post & Nt & Sp & _) & Xt).
pose proof(proj1 Post)as(E & R & _).
destruct(nested_frame_geometry _ _ _ Nt)as((Fr & Gap & _) & _).
assert(St:driver_stack_placed t).
{ exists e,q;exact(conj Fr(conj(executing_stack_floor t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt & T) & _).
pose proof(proj1(saved_exit_suffix en z t ev rec bs tx msg fence first Low M St End Exit))as Fields.
refine(return_ancestors start s en t child top ev rec tail kind message bs tx msg fence first Old Next Parent Prot Pass Fields _).
pose proof Fields as(New & Obs & Pres & _).
pose proof New as(A & B & _);unfold active_child in A,E.
rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
pose proof(proj1 Parent)as Current.
destruct Old as((_ & Per) & All).
refine(reserve_single s z t child top ev rec tail bs tx msg fence first hp Current Read (All child top _ Current)
(proj1(proj1(proj2 T))) (preserve_reservations_trans s en t _ _ _ _ _ Pass Pres) _ _ _).
- assert(Id:saved_exit z z ev rec bs tx msg fence first).
{ refine(conj(proj1 Exit)(conj(proj1(proj2 Exit))(conj _(conj _(conj _ _)))));[intros a W;reflexivity|intros owns Rt;exact Rt|intros;reflexivity|intros;reflexivity]. }
exact(proj1(proj2(proj2(proj1(saved_exit_suffix z z t ev rec bs tx msg fence first Low M St End Id))))).
- intros b len Alloc.
refine(proj1(packet_header_band_back z t ev rec Fr (proj1(proj1(proj2 T))) _) b len Alloc).
intros a Watch.
destruct End as[F|(h & u & H & Run & U)].
+ now rewrite(f_equal (@memory 64 _) F:memory t=memory z).
+ assert(Mh:mapped h)by(change(mapped(state_frame h));now rewrite H).
assert(L:startup_stack u ev rec)by(change(startup_stack(state_frame u)ev rec);now rewrite <-U).
rewrite(f_equal (@memory 64 _) U:memory t=memory u),<-(f_equal (@memory 64 _) H:memory h=memory z).
exact(proj2(proj2(catch_observed h u ev rec Mh Fr Gap L Run)) a (or_introl Watch)).
- intros b len Alloc;destruct(Origin b len Alloc)as[Prev|Fresh];[left|now right].
destruct(Per child top _ Current)as((l & _ & (_ & Tail & _) & _) & _).
refine(packet_headers_preserved s en ev rec Fr (Tail ev rec (or_introl eq_refl)) _ b len Prev).
intros p _ W;exact(proj1 Prot p W).
Qed.
End Qz2947.

Module Qz2948.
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

Import Qz2098 Qz2741 Qz2216 Qz1979 Qz2097 Qz1a55 Qz1a6b Qz245d Qz2304 Qz1f55 Qzdb Qz454 Qz13d6 Qz34d Qz25f Qz250 Qz1c5 Qz1c6 Qzd57 Qzf Qz17 Qz13a3 Qz1911 Qz7e Qz50 Qz5 Qz2d4.
Import Qz44c.
Import Qz25bd Qz2894 Qz2893 Qz274c Qz2830 Qz2430 Qz1c99 Qz162.
Import Qz1c41 Qz289d Qz1a59 Qz2947 Qz1b12 Qz2891 Qz1b09 Qzd8a Qzef9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma packet_view (start y z:S):
packet_full_head start y ->
(state_frame y=state_frame z \/
exists (h u:S),mapped h /\state_frame h=state_frame z /\evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
forall ev rec,active_child z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros ((e & r & tail & root & stack & Live & Nest & Spill & _) & Inv) Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev & Cur & _).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l & _ & (Full & _) & Bank & Slot) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Obs:active_child z e /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\
forall a,return_observed e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h & u & M & H & Run & Y)].
- unfold active_child;rewrite <-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:startup_stack u e r)by(change(startup_stack(state_frame u)e r);rewrite <-Y;exact St).
destruct(catch_observed h u e r M Fr Gap Su Run)as(Ah & Ch & Words).
unfold active_child;rewrite <-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae & Cr & Words);unfold active_child in Ae,A;rewrite A in Ae;injection Ae as <-;rewrite C in Cr;injection Cr as <-.
exists y,l;auto.
Qed.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem cleanup_reservation (x y:S) j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->
packet_full_head start y ->
readable_launcher bs tx msg fence first x ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz34d.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
return_view z p r ->preserves_reservations x en bs tx msg fence first /\exists hp,backed_origin en z p hp bs tx msg fence first) ->reserved_full_head start y bs tx msg fence first.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->reserved_full_head start y bs tx msg fence first).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
assert(View:return_view z p r).
{ refine(packet_view start y z
Next _ p r (proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h & u & H & Catch & U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(state_frame h));rewrite H;exact(mapped_preserved _ _ _ _ Call Me). }
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)
as(Pass & hp & Back).
exact(reserve_return start x en z y child rec p r tail bs tx msg fence first hp kind m Full Next Parent Protection Read
Small (mapped_preserved _ _ _ _ Call Me) Suffix Exit Pass Back). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz2948.

Module Qz2949.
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

Import Qz2925 Qz13e7 Qzd62 Qz454 Qz2f5 Qz2df Qz2d9 Qz2016 Qz2b2 Qzd8a Qzd57 Qz17 Qz1911 Qz50 Qz13e8 Qz5 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section Catch.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Context (origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo).

Lemma frozen_catch (s t:state 64 F):
mapped s ->driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
Frozen s ->Frozen t.
Proof.
intros Ms Stack Run Storage.
destruct(ordinary_call_exit _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(single_arg_word _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & Ev & Cur & (ew & Empty) & _).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";builder_index_name true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:active_child en ev)by(unfold active_child;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(exception_catalog_footprint en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Bt & _).
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s (set_locals(locals s)u) parked D Bt _ (fun a L=>Words a ltac:(lia)) Storage).
intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.

Lemma frozen_suffix (z t:state 64 F):
mapped z ->driver_stack_placed t ->
(state_frame t=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame t=state_frame u) ->
Frozen z ->Frozen t.
Proof.
intros M Pl [E|(h & u & H & Run & U)] Live.
- exact(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z t parked E Live).
- refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked U _).
refine(frozen_catch h u _ _ Run (frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z h parked H Live)).
+ change(mapped(state_frame h));now rewrite H.
+ change(driver_stack_placed(state_frame u));now rewrite <-U.
Qed.
End Catch.
End Qz2949.

Module Qz294a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1c53 Qz1a59 Qz1a6b Qz245b Qz2304 Qzdb Qz13d2 Qz13cd Qz46 Qze5 Qz1b09 Qzd8a Qz90 Qz1c41 Qz1c99 Qz1b90 Qz1b0a Qz5 Qz2cd Qz2db Qz1b08 Qz4b.
Import Qz13a3 Qz2061 Qz1f52 Qz2016 Qzd62 Qz2e3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma parked_allocations_forward {F}(s t:state 64 F)ev parent previous:
above_active_frame s t ev ->frame_record parent ->w2n ev+280<=w2n previous ->
full_packet s parent previous ->
forall b len,packet_allocations s parent b len ->packet_allocations t parent b len.
Proof.
intros Hi (_ & Roof & _) Gap (tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell t p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' & c & P & Data & Cap & Small & Heap & ->)].
- left;apply(relocated_back_five t s parent tab b len);[rewrite High by lia;exact Tab|symmetry;apply(High parent 136);lia| |exact T].
intros i Ii;symmetry;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite L in P;injection P as <-.
right;exists l,c;rewrite (High parent 88 ltac:(lia)ltac:(lia)), (High l 0 ltac:(lia)ltac:(lia)), (High l 16 ltac:(lia)ltac:(lia)).
auto 8.
Qed.

Lemma unfreeze_tail (start en y:S) parent prev tail bs pl rows n bo arr tx log buf address msg fence first lo:
packet_full_head start y ->current_chain y parent prev tail ->
observed_equal en y parent prev ->
(forall p r,List.In(p,r)tail ->
packet_live en y p bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo) ->
tail_separated y tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros ((ev & rec & rest & root & stack & ((A & C & _) & _) & N & Sp & _) & All) Ch Obs Frozen.
destruct(All parent prev tail Ch)as((l & _ & (_ & Tl & _) & _) & _).
destruct Ch as(E & R & Chain).
unfold active_child in E,A;rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst rest.
assert(Hi:above_active_frame y en parent).
{ intros a H;symmetry;apply Obs;split;[now right|intro Bad;subst a].
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros p r I.
destruct(Frozen p r I)as(prior & St & Fl & Apart).
exists prior;split;[exact St|split;[exact Fl|]].
destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
intros h q P Q Reg b len d k Alloc.
exact(Apart h q P Q Reg b len d k (parked_allocations_forward y en parent p r Hi Fr Above (Tl p r I) b len Alloc)).
Qed.
End Qz294a.

Module Qz294b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf61 Qz1c53 Qz1a59 Qz1a6b Qz245b Qz2304 Qzdb Qz13d2 Qz13cd Qz46 Qze5 Qz1b09 Qzd8a Qz90 Qz1c41 Qz1c99 Qz1b90 Qz1b0a Qz5 Qz2cd Qz2db Qz1b08 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Import Qz2949 Qz294a Qz245d Qz2891 Qz13a3 Qz17 Qz1911 Qz13ce Qz13d6 Qz454 Qzef9 Qz50 Qz1f52 Qz2016 Qzd62 Qz2061 Qz2e3 Qzd57.

Lemma return_tail (start x en z y:S) child rec parent prev rest kind message bs pl rows n bo arr tx log buf address msg fence first lo:
packet_full_head start x ->packet_full_head start y ->
return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n msg+176<=scratchStart ->mapped z ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->
saved_exit en z parent prev bs tx msg fence first ->
(forall q v,List.In(q,v)rest ->
packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo) ->
forall p b others,current_chain y p b others ->
tail_separated y others bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros (B & Per) Next Par (High & _) Before After Low M End Exit Frozen.
pose proof Next as((e & q & older & rt & st & Post & Nt & _ ) & _).
destruct(nested_frame_geometry _ _ _ Nt)as((F & Space & _) & _).
assert(St:driver_stack_placed y).
{ exists e,q;exact(conj F(conj(executing_stack_floor y e q Post)(conj Space(proj1 Post)))). }
pose proof(proj1(saved_exit_suffix en z y parent prev bs tx msg fence first Low M St End Exit))as ((A & Cur & _) & Obs & _).
clear e q older rt st Post Nt F Space.
pose proof Par as(Cs & _ & _ & _ & Lo & Gap & CAbove & Fr & Room & _).
intros p b others (Ep & Rp & Sp1).
destruct B as(c & r & tail & root & stack & ((Ec & Rc & _) & _) & N & Sp & _).
pose proof Cs as(E & R & Chain).
unfold active_child in Ec,E,A,Ep;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0 & Ht);injection Ht as <- <- <-.
assert(O:observed_equal x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n heap_limit)with scratchStart.
destruct H as([(off & Sm & ->)|Hi] & _);[rewrite frame_slot_offset by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(nested_link_cells _ _ _ _ _ NP)as(Links & _).
pose proof(transport_spill_links x y parent prev _ _ SpP Links O)as Sy.
pose proof(chain_determined _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
refine(unfreeze_tail start en y parent prev _ bs pl rows n bo arr tx log buf address msg fence first lo Next (conj A(conj Cur Sy)) Obs _).
intros f v I.
exact(frozen_suffix bs pl rows n bo arr tx log buf address msg fence first lo Before After en f z y M St End (Frozen f v I)).
Qed.
End Qz294b.

Module Qz294c.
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

Import Qz2098 Qz2741 Qz2216 Qz1979 Qz2097 Qz1a55 Qz1a6b Qz245d Qz2304 Qz1f55 Qzdb Qz454 Qz13d6 Qz34d Qz25f Qz250 Qz1c5 Qz1c6 Qzd57 Qzf Qz17 Qz13a3 Qz1911 Qz7e Qz50 Qz5 Qz2d4.
Import Qz44c.
Import Qz25bd Qz2894 Qz2893 Qz274c Qz2830 Qz2430 Qz1c99 Qz162.
Import Qz1c41 Qz289d Qz1a59 Qz2947 Qz1b12 Qz2891 Qz1b09 Qzd8a Qzef9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz294b Qz2061 Qz1f52 Qz2016 Qzd62 Qz2e3 Qz2cd Qz1b08.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Local Abbreviation Tails:=(fun y:S=>forall e c older,current_chain y e c older ->
tail_separated y older bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).
Theorem cleanup_tail (x y:S) j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
banked_buffer_head start x ->reserved_full_head start x bs tx msg fence first ->
packet_full_head start y ->
readable_launcher bs tx msg fence first x ->
finish_credit_at head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cleanup_step(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->
reached frame_finish_select mid child_arm ep ->state_frame en=state_frame ep ->
reached child_arm ep Qz34d.finish_body en ->mapped en ->G en ->epilogue_protected x en ->
return_parent x en child rec p r kind m tail ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(forall q v,List.In(q,v)tail ->
packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)) \/ Tails y) ->Tails y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup (dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(state_frame mid=state_frame x)in Eq.
assert(Mid:mapped mid)by(change(mapped(state_frame mid));now rewrite Eq).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x mid Eq Lx)as Lm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(epilogue_trans x mid en (epilogue_frame x mid Eq)
(epilogue_trans mid ep en Prot (epilogue_frame ep en Same)))as Protection.
destruct(selected_parent start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Same;exact(mapped_preserved _ _ _ _ Epi Mid)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:state_frame y=state_frame fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
(state_frame y=state_frame z \/exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u) ->Tails y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit & _).
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as[Keep|Direct];[|exact Direct].
exact(return_tail start x en z y child rec p r tail kind m bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
(proj1 Full) Next Parent Protection Before After Small (mapped_preserved _ _ _ _ Call Me) Suffix Exit Keep). }
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- exact(Return _ Call (or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call (or_intror(ex_intro _ exn eq_refl)) _).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qz294c.

Module Qz294d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qz2329 Qz28a0 Qz2925 Qz246c Qz24f2 Qz21af Qzd62 Qzdb Qz485 Qz2a5 Qz120c Qz120d Qz2be Qz2016 Qz46 Qze5 Qzd8a Qz11f8 Qzd57 Qz45f Qz17 Qz487 Qz47f Qzef9 Qz5 Qz13e9 Qz2328 Qz1216.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem result_frozen (origin s t:S) parked p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow Init.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
destruct(retdata_heap_step s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp & top & Step & Saved).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as((Et & Ct & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).

assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8)(message_result_push p) _ u t _ (proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked D B K Keep _).
exact(frozen_heap bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s u parked hp top Step
(fun k I=>Saved k (or_intror I)) Init).
Qed.

Theorem creation_result_frozen (origin s t:S) parked ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Init.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(creation_tail_run s t r ev empty (proj1 M) Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i [8;16;232] ->gas_cell x ev i=gas_cell s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(return_bank_frame s x ev rec Slots Bank)as Bk.
assert(Sx:startup_stack x ev rec).
{ split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite frame_slot_offset in A by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals _ _) End:globals t=globals z),<-G.
refine(full_globals_sound k _ (preserves_key_sound k 8) push_address _ x z _ (proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked
(eq_trans(f_equal (@memaddrs _ _) End)(eq_trans D Dx)) (eq_trans(f_equal (@be _ _) End)(eq_trans B Bx)) K _ Init).
intros a Fit;rewrite(f_equal (@memory _ _) End:memory t=memory z);exact(W a Fit).
Qed.
End Qz294d.

Module Qz294e.
Import asm.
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

Import Qz2925 Qz21af Qzd62 Qz2a5 Qz120d Qz2be Qz2016 Qz46 Qze5 Qz2bf Qz2b8 Qzd8a Qzd57 Qz17 Qzed4 Qz7e Qz5 Qz11f1 Qz2b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Section Suffix.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Context (origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address
(Qzd62.BuilderKeyBuffer buf) msg fence first lo).

Lemma refund_frozen (a c:state 64 F) parent:
frame_record parent ->mapped a ->active_child a parent ->evaluate(failed_accounting,a)=(None,c) ->
Frozen a ->Frozen c.
Proof.
intros Fr M A Account Live.
pose proof(failed_accounting_key a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k (proj1 M) Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D & _ & B & _).
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin a c parked D B (fun k _=>Keys k) _ Live).
intros p Bound;apply(failed_accounting_frame a c parent None (proj1 M) A Account).
intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia].
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_frozen (s t:state 64 F) ev r:
mapped s ->frame_record ev ->active_child s ev ->evaluate(cleanup_release,s)=(r,t) ->Frozen s ->Frozen t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:table_writes_separate cleanup_release s a).
{ destruct release_checked as(Calls & Glob & Body).
apply(frame_slots_separate _ _ _ _ _ _(proj1 M)Ev(slot_globals_checked _ _ Glob)(slot_calls_checked _ _ Calls)Body).
intros i[<-|[]] E;apply A;rewrite E,Off by lia;lia. }
exact(run_memory_cell cleanup_release s a(proj1 M)Safe(cleanup_release,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))release_registered _ Kk) s t _ (proj1 M) Run). }

refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked Dom Be Keys _ Gi).
intros;apply HK;lia.
Qed.

Lemma copy_frozen (x s:state 64 F) (ev rec:word 64):
mapped x ->w2n rec+104<=w2n ev ->selected_output_range x scratchStart (w2n rec) ->
evaluate(cleanup_copy,x)=(None,s) ->Frozen x ->Frozen s.
Proof.
intros Mx Gap Range Copy Gi.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(selected_copy_frame x s scratchStart (w2n rec)(proj1 Mx) End Range Copy)as K.
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After origin x s parked Dx Bx _ _ Gi).
- intros k I;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ I) x s _ (proj1 Mx) Copy).
- intros;apply K;now left.
Qed.
End Suffix.
End Qz294e.

Module Qz294f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz25bd Qz28aa Qz1a55 Qz204f Qz1a6b Qz25cb Qz294d Qz2924 Qz2925 Qz294e Qz1f4e Qz13e7 Qzd62 Qzefc Qzf0a Qzdb Qz1 Qz120d Qz2be Qz2016 Qz150 Qze5 Qz1b09 Qz2e3 Qzd8a Qz113c Qz11f8 Qzd57 Qz1ad0 Qz17 Qz1208 Qz47a Qz487 Qz47f Qz10 Qz1af8 Qz50 Qz13e8 Qz1b90 Qz5 Qze5f Qzc Qz1197 Qz1ad4 Qze1d.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma failed_frozen (origin s u a c:S) parked child parent previous:
let builder:=BuilderKeyBuffer buf in
let Good:=fun v:S=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
mapped u ->has_word u(strlit "child")child ->frame_record parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
evaluate(rollback_child_call,u)=(None,a) ->evaluate(failed_accounting,a)=(None,c) ->
Good u ->Good c.
Proof.
intros builder Good BL LT Joint Ch M Name Fr Low Gap Parent Iu Buf Zero View Roll Account Gu.
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Iu Buf (or_introl Zero) View Roll W)as(_ & _ & Ia & _ & High & _).
injection View as Mem Dom Be.
refine(refund_frozen bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
a c parent Fr (mapped_preserved _ _ _ _ Roll M) (proj1(proj1 Ia)) Account _).
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
exact(rollback_frozen bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin
u a child bound x y parked M Name Fc Ru (child_message_links_frame s u child msg Mem Links) Roll Gu).
Qed.

Theorem accounting_frozen (start head x s u v:S) parked child rec parent previous kind message rest p o cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
current_chain x child rec ((parent,previous)::rest) ->epilogue_protected x s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->G s ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
active_child s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_link s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
state_frame u=state_frame(switch_parent s parent previous) ->
has_word u(strlit "child")child ->
(p=failed_message_arm \/p=returned_message_arm) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live s s parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder G Bx Chain Prot Before After M Gs (Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _) Act Cur (Pa & Pr & Ki & Ms) Ahead Pl Bo Frame Ch Which Arm Flow Current Prior.
pose proof Stack as(Ev & Rc & _);unfold active_child in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Code:code u=code s)by exact(f_equal (@code _ _) Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply beacon_heap_transfer;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(parent_switch_index s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia) Saved (proj1 Joint))). }
assert(Bu:placed_frame_buffer u parent).
{ apply(buffer_fields_transfer s u parent);[rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:reserved_chain u bs tx msg fence first [(parent,previous)]).
{ eapply reserved_chain_frame;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0 [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(switched_return_bank start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
assert(Move:forall p,packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
packet_live s u p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ intros q I;refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first lo Before After s s u q Dom Byte _ _ I).
- intros key InK;rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent s parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite Mem. }
destruct Which as[->| ->].
- destruct(failed_arm_result_entry s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
refine(result_frozen s c v parked failed_message_result parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After (or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow _).
exact(failed_frozen s s u a c parked child parent previous Before After Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero View Roll Account (Move parked Prior)).
- destruct(returned_arm_result_entry head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
refine(result_frozen s c v parked cleanup_result parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After (or_intror eq_refl) Mc Fr Low Gap Bc Ic FC Tail Flow _).
refine(success_frozen_rows s u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked
Mu Fr Above Ch Iu Cu Pu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu After _ (Move parked Prior) Succ).
destruct(Move parent Current)as(prior & St & Fl & Apart).
exists prior;split;[exact St|split;[exact Fl|]].
intros h r P R Reg b len d k Alloc;exact(Apart h r P R Reg b len d k (allocations_same u s parent b len (eq_sym Mem) Alloc)).
Qed.
End Return.
End Qz294f.

Module Qz2950.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz25bd Qz2883 Qz1a55 Qz204f Qz1a6b Qz294f Qz2925 Qz294e Qz2304 Qzd62 Qz485 Qz2f5 Qz1 Qz352 Qz34d Qz151 Qz2be Qz2bc Qz2016 Qze5 Qzd8a Qzd57 Qz47d Qz17 Qz2053 Qz487 Qz47f Qz7e Qz5 Qz47c Qz11f1 Qz131.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Local Abbreviation Frozen:=(fun origin v:S=>fun parked=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo).
Lemma message_dispatch_frozen (en s last origin:S) result parent prev kind parked:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached Qz34d.finish_body en finish_dispatch s ->
frame_record parent ->w2n prev+104<=w2n parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p v,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(None,v) ->selected_output_range v scratchStart(w2n prev)) ->
(forall p v o,(p=failed_message_arm \/p=returned_message_arm) ->
evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Frozen origin v parked) ->
Frozen origin last parked.
Proof.
intros BL LT M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
exists p,(p=failed_message_arm \/p=returned_message_arm) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists failed_message_arm;now split;[left|].
- exists returned_message_arm;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
destruct(Transfer u (Some q) Pick Flow)as(p & Which & Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick (or_introl eq_refl))as(p & Which & Arm).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
refine(release_frozen bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
t last parent _ (mapped_preserved _ _ _ _ Prefix M) Fr Ev Release _).
exact(copy_frozen bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked
u t parent prev (mapped_preserved _ _ _ _ Pick M) Gap (Range p u Which Arm) Run (Account p u None Which Arm (or_introl eq_refl))).
Qed.

Theorem message_finish_frozen (start head x en z:S) child rec parent prev kind message rest result cell dir floor packet stop parked:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start x ->
return_parent x en child rec parent prev kind message rest ->epilogue_protected x en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped en ->G en ->beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en ->
kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(Qz34d.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
Frozen en en parent ->Frozen en en parked ->Frozen en z parked.
Proof.
intros G Bx (Chain & Link & NZ & Child & Low & Gap & Ahead & Fr & Room & Act & Cur & LinkEn) H Before After M Ge Entry Other Pl Bo Run Flow Current Prior.
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After en last z parked (eq_sym End) _).
refine(message_dispatch_frozen en u last en result parent prev kind parked Before After Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(finish_output_window head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(accounting_frozen bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v parked child rec parent prev kind message rest p o cell dir floor packet stop
Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm Current Prior).
Qed.
End Return.
End Qz2950.

Module Qz2951.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz20fd Qz1a59 Qz25d4 Qz244b Qz1f39 Qzdb Qz3 Qz14f4 Qz40a Qz5 Qz67b Qz162.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate guest_table.
Lemma deposit_cache {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed x ws bs ->cache_locations pl bs msg item ->
setter_band x y ws bs ->setter_words x y bs tx msg fence first ->
preserves_reservations x y bs tx msg fence first ->
(forall low,allocated_through low(globals x) ->allocated_through low(globals y)) ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
memaddrs y=memaddrs x ->be y=be x ->
cache_placed y ws bs /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Placed Loc Band Words Pass Mono Key Dom Byte.
split.
{ refine(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
intros;apply Band;lia. }
pose proof(cache_owns x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(Pass owns Rt)as Target.
refine(cache_owned_return y ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C)))Target).
destruct Target as(stop & os & fs & wm & Ptr & Align & Bound & _).
destruct C as((hp & H & Al & Lim & Base & Cache) & _).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p & P & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(cache_regions_frame x y hp stop ws item Cache Grow Key Dom Byte _).
pose proof Cache as(_ & (_ & Slot) & _ & Earlier & Ready).
destruct Placed as(l & u & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
intros b len a Region Within.
destruct Region as[(-> & ->)|S].
- unfold contained_word in Within;apply Band;lia.
- destruct(Loc b len S)as[(Low & Hi)|Late].
+ pose proof(instance_segment_after_header x hp item Ready b len S).
unfold contained_word in Within;apply Band;lia.
+ exact(Words owns Rt b len (or_intror(or_intror S)) Late a Within).
Qed.
End Qz2951.

Module Qz2952.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz21e4 Qz2467 Qz2503 Qz1979 Qz1a55 Qz2465 Qz1a59 Qz1a6b Qz2506 Qz2507 Qz1d6e Qzd62 Qzdb Qz3 Qz1 Qz34d Qz1a85 Qz46 Qze5 Qzd8a Qzd57 Qz17 Qz7e Qzf0b Qz5 Qz162 Qzde9 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Rows:=fun (s:state 64 F) L=>floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L.
Theorem deposit_rows_entry (s en mid:state 64 F) child message:
mapped en ->active_child en child ->frame_record child ->G en ->Live en ->
returned_deposit s en mid child message ->
exists x y rv hp len key,
reached finish_body s (function_body guestFn_set_code)x /\
table_heap_frame en x hp (heap_next hp (len+n2w 8)%w) /\mapped x /\G x /\Live x /\active_child x child /\
heap_ptr_at x (heap_next hp (len+n2w 8)%w) /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")len /\has_word x(strlit "addr")key /\
gas_cell x message 32=panSem.Word key /\w2n len<=65536 /\w2n hp+w2n len<=w2n heap_limit /\
preserves_reservations en x bs tx msg fence first /\call_records en x tx msg /\replay_extension en x bs tx msg /\
recovery_safe en x child /\gas_cell x child 160=panSem.Word(n2w 0) /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L).
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp & os & fs & ws & H & Al & Cap & _).
destruct(returned_setter s en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(fee_then_install en c x child _ _ Fr Fee Heap)as Step.
destruct(setter_heap head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step (eq_trans Gl (f_equal (fun g=>g |+ (strlit "heap_ptr",ValWord(heap_next hp (len+n2w 8)%w))) (proj1 Fee))))as(Gx & Lx).
destruct(install_resources en x bs pl rows n bo arr tx log builder msg fence first _ _ Step
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P & C & R).
destruct(install_high en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:active_child x child)by(unfold active_child;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:gas_cell x child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite frame_slot_offset by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Bridge:(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L)).
{ split.
- intros L Start.
refine(rows_heap_step en x hp _ bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96) L Start Step _ Before After).
intros k I;rewrite Gl,(proj1 Fee);destruct I as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros L End.
destruct Back as(MemG & Dom & Byte).
pose proof End as(prior & (rn & _ & _ & _ & _ & (p & old & fresh & warm & Ptr & Align & Lim & _) & _) & _).
assert(Globals:globals mid=globals y)by exact(f_equal snd MemG).
refine(rows_heap_step y mid p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96) L End _ ltac:(intros;now rewrite Globals) Before After).
constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Globals|exact Align|exact(conj(N.le_refl _)Lim)|
now rewrite Globals|now rewrite Globals|exact Dom|exact Byte|].
intros;now rewrite(f_equal fst MemG:memory mid=memory y). }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Step|]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step)
(conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Bridge)))))))))))))))))).
Qed.
End Install.
End Qz2952.

Module Qz2953.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz22b1 Qz2467 Qz2952 Qz1979 Qz1a55 Qz242d Qz2468 Qz24ff Qz252b Qz1d6e Qzd62 Qzdb Qz3 Qz1 Qz34d Qz436 Qz1a85 Qze5 Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition setter_rows_loss (head s:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:Prop:=
let Rows:=fun (x:state 64 HostMemory.HostMemory) L=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L in
exists x y rv hp len key L,reached finish_body s (function_body guestFn_set_code)x /\
mapped x /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
setter_child x child rec bs tx msg /\frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\
readable_key bs tx msg fence first x key /\
has_word x(strlit "code")hp /\has_word x(strlit "code_len")len /\has_word x(strlit "addr")key /\
keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier /\
evaluate(function_body guestFn_set_code,x)=(Some(panSem.Return rv),y) /\Rows x L /\~Rows y L.

Theorem deposit_setter_loss input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->setter_child en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->
returned_deposit s en mid child message ->
state_frame en=state_frame s ->
(exists L,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L /\
~floored_rows mid bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L) ->
setter_rows_loss head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble Order
Loc Msg Fr Rlo Gap Sp Low Ret Frame (L & Start & Lost).
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(deposit_rows_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Front & Back).
assert(Sep:readable_key bs tx msg fence first x key).
{ destruct Loc as(pm & addr & Ptr & Field & Held & Where).
rewrite Msg in Ptr;injection Ptr as <-.
assert(E:gas_cell x message 32=gas_cell en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold gas_cell;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(recovery_away _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as <-.
destruct Held as[K|K];[now left|right;exact(created_key_keep en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(setter_sponge start x y rv Map Base (reached_trans _ _ _ _ _ _ Sys Hit) Body)as Scratch.
destruct(R Reads)as(Rx & Cells).
assert(Cx:setter_child x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(recovery_stack en x child child Safe Fr(or_introl eq_refl) Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl) Buf).
- split;[exact(recovery_links en x child child Safe Fr(or_introl eq_refl) msg Cells Links)|exact Rx]. }
exists x,y,rv,hp,len,key,L;do 13(split;[assumption|]).
split;[apply Front;exact(rows_frame_step s en bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf)
msg fence first (w2n packet+96)L Before After Frame Start)|].
intro End;exact(Lost(Back L End)).
Qed.
End Qz2953.

Module Qz2954.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz2509 Qz1979 Qz1a55 Qz2508 Qz1d6e Qzd62 Qzdb Qz3 Qz18f1 Qz18f2 Qz1 Qz1a85 Qzd57 Qz17 Qz2ff Qz7e Qz50 Qz51 Qz1eb5 Qz5 Qz9fd Qz162.
Open Scope N_scope.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).
Local Lemma lookups:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.

Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L.

Lemma rows_data (x y:state 64 F):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Rows x ->Rows y.
Proof.
intros Data D B Rx.
pose proof Rx as(prior & (rn & _ & _ & _ & _ & (p & old & fresh & warm & Ptr & Align & Lim & _) & _) & _).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
refine(rows_heap_step x y p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96) L Rx _ ltac:(intros;now rewrite Gl) Before After).
constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)Lim)|
now rewrite Gl|now rewrite Gl|exact D|exact B|].
intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.

Theorem commit_rows_rule (s t:state 64 F) key ret:
mapped s ->G s ->Live s ->Rows s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Rows x ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\Rows y) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->Rows x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\Rows y) ->
Step s t /\Rows t.
Proof.
intros M Gs Ls Rs Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\Rows y).
assert(Lift:forall x,mapped x ->Step s x ->Rows x ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|exact(rows_data x y E D B Wx)].
exact(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\Rows y ->P(state_frame y)).
{ intros (Sy & Wy).
pose proof(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(mapped_preserved _ _ _ _ Eval Mx)St Wy). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Wx Eval).
- intros y E D B;split;[|exact(rows_data s y E D B Rs)];exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qz2954.

Module Qz2955.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz2523 Qz2529 Qz2520 Qz2526 Qz2521 Qz2954 Qz2509 Qz2575 Qz1979 Qz1a55 Qz2508 Qz1f0f Qz1f21 Qzd62 Qzdb Qz3 Qz2527 Qz17e Qz191e Qz1a85 Qzd57 Qz17 Qzdfe Qz7e Qz51 Qz1a3 Qz5 Qz1d Qz9ec Qz6b0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear := (function_body guestFn_destroy_storage).

Theorem clear_rows_effects L input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L in
let Write:=fun x y=>Step x y /\gas_cell y tx 32=gas_cell x tx 32 /\Rows y in
mapped start ->mapped s ->reached Qz1d.entry_call start clear s ->G s ->Live s ->Rows s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->storage_key_order bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
Step s t /\Rows t.
Proof.
intros D start G Live Step Rows Write Ms M Site Gs Ls Rs PL Before After Output Array Floor Order Body.
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(clear_storage_key input ctxt s0 k s clear s bs tx log D Site (reached_root _ _) Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)Wy)). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia) x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
exact(rows_data bs pl rows n bo arr tx log buf msg fence first packet address Before After L x y E Dom B (proj2(proj2 W))). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
destruct(clear_buffer head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap K Run)as(S & Eq & _).
refine(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
pose proof Lx as(_ & (_ & _ & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Lim & _ & TF & FM & Top & Fit & _) & _) & _).
pose proof(w2n_lt hp)as Dim.
destruct Order as(Lo & Hi).
destruct(storage_key_range x y (block_key_address bs)v(proj1 Mx)K ltac:(lia)Run)as(Gl & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
exact(key_buffer_rows x y bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first(w2n packet+96)L Lo Gap After Gl Dom B Keep(proj2(proj2 W))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _ & Rx).
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(S & Eq & _).
refine(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
exact(proj2(storage_mark_preserves head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L Mx After Order Gx Rx K Run)).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & Rx).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as At.
pose proof(eq_trans Eq Sl)as Slot.
destruct(clear_delete start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v
Ms Gx Lx PL Before After Output Array Floor Slot T K At Run)as(S & Keep & _).
refine(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(conj S(conj Keep _)))).
pose proof Rx as(_ & (_ & _ & _ & (h0 & outer & rws & _ & _ & Id & (_ & Slot0 & _) & _) & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(proj2 Slot0)as S0;rewrite Slot in S0;injection S0 as Eq0;subst tab.
pose proof(proj2(proj1(proj2 Gx)))as Fields.
pose proof(Fields (Build_record_table 32 20 24 8) _ ltac:(cbn;auto 10) Slot)as High.
rewrite Id in T,High.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
set(builder:=BuilderKeyBuffer buf).
destruct(directory_delete_facts x key bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
Mx Before After High T K (floored_live_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx))as(_ & _ & _ & Ext).
exact(jdel_directory_rows Qz1d.entry_call start x y key v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K Rx Ext).
- exact(Lift s M(conj(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl Rs))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End Qz2955.

Module Qz2956.
Import SourceSemantics SourceAllocation Parameters.
Import HostMemory.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cb5 Qzd6b Qz66d Qz22b1 Qz2186 Qz2502 Qz250a Qz1979 Qz225b Qz1a55 Qz1a68 Qz253b Qz1a5b Qzd62 Qzf0a Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qz113c Qz1ebf Qzd57 Qz1192 Qz17 Qzdfe Qz1f0b Qz60f Qzef9 Qz7e Qz9ff Qz1a5a Qz1a3 Qz1642 Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz6b0 Qz162 Qze1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem hash_history_rows {F} L(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->Live origin ->G s ->floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L ->hash_reservations origin s bs tx msg fence first key ->
(forall a,query_words key 32 a ->contained_word key 32 a) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
gas_cell s tx 48=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1d.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L.
Proof.
intros G Live Ms (_ & (_ & _ & _ & _ & _ & _ & Orig & _) & _) (_ & (_ & Fields) & _)
(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & Pf) Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key /\len=32)).
assert(Rs:runtime_tables_owning s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(bound_row_nth _ _ _ 5%nat (Build_record_table 48 32 32 8) Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields (Build_record_table 48 32 32 8) tab ltac:(cbn;auto 10) Slot)as Gap.
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(owner_jset_rows start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot) Rows ltac:(lia))as Step.
assert(Query:forall hp r,heap_ptr_at s hp ->table_address r=tab ->truncate_row s hp r ->resident_read_key hp r key).
{ intros hp r H A Tr.
pose proof(hash_undo_key s bs tx msg fence first owns tab hp r key Rs (or_intror(conj eq_refl eq_refl)) Q Slot H A Tr)as K0.
pose proof(proj2(resident_tx_key_at s tab key hp r (resident_from_undo s tab key K0) H A (proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite <-A;exact(Query hp r H A Tr)))
as((next & (c & Post) & Bound) & _).
exists next;split;[exists c;exact Post|exact Bound].
Qed.

Theorem readable_setter_rows L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L ->beacon_reads s bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->has_word s(strlit "addr")key ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
startup_stack s child rec ->placed_frame_buffer s child ->child_message_links s child msg ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Rows Reads PL Before After Output Array Floor Sponge Nibble Order
Ready Addr Fr Rlo Gap St Buf Links Body.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct Ready as[Sep|Held].
- destruct Reads as(Cache & Idx & _).
pose proof(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[LowKey|H];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key (conj RM(conj Cache Idx)) LowKey)|now left]. }
destruct(key_facts_of_lookup s bs tx key Idx Mode)as(Kp & Kb).
exact(get_account_rows input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L
D (reached_trans _ _ _ _ _ _ Sys Path) U P Body ltac:(lia) ltac:(lia) Before After key Kp Kb Addr Rows).
- destruct(created_key_reads s bs tx msg fence first key Held (proj1(proj2 Reads)))as(Tk & Bk).
exact(resident_getter_rows input ctxt s0 k lower sys s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L key ret
D Map Sys Path U P Rows Before After ltac:(lia) Tk Bk Addr Body ltac:(lia)).
Qed.
End Qz2956.

Module Qz2957.
Import Qz46.
Import Qz436 Qz1a4a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz66d Qz21e4 Qz2512 Qz2513 Qz2502 Qz2176 Qz1979 Qz1a55 Qz212d Qz1a6b Qz244b Qz1d6e Qzd62 Qz3 Qz1 Qz1853 Qz16f4 Qz1a85 Qzd57 Qz400 Qz17 Qz2ff Qz7e Qz50 Qzf0b Qz5 Qz67b Qz1e86 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* First account for writes to the low hashing workspace with the old
   heap frontier, then advance the frontier without changing memory. *)
Lemma hash_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top L:
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 F=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
globals t=globals s |+ (strlit "heap_ptr",ValWord top) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W (prior & (rn & Facts) & Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,heap_ptr_at s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(heap_fold s hp p H P)in High;exact(W a Low High). }
destruct(beacon_interval_rows s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Before After (fun _ _=>eq_refl)(fun _ _=>eq_refl) D B (fun p a P Low High _=>Keep p a P Low High)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next & (count & Post) & Floor).
- exists next;split;[exists count;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(rows_heap_step u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Lu _ _ Before After).
1:constructor;[exact H|unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|
rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
intros k I;destruct I as[<-|[<-|[<-|[]]]];rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Theorem hash_rows_entry L (s t:state 64 F)ptr len key st pad frontier ret:
mapped s ->G s ->Live s ->floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\G en /\Live en /\floored_rows en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_words s en bs tx msg fence first /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M Gs Ls Rows Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L0 U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(beacon_read_heap head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia) Output Array Floor H Top Align ltac:(lia) _ _ _ _ D B _).
5:{ intros a [Lo|[E|(_ & _ & Sfront & _)]] EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
- apply W;[lia|now left]. }
all:try intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L0;apply Band;lia).
pose proof(hash_live s en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) hp next
Before After H Align ltac:(lia) Gl D B Above Ls)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))
H Top Align Span Gl D B Above)as(P & C & R).
pose proof(hash_rows s en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) hp next L Before After H Align ltac:(lia) Gl D B Above Rows)as EnRows.
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj EnRows(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj (setter_words_heap s en bs tx msg fence first hp H Above)(conj Updates End)))))))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Code.
- unfold has_word;rewrite Loc by discriminate;exact Addr.
- intros x(j & Jj & ->);unfold contained_word.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
rewrite(query_cell_address hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+ intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact D|intros low(p & Ptr & Bound)].
exists next;split;[exact Top|rewrite(heap_fold s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End Qz2957.

Module Qz2958.
Import Qz436 Qz1a4a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz66d Qz2957 Qz1979 Qz1a55 Qz2508 Qz2515 Qz1d6e Qzd62 Qzdb Qz3 Qz1 Qz1a85 Qzd57 Qz400 Qz17 Qz2ff Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz67b Qz9fd Qz1e86.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.

Let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(function_body guestFn_set_code).

Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L.
Theorem setter_rows_rule (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->Rows s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Rows x ->Step x y /\Rows y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y /\Rows y) ->
Rows t.
Proof.
intros M Gs Ls InitialRows Code Len Addr Scratch Low Run Time Publish Account.
destruct(hash_rows_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor L s t ptr len key st pad frontier ret M Gs Ls InitialRows Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & EntryRows & Hash & Narg & Ptr & Key & Words & Own & C & R & High & Preserved & Updates & Back).
pose proof(setter_hash_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>Progress s x hp /\Rows x).
assert(Next:forall x y,I x ->Step x y /\Rows y ->I y).
{ intros x y (Px & X) (E & Y).
exact(conj(setter_advance head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)Y). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- exact(rows_frame_step x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L Before After E (proj2 Px)). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates (conj Initial EntryRows)).
- intros x (((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ refine(rows_heap_step x y p top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)L (proj2 Px) Frame _ Before After).
intros name InK;apply Keys;destruct InK as[<-|[<-|[<-|[]]]];discriminate.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Publish x y v tab desc hp Site Mx (proj1 Px) Words T K V Slot Body Ty (proj2 Px))).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Account b x y v hp Which Site Mx (proj1 Px) (Inh key Key) Body Ty (proj2 Px))). }
destruct(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)as((Eff & _) & Last);auto.
Qed.

End Rule.
End Qz2958.

Module Qz2959.
Import Qz9e3 Qz891.
Import Qz436 Qz1a4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz22b1 Qz250d Qz1979 Qz24fe Qz1a55 Qz2518 Qz24ff Qz2508 Qz2956 Qz2958 Qz244a Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz9ff Qz1a3 Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_rows_commit L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->Rows s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y /\Rows y) ->
Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->setter_child x child rec bs tx msg).
{ intros x h ((_ & _ & Safe & _ & _ & Replay) & _);exact(setter_child_frame s x child rec bs tx msg Fr Safe Replay Child). }
refine(setter_rows_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) L s t ptr len key st pad frontier ret lower M Gs Ls Initial Code Len Addr Scratch Low Body (N.le_trans _ _ _ Time End) _ _).
- intros x y v tab desc hash Hit Mx ((Gx & Lx & _) & Hash) Q T K V Slot Run _ Rx.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(hash_publication start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(hash_history_rows L start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Rx Hash Q Before After Slot T K V At Run)as Ry.
pose proof Ry as(next & (rn & State) & Bound).
assert(Ly:Live y)by(exists next;split;[exists rn,L;exact State|exact Bound]).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros b x y v h Which Hit Mx Px Key Run Ty Rx.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty Rx)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(created_key_keep s x bs tx msg fence first key Pass K)]. }
split.
+ exact(proj1(readable_setter_get_account input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run)).
+ exact(readable_setter_rows L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Rx Reads PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End Qz2959.

Module Qz295a.
Import Qz9e3 Qz891.
Import Qz436 Qz1a4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qzd6b Qz251e Qz2954 Qz22b1 Qz1979 Qz24fe Qz1a55 Qz251c Qz24ff Qz2508 Qz2959 Qz244a Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qz1ebf Qzd57 Qz400 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz1642 Qz5 Qz1d Qz6b0 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem account_rows_publication {F} L(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun u:state 64 F=>floored_rows u bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first(w2n packet+96)L in
mapped start ->G s ->Live s ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1d.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Live t.
Proof.
intros G Live Ms Gs
(prior & (rn & N & C & D & Tg & R & O & E & Cv) & Pf) Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0 & _ & fresh0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & _ & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
destruct(bound_row_nth _ _ _ 1%nat (Build_record_table 16 20 24 32) Tx eq_refl)as(q & _ & (Dom & _) & _).
pose proof(Fields (Build_record_table 16 20 24 32) tab ltac:(cbn;auto 10) Slot)as Gap.
destruct(query_jset_rows start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia) ltac:(lia) Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot) Rows ltac:(lia)
(fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))
as((last & (c & PostLive) & Bound) & _).
exists last;split;[exists c;exact PostLive|exact Bound].
Qed.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_rows_clear L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Rows:=fun x:state 64 HostMemory.HostMemory=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->Rows s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached main sys(function_body guestFn_destroy_storage)x ->
mapped x ->G x ->Live x ->Rows x ->setter_child x child rec bs tx msg ->
evaluate(function_body guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y /\Rows y) ->
Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(setter_rows_commit L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me ((Ge & Le & _ & ToEntry & _) & _) Ce Ke Run _ Entry.
assert(Keep:forall x,Step en x ->setter_child x child rec bs tx msg).
{ intros x (_ & _ & Safe & _ & _ & Replay);exact(setter_child_frame en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_rows_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) L en fin key rv Me Ge Le Entry Ke Run _ _).
- intros x y v tab value Hit Mx Sx Rx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(created_key_keep en x bs tx msg fence first key ToJournal
(created_key_keep s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
pose proof(account_rows_publication L start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Rx Ready PL Before After Output Array Floor Slot T K V At Eval)as Ry.
destruct(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V At Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval)as(Safe & Replay & Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Rx Eval;pose proof Sx as(Gx & Lx & _).
exact(Destroy x y v (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx Rx (Keep x Sx)Eval).
Qed.
End Qz295a.

Module Qz295b.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz2955 Qz1979 Qz1a55 Qz295a Qz2953 Qz3 Qz34d Qz436 Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem no_setter_rows_loss input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
~setter_rows_loss head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Sys Path U P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
(x & y & rv & hp & len & key & L & At & Mx & Gx & Cx & Fr & Rlo & Gap & Ready & Code & Len & Addr & Scratch & Body & Rows & Lost).
pose proof Rows as(prior & (rn & State) & Bound).
assert(Lx:Live x)by(exists prior;split;[exists rn,L;exact State|exact Bound]).
apply Lost.
refine(setter_rows_clear L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key sponge_state_address sponge_pad_address sponge_frontier rv
D Map Sys (reached_trans _ _ _ _ _ _ Path At) U P Time Gx Lx Rows Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body _).
intros a b v Site M Ga La Ra _ Run.
exact(clear_rows_effects L input ctxt s0 k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Map M (reached_trans _ _ _ _ _ _ Sys Site) Ga La Ra PL Before After Output Array Floor Order Run).
Qed.
End Qz295b.

Module Qz295c.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import HostMemory.
Import asm.
Import extra.
Import Qz1219 Qz1cba Qz1ef2 Qz1cc4 Qz25de Qz2951 Qz252d Qz2467 Qz1f40 Qz1979 Qz20fd Qz1a55 Qz245e Qz2014 Qz242d Qz1a6b Qz2304 Qz24ff Qz244a Qz1f39 Qz1f41 Qzd62 Qzdb Qz3 Qz2f5 Qz44f Qz34d Qz436 Qzd8a Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz9ae Qz1830.
Import Qz40a.
Import Qz2953 Qz1a85.
Import Qz295b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returned_rows input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
state_frame en=state_frame s ->
G s ->Live s ->returned_deposit s en mid child message ->
forall L,floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L ->
floored_rows mid bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)L.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
Frame Gs Ls Ret L Source.
pose proof(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)as Le.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Frame;exact M).
pose proof(f_equal (@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal (@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(joint_to_reads s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first J)as Reads.
assert(Child:setter_child s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(setter_child_frame s en child rec bs tx msg Fc (setter_full s en(epilogue_frame s en Frame))
(replay_frame s en bs tx msg Frame) Child)as Ce.
assert(Loce:readable_target bs tx msg fence first en child)by exact(readable_target_frame bs tx msg fence first s en child Frame Loc).
apply NNPP;intro Lost.
apply(no_setter_rows_loss input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec
D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(deposit_setter_loss input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret Frame
(ex_intro _ L(conj Source Lost))).
Qed.
End Qz295c.

Module Qz295d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz2880 Qz2896 Qz2893 Qz2890 Qz2891 Qz2895 Qz2894 Qzdb Qz485 Qz2f5 Qz1 Qz488 Qz352 Qz34d Qz151 Qz2be Qze5 Qz2bf Qz2b8 Qzd8a Qz47d Qz17 Qz47f Qz7e Qz50 Qz5 Qz131.
Import Qz289d Qz1a59 Qz289e.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1b12 Qz2329 Qz28ab Qz2896 Qz2893 Qz2891 Qz28a9 Qz2895 Qz28a1 Qz2894 Qz246c Qz24f2 Qz1f4d Qz1f4e Qzd62 Qzdb Qz485 Qz1 Qz120d Qz488 Qz2bc Qz46 Qze5 Qzd8a Qz11f8 Qz17 Qzef9 Qz5 Qz1ad9 Qz2328 Qz162 Qz1b90 Qz1af8 Qz21b3 Qz1911 Qz1a55 Qz1b09.
Import Qz289d Qz1a59 Qz289c Qz24fa Qz2307 Qz2308 Qz21e4.
Import Qz294e Qz294d Qz2925 Qz2924 Qz2016 Qzd57.
Section Older.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Context (origin:S)(parked:word 64).
Local Abbreviation Good:=(fun t:S=>packet_live origin t parked bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo).

Lemma creation_dispatch_frozen (en s last:S) result parent prev child empty:
mapped s ->active_child s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qz34d.finish_body en finish_dispatch s ->
frame_record parent ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(finish_dispatch,s)=(Some result,last) ->
(forall p x v o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
((gas_cell s child 160<>panSem.Word(n2w 0) /\p=failed_message_arm) \/
(gas_cell s child 160=panSem.Word(n2w 0) /\p=successful_create_result)) ->
reached Qz34d.finish_body en p x ->evaluate(p,x)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good v) ->
Good last.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(dispatch_before_release,s)=(r,t) /\
((r=None /\evaluate(cleanup_release,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(r=Some result /\t=last /\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(dispatch_before_release,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Pref).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv & ->)|(exn & ->)].
+ exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_release ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) t last exn (proj1(mapped_preserved _ _ _ _ Pref M)) Dispatch). }
destruct Split as(t & r & Run & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
destruct(creation_arm_at Qz34d.finish_body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
pose proof(Account p (set_var(strlit "empty")(ValWord empty)s) v r eq_refl C CasesP Site Arm Flow)as Live.
pose proof(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin v t parked Frame Live)as Lt.
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|exact Lt].
assert(Ev:active_child t parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(release_frozen bs pl rows n bo arr tx log buf address msg fence first lo Before After origin parked
t last parent _ (mapped_preserved _ _ _ _ Run M) Fr Ev Release Lt).
Qed.

Theorem creation_success_frozen (head u v:S) child parent previous o
cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
mapped u ->frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
return_bank u parent previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->
reserved_chain u bs tx msg fence first [(parent,previous)] ->full_packet u parent previous ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(successful_create_result,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
Good u ->Good v.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok Current Prior.
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(cleanup_step_then incorporate_success_call create_success_tail _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & Tail).
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:return_bank c parent previous).
{ apply(return_bank_frame u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold success_parent_fields;cbn in Hit |- *;tauto. }
pose proof(mapped_preserved _ _ _ _ Succ Mu)as Mc.
refine(creation_result_frozen origin c v parked parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After Mc Fr Low Gap Bc Ic Tail Ok _).
exact(success_frozen_rows origin u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked
Mu Fr Above Ch Iu Cu Pu Logs Fu After Current Prior Succ).
Qed.
End Older.
End Qz295d.

Module Qz295e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz1cba Qz1cc4 Qz2463 Qz1f40 Qz21b1 Qz2089 Qz245e Qz2468 Qz2304 Qz1f39 Qz1f41 Qzd62 Qzdb Qz1a85 Qz2016 Qz1f52 Qz46 Qze5 Qz1b09 Qzd8a Qz1b90 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Lemma deposit_packet_back {F}(s mid:state 64 F) parent prev:
frame_record parent ->full_packet s parent prev ->
(forall a,w2n prev+104<=w2n a ->memory mid a=memory s a) ->
forall b len,packet_allocations mid parent b len ->packet_allocations s parent b len.
Proof.
intros(Floor & Roof & _)
(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & C & D & E) & (l & data & count & max & L & _ & _ & Room & _) & Lower & Above & _) Keep b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n prev+104<=w2n p ->w2n p+i<=w2n parent+280 ->gas_cell mid p i=gas_cell s p i).
{ intros p i H Bound;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' & z & P & Data & Cap & Small & Heap & ->)].
- left;refine(relocated_back_five s mid parent tab b len Tab _ _ T).
+ apply(High parent 136);lia.
+ intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite High in P by lia;rewrite L in P;injection P as <-.
rewrite High in Data,Cap by lia;right;exists l,z;auto 8.
Qed.

Lemma deposit_rows_join {F}(start s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb parent:
let builder:=BuilderKeyBuffer buf in
let Rows:=fun y L=>floored_rows y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
Layout s ->Packet s ->
(exists ws item,live_cache s ws item /\cache_placed mid ws bs /\cache_locations pl bs msg item /\
cache_prefix mid ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
(forall b len,packet_allocations mid parent b len ->packet_allocations s parent b len) ->
(forall L,Rows s L ->Rows mid L) ->
Layout mid /\Packet mid.
Proof.
intros builder Rows Layout Packet (ws & item & L & Work & PW & Placed & Loc & C & Gap & Old)
Live (w & q & Cache & P & _ & New) Back Step.
destruct(live_cache_unique s ws item w q (proj1 C) Cache)as(-> & ->).
split.
- exists ws,item,L;exact(conj Work(conj PW(conj P(conj Loc(conj New(conj Gap(Step L Old))))))).
- destruct(packet_live_rows s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)
as(R & RR & Away).
refine(packet_from_rows mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R (Step R RR) _).
intros r I b len c k A;exact(Away r I b len c k (Back b len A)).
Qed.

Lemma deposit_rows_failure {F}(start before s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb
child rec parent prev message rest:
let builder:=BuilderKeyBuffer buf in
let Rows:=fun y L=>floored_rows y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) ->
Layout s ->Packet s ->
(exists ws item,live_cache s ws item /\cache_placed mid ws bs /\cache_locations pl bs msg item /\
cache_prefix mid ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
~(Layout mid /\Packet mid) ->
exists L,Rows s L /\~Rows mid L.
Proof.
intros builder Rows Layout Packet Parked Return High LayoutS Live Cache Lost.
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
apply NNPP;intro None;apply Lost.
refine(deposit_rows_join start s mid bs pl rows n bo arr tx log buf address msg fence first lo kb parent
LayoutS Live Cache (deposit_packet_back s mid parent prev Fr Pk _) _).
- intros a H;apply High;[lia|apply recovery_away;[exact Fc|right;lia]].
- intros L At;apply NNPP;intro Bad;exact(None(ex_intro _ L(conj At Bad))).
Qed.
End Qz295e.

Module Qz295f.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import HostMemory.
Import asm.
Import extra.
Import Qz1219 Qz2762 Qz24fc Qz2469 Qz1979 Qz2763 Qz252f Qz2767 Qz1a55 Qz245e Qz2014 Qz242d Qz2468 Qz1f4f Qz245d Qz246c Qz24f2 Qz2304 Qz13e7 Qzd62 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qz11f8 Qzd57 Qz17 Qz1208 Qz47a Qzdfe Qz60f Qz7e Qz50 Qz40a Qz13e8 Qzf0b Qz5 Qze5f Qz1d Qz2cd Qz2d4 Qz1830.
Import Qz2893 Qz2894 Qz289f Qz28aa Qz2890 Qz2247 Qz162 Qze5 Qz488 Qz151 Qz4b.
Import Qz28ac.
Import Qz289d Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz295c Qz2924 Qz295d Qz2925 Qz295e Qz2016 Qz1f52.
Theorem normal_finish_frozen input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first s child ->gas_cell s child 112=panSem.Word message ->
bank_excludes_record s child rec ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
G s ->Live s ->
let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow Gs Ls Frozen Current Prior.
destruct(normal_switch_credit input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & ChildPay & (sn & _ & Frame & _ & _ & _ & _ & Ret) & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
Records & Replay & High & Keys & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
pose proof(returned_rows input ctxt s0 k lower sys head before s sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Frame Gs Ls Ret)as Rows.
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(recovery_away child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in *.
pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Zero. }
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s last z parked (eq_sym End) _).
refine(creation_dispatch_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s parked s u last result parent prev child ew Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne & _)|(_ & ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal (@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal (@be _ _)X).
assert(Names:forall name,List.In name (builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply beacon_heap_transfer;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(saved_exit_frame s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,allocated_through low(globals s) ->allocated_through low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(creation_packet s x bs tx msg fence first parent prev Fr (eq_trans Dom Domain) GrowX
(proj1(proj2(proj2(proj2 Ix0)))) Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns & Rt & Seg);destruct(Seg parent prev (or_introl eq_refl)b len Rel)as(O & Lb);exact(LowCells owns Rt b len O Lb a C)))
as(Cx & Px & Lx).
pose proof Tables as(h & os & fs & ws & _ & _ & _ & _ & _ & FM & _).
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).
assert(Move:forall p,Frozen p s ->Frozen p x).
{ intros q LiveQ.
destruct(packet_live_rows s s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LiveQ)as(L & Rq & Sep).
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s mid x q Dom Byte _ _
(frozen_from_rows s mid q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L (Rows L Rq) Sep)).
- intros key InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX. }
refine(creation_success_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s parked
head x y child parent prev o cell dir floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok _ (Move parked Prior)).
destruct(Move parent Current)as(prior & St0 & Fl0 & Apart).
exists prior;split;[exact St0|split;[exact Fl0|]].
intros h0 q P0 Rq Reg b len d j Alloc.
refine(Apart h0 q P0 Rq Reg b len d j (deposit_packet_back s x parent prev Fr Pk _ b len Alloc)).
intros a W;rewrite MemX;apply Hi;lia.
Qed.
End Qz295f.

Module Qz2960.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import HostMemory.
Import asm.
Import extra.
Import Qz2751 Qz275e Qz2761 Qz275d Qz2769.
Import Qz21e4 Qz2469 Qz1979 Qz2768 Qz1a55 Qz245e Qz242d Qz1a6b Qz245d Qz246c Qz2304 Qz1f55 Qzdb Qz3 Qz34d Qz436 Qz46 Qzd8a Qzd57 Qz17 Qzdfe Qz60f Qz7e Qz5 Qz1d Qz2d4 Qz1830 Qz4b.
Import Qz28ad Qz28af Qz28b2 Qz25bd Qz204f Qz2893 Qz2894 Qz162.
Import Qz289d Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz295f Qz2016 Qzd62.
Theorem normal_selection_frozen input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
banked_buffer_head start before ->epilogue_protected before s ->call_records before s tx msg ->preserves_reservations before s bs tx msg fence first ->
readable_target bs tx msg fence first before child ->gas_cell before child 112=panSem.Word message ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
return_bank s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
G s ->Live s ->
let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow Gs Ls Frozen Current Prior.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold active_child in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->gas_cell s child i=gas_cell before child i).
{ intros i Small;unfold gas_cell;apply High.
destruct Fr as(Lo & Hi & _);change(w2n heap_limit)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia. }
assert(LocS:readable_target bs tx msg fence first s child).
{ refine(readable_target_regions bs tx msg fence first before s child _ _ (WordKeep 112 ltac:(lia)) Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia. }
refine(normal_finish_frozen input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow Gs Ls Current Prior).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qz2960.

Module Qz2961.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qzf61 Qzd6b Qz282e Qz1924 Qz1979 Qz2064 Qz2063 Qz2018 Qz2061 Qz1a55 Qz2430 Qz254c Qz1a6b Qz2304 Qz1f55 Qzd62 Qz44c Qz1f52 Qz25f Qz2e3 Qzd8a Qzd57 Qz1ad0 Qz17 Qz1c3f Qz50 Qz1b90 Qz5 Qz2cd Qz1b08 Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz18bb Qzf0b Qz1a59.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma parked_owner (start x en:S) child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
readable_launcher bs tx msg fence first x ->
return_parent x en child rec parent prev kind message rest ->
epilogue_protected x en ->preserves_reservations x en bs tx msg fence first ->
forall p pr,List.In(p,pr)((parent,prev)::rest) ->
runtime_tables_owning en bs tx msg fence first(packet_allocations en p).
Proof.
intros (Head & _) Ready Target Hentry Pass.
destruct(readable_same bs tx msg fence first x x eq_refl Ready)as(_ & _ & Fields & _).
pose proof(proj1 Target)as Ch.
destruct Target as(_ & _ & _ & _ & Floor & Gap & Above & Fp & _).
destruct Head as(((c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _) & Per) & ReservedFrames).
pose proof Ch as(Ach & Rch & Sch).
unfold active_child in Ec,Ach;rewrite Ach in Ec;injection Ec as <-;rewrite Rch in Rc;injection Rc as <-.
pose proof(chain_determined _ _ _ _ Sp _ (proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l & _ & (_ & Tl & _) & _) & _).
intros p pr I.
destruct(saved_parent_index p pr rec _ I)as(childrec & Id).
destruct(Fields childrec p (ex_intro _ child(ex_intro _ rec(ex_intro _ ((parent,prev)::rest)
(conj Ch Id)))))as((_ & _ & Logx) & _).
assert(Single:reserved_chain x bs tx msg fence first [(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns & Rt & R);exists owns;split;[exact Rt|].
intros q h [Eq0|[]];injection Eq0 as <- <-;exact(R p pr(or_intror I)). }
pose proof(reserve_active_packet x bs tx msg fence first p pr [] Single Logx)as Own.
destruct(nested_records_above _ _ _ _ _ N p pr I)as(AboveP & Fr).
assert(Hi:above_active_frame x en child).
{ intros a H;apply(proj1 Hentry);change(w2n heap_limit)with scratchStart;lia. }
pose proof(parked_allocations_high x en child p pr Hi Fr AboveP (Tl p pr I))as Back.
exact(runtime_table_restriction en bs tx msg fence first _ _ Back (Pass _ Own)).
Qed.
End Qz2961.

Module Qz2962.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz24f5 Qz2469 Qz2754 Qz2756 Qz275d Qz245e Qz2014 Qz2468 Qz1a6b Qz245d Qz246c Qz24f2 Qz2304 Qzd62 Qzdb Qz46 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz1208 Qz47a Qzef9 Qz50 Qzf0b Qz5 Qz2cd Qz2d4 Qz1197.
Import Qz2893 Qz2894 Qz289f Qz28aa Qz2890 Qz2247 Qz162 Qze5 Qz488 Qz151 Qz4b.
Import Qz28ae.
Import Qz289d Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz294f Qz295d Qz294d Qz2925 Qz25cb Qz2016 Qz1f41 Qzd57 Qz1 Qz44f Qz47f Qz2467 Qz7e Qz34d.
Theorem failed_creation_frozen (before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked:
mapped s ->return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
metered_transition head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let Good:=fun v:S=>packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
(forall en mid,reached Qz34d.finish_body s creation_finish_prefix en ->state_frame en=state_frame s ->has_word en(strlit "kind")(n2w 2) ->has_word en(strlit "child")child ->
evaluate(creation_finish_prefix,en)=(None,mid) ->has_word en(strlit "msg")message -> ~returned_deposit s en mid child message ->Good mid) ->
Good z.
Proof.
intros M Bank (Joint & ev & r & p & pr & k & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & _ & Pk & _)
(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink) Flow
(en & mid & Path & Frame & K & Ch & Ms & Pre & Le & Ge & Failed) Fail.
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold active_child in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
destruct(Failed Fail)as(ChildPay & Gm & Protection & Records & Flag & Pres & Replay & u & last & At & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer & Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj (proj1 Initial)(conj (proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
pose proof(recovery_from_frame s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep & Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(Keep a H(recovery_away child a Fc(or_intror L)))).
assert(St:startup_stack mid child rec).
{ split;[unfold active_child;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(recovery_stack s mid child child Safe Fc (or_introl eq_refl) Pl). }
set(builder:=BuilderKeyBuffer buf)in *.
destruct(replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay
(joint_to_reads s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:joint_live bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(runtime_tables_with_packet mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(reads_to_joint mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm))) Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc (or_introl eq_refl) B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold active_child in E;rewrite A in E;injection E as <-.
exact(recovery_links s mid child child Safe Fc (or_introl eq_refl) msg Cells Links). }
pose proof(recovery_links s mid child parent Safe Fr (or_intror Above) msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(mapped_preserved _ _ _ _ Pre ltac:(change(mapped(state_frame en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(state_frame u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal (@memory _ _) U).
assert(Slot:forall i,i<=232 ->gas_cell mid parent i=gas_cell s parent i).
{ intros i L;unfold gas_cell;apply Hi;
destruct Fr as(H & EndP & _);rewrite frame_slot_offset by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:suspended_operand_stack mid parent).
{ apply(suspended_stack_frame s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(parent_switch_index mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia) Placed (proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal (@globals _ _) U : globals u=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:gas_cell u child 160<>panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Mem;exact Flag. }
intros Before After Good Prefix.
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s last z parked (eq_sym End) _).
refine(creation_dispatch_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s parked s u last result parent prev child ew Um (proj1 Initial) (proj1(proj2 Initial))
Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_ & ->)|(Ze & _)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(state_frame x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal (@memory _ _) X).
assert(Ix:indexed_stack_state x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(indexed_stack_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:placed_frame_buffer x parent).
{ apply(buffer_fields_transfer mid x parent);[rewrite(f_equal (@globals _ _)X:globals x=globals(switch_parent mid parent prev));unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold gas_cell;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr (or_intror Above) Buf). }
assert(Rx:return_bank x parent prev).
{ apply(return_bank_frame s x parent prev);[|exact Bank].
intros i I;unfold gas_cell;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:gas_cell x parent 216=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal (@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal (@be _ _)X:be x=be mid);reflexivity. }
destruct(failed_arm_result_entry mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm (proj1 St) Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
refine(result_frozen s c y parked failed_message_result parent prev o bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Before After (or_introl eq_refl) Mc Fr Low Gap Bc Ic FC Tail Ok _).
refine(failed_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s mid x a c parked child parent prev Before After Jm (proj1 St) Mx Name Fr Low Gap Pm Ix Bx Zero View Roll Account _).
refine(frozen_high bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s mid x parked
(f_equal (@memaddrs _ _)X) (f_equal (@be _ _)X) _ _ (Prefix en mid Path Frame K Ch Pre Ms NoDep)).
- intros key InK;rewrite(f_equal (@globals _ _) X : globals x=globals(switch_parent mid parent prev)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX.
Qed.
End Qz2962.

Module Qz2963.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz2464 Qz21ea Qz293a Qz2466 Qz2467 Qz2463 Qz1979 Qz1a55 Qz1f41 Qz21af Qzd62 Qzdb Qz3 Qz1 Qz1a6f Qz2462 Qz48c Qz486 Qz44f Qz34d Qze5 Qzd8a Qz324 Qzd57 Qz17 Qz7e Qz50 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).

Import Qz293b Qz21eb Qzd6b Qz2016 Qz1f52 Qzf0b Qz2465.
Context (origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96).
Let Own:=fun v:state 64 F=>runtime_tables_owning v bs tx msg fence first (packet_allocations origin parked).
Local Lemma journal_region:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.

Theorem caught_frozen(s en z h last t:state 64 F) child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
state_frame en=state_frame s ->
evaluate(function_body guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
state_frame h=state_frame z ->has_word h(strlit "err")err ->
evaluate(create_exception_handler,h)=(None,last) ->state_frame t=state_frame last ->
Good s ->Own s ->Good t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(caught_before_restore s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(recovery_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(recovery_live head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(state_frame h));rewrite Caught;apply(mapped_preserved _ _ _ _ Run).
change(mapped(state_frame en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(sequence_normal_parts _ _ _ _ Handler)as(u & Restore & Tail).
destruct(handler_replay_path h u Mh Restore)as(e & w & E & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(mapped_preserved _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:active_child u child)by(unfold active_child;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:has_word u(strlit "err")err)by(unfold has_word;rewrite(frame_slot_sound _ failed_create_restore eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(recovery_frame u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:recovery_change u t child).
{ refine(conj(eq_trans(f_equal (@globals _ _)End)G0)(conj(eq_trans(f_equal (@memaddrs _ _)End)D)
(conj(eq_trans(f_equal (@be _ _)End)B)_))).
intros a A;rewrite(f_equal (@memory _ _)End:memory t=memory last);exact(Keep a A). }
refine(packet_recovery origin u t parked child bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96) Before After Fr Change _).
refine(proj1(packet_restore origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
Mh ltac:(lia) Ord Low journal_region Before After E W T Pass _
(packet_recovery origin s h parked child bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96) Before After Fr Fee Prior))).
intros b len A;exists(packet_allocations origin parked);split;[|exact A].
exact(proj1(recover_records head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs) _ O).
Qed.

Theorem deposit_frozen (s en mid:state 64 F)child message empty:
code s=guest_table ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
frame_record child ->active_child en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s creation_finish_prefix en ->has_word en(strlit "kind")(n2w 2) ->
has_word en(strlit "child")child ->has_word en(strlit "msg")message ->
evaluate(creation_finish_prefix,en)=(None,mid) ->
Good en ->Own en ->returned_deposit s en mid child message \/Good mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(gas_cell en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(failed_replay_path en mid child Me K Ch Fail Pre)as(e & w & E0 & W & T).
destruct(creation_replay head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_ & _ & _ & _ & Pass).
refine(proj1(packet_restore origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first (w2n packet+96)
Me ltac:(lia) Ord Low journal_region Before After E0 W T Pass _ La)).
intros b len I;exists(packet_allocations origin parked);auto. }
destruct(deposit_frames _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(caught_frozen en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qz2963.

Module Qz2964.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz24f5 Qz2469 Qz2754 Qz2756 Qz275d Qz245e Qz2014 Qz2468 Qz1a6b Qz245d Qz246c Qz24f2 Qz2304 Qzd62 Qzdb Qz46 Qzd8a Qz113c Qz11f8 Qz1ad0 Qz17 Qz1208 Qz47a Qzef9 Qz50 Qzf0b Qz5 Qz2cd Qz2d4 Qz1197.
Import Qz2893 Qz2894 Qz289f Qz28aa Qz2890 Qz2247 Qz162 Qze5 Qz488 Qz151 Qz4b.
Import Qz28ae.
Import Qz289d Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz294f Qz295d Qz294d Qz2925 Qz25cb Qz2016 Qz1f41 Qzd57 Qz1 Qz44f Qz47f Qz2467 Qz7e Qz34d.
Import Qz2961 Qz2962 Qz2963 Qz1979 Qz1a55 Qz2751 Qz25bd Qz2430 Qz2061.
Lemma rolled_back_frozen (start before s z head:S) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked r0:
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start before ->
readable_launcher bs tx msg fence first before ->
epilogue_protected before s ->preserves_reservations before s bs tx msg fence first ->
mapped s ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
return_bank s parent prev ->
parked_return_entry bs pl rows n bo arr tx log buf msg fence first s ->
return_parent before s child rec parent prev (n2w 2) message rest ->
evaluate(Qz34d.finish_body,s)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
~normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
tail_separated s ((parent,prev)::rest) bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
List.In(parked,r0)rest ->
packet_live s z parked bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96).
Proof.
intros (Sep & Bank & _) Ready Protection Pass M Gs Ls Fit Low Addr Room Parked Return Run Flow Fail Before After Tail I.
pose proof Return as(Chain & _ & _ & Fr & Lo & _ & _ & _ & _ & A & _).
destruct(epilogue_chain start before s child rec _ Bank Chain Lo Protection)as(Cs & Geo).
refine(failed_creation_frozen before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked M Room Parked Return Flow _ Fail Before After _).
- exact(metered_switch head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
- intros en mid Path Frame K Ch Pre Ms No.
pose proof(parked_owner start before s child rec parent prev (n2w 2) message rest bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
Sep Ready Return Protection Pass parked r0 (or_intror I))as Own.
destruct Parked as(_ & e & r & p & pr & tag & m & (_ & _ & (ew & Empty) & _) & _).
assert(Me:mapped en)by(change(mapped(state_frame en));now rewrite Frame).
assert(Ae:active_child en child)by(change(active_child(state_frame en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
destruct(deposit_frozen head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parked
s en mid child message ew (proj1 M) Me
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s en Frame Ls)
Fit Before After Low Addr Fr Ae Ee Path K Ch Ms Pre
(frozen_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) Before After s s en parked Frame (Tail parked r0(or_intror I)))
(preserve_reservations_frame s en bs tx msg fence first Frame _ Own))as[Bad|Ok];[contradiction|exact Ok].
Qed.
End Qz2964.

Module Qz2965.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import HostMemory.
Import asm.
Import extra.
Import Qz21e4 Qz25bd Qz274c Qz2313 Qz2532 Qz276a Qz276b Qz1979 Qz1a55 Qz2430 Qz1a6b Qz3 Qz436 Qz1c5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz276c Qz28b3 Qz28b4 Qz28b5 Qz2830 Qz2216 Qz250 Qz1c6 Qzf Qz4b Qz162.
Import Qz289d Qz1a59.
Import Qz1c41 Qz1c99 Qz2948.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz294c Qz293e Qz2950 Qz2cd Qz2e3 Qz2061 Qz1f52 Qz31c Qz150 Qzd8a Qz46.
Import Qz2960 Qz2964 Qz2469.
Theorem finish_tail input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start pre ->
readable_launcher bs tx msg fence first pre ->
w2n msg+176<=scratchStart ->
packet_full_head start post ->
evaluate(frame_iteration,dec_clock pre)=(None,post) ->enters_loop frame_guard post=true ->
cleanup_step(dec_clock pre)post j ->
forall e c older,current_chain post e c older ->
tail_separated post older bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
refine(cleanup_tail start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank (proj1 Sep) Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
left.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(path_clock_bound _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(cleanup_tail_live start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
pre mid ep en child rec parent prev kind message rest (path_mapped _ _ _ _ Mp Site)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)
Gen (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same Return)as Tail.
intros parked r I.
destruct(classic(kind=n2w 2))as[Is|Other].
{ subst kind.
destruct(classic(normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en z child rec parent prev message result))as[Normal|Fail].
2:{ exact(rolled_back_frozen start pre en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest parked r Boundary Ready Protection Pass M Gen Le Fit Low Addr Room Entry Return Run Flow Fail
Before After Tail I). }
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
refine(normal_selection_frozen input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass
(proj1 Ready child (proj1(proj1 Return))) _ Entry Return Normal Room Pl Bo Flow Gen Le
(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Return as(Chain & Link & _).
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
refine(message_finish_frozen bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
start head pre en z child rec parent prev kind message rest result cell dir floor packet stop parked
Boundary Return Protection Before After M Gen _ Other Pl Bo Run Flow
(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Entry as(J & e & r1 & p & pr & tag & m & Stack & Link & Fields).
pose proof Return as(_ & _ & _ & _ & _ & _ & _ & _ & _ & A & R & EnLink).
pose proof Stack as(Ev & Cur & _);unfold active_child in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite R in Cur;injection Cur as <-.
pose proof Link as(_ & _ & P16 & _);rewrite (proj1(proj2(proj2 EnLink))) in P16;injection P16 as <-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))].
Qed.
End Qz2965.

Module Qz2966.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import HostMemory.
Import asm.
Import extra.
Import Qz21e4 Qz25bd Qz274c Qz2313 Qz2532 Qz276a Qz276b Qz1979 Qz1a55 Qz2430 Qz1a6b Qz3 Qz436 Qz1c5 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Import Qz276c Qz28b3 Qz28b4 Qz28b5 Qz2830 Qz2216 Qz250 Qz1c6 Qzf Qz4b Qz162.
Import Qz289d Qz1a59.
Import Qz1c41 Qz1c99 Qz2948.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem finish_reservation input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G pre ->Live pre ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) start pre ->
readable_launcher bs tx msg fence first pre ->
w2n msg+176<=scratchStart ->
packet_full_head start post ->
evaluate(frame_iteration,dec_clock pre)=(None,post) ->enters_loop frame_guard post=true ->
cleanup_step(dec_clock pre)post j ->reserved_full_head start post bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(finish_credit_ready input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep & Bank & Joint).
refine(cleanup_reservation start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j
Mp Gp Lp Fit Small Before After Low Addr Bank (proj1 Sep) Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
destruct(finish_credit_entry bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop
child rec parent prev kind message rest Mp (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre (dec_clock pre) eq_refl Gp) Lp Fit Before After Low Addr Pl Bo Sep Bank Joint
(fun r p E=>proj1(proj1(proj2(proj2 Ready)) r p E)) Site X Epi Same Test Return)
as(Room & Entry & Pass & Le).
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address (w2n packet+96) mid ep (path_mapped _ _ _ _ Mp Site)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre mid X Lp)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
split;[exact Pass|].
pose proof(proj1(proj1(proj1(proj1 Entry))))as(h & _ & _ & _ & H & _ & Limit & _).
exists h.
refine(selected_finish_origin input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind
D Map Base Sys (reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))
Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return
M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H Limit).
intros Eq;subst kind;destruct Return as(Chain & Link & _).
split;[exact(proj1 Ready child (proj1 Chain))|].
apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qz2966.

Module Qz2967.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b68 Qz1f55 Qz13d2 Qz13cd Qz150 Qz2e3 Qzd8a Qz113c Qz90 Qz843 Qz5 Qz2cd Qz2db.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

(* A launch adds at most one saved buffer. Its upper limit is the
   cursor stored before frame_open, even if the child grows memory. *)
Definition saved_buffer (s:S) parent (mark:word 64):Prop:=
scratchStart<=w2n(load_table(memory s)parent 24) /\
w2n(load_table(memory s)parent 32)<=w2n(load_table(memory s)parent 40) /\
w2n(load_table(memory s)parent 24)+w2n(load_table(memory s)parent 40)<=w2n mark.

Lemma launch_buffer_bank (start s y:S) parent prev tail ev rec:
banked_buffer_head start s ->banked_launch_head start y ->
current_chain s parent prev tail ->observed_equal s y parent prev ->
active_child y ev ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->
placed_frame_buffer y ev ->
(forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->
FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->
(ev=parent /\rec=prev /\w2n old<=w2n top) \/
(exists kind msg,kind<>n2w 0 /\frame_link y rec parent prev kind msg /\
let mark:=load_table(memory y)rec 56 in
w2n old<=w2n mark<=w2n top /\saved_buffer y parent mark)) ->
banked_buffer_head start y.
Proof.
intros (c & r & frames & root & stack & ((Ec & Rc & _) & _) & N & Sp & _ & _ & _ & old & Old & Buff)
(p & b & others & root1 & stack1 & S1 & N1 & Sp1 & L1 & PB1)
(E & R & Chain) Obs A Cur Pl Route.
unfold active_child in Ec,A;rewrite E in Ec;injection Ec as <-;rewrite R in Rc;injection Rc as <-.
pose proof(proj1 S1)as(Ep & Rp & _);unfold active_child in Ep;rewrite A in Ep;injection Ep as <-;rewrite Cur in Rp;injection Rp as <-.
pose proof(chain_determined _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(nested_link_cells _ _ _ _ _ N)as(Links & _).
pose proof(transport_spill_links s y parent prev _ _ Chain Links Obs)as Sy.
exists ev,rec,others,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1(conj Pl _)))))).
destruct Pl as(top & Top & _);exists top;split;[exact Top|].
destruct(Route old top Old Top)as[(-> & -> & Mono)|(kind & msg & NZ & Link & (Lo & Hi) & Base & Len & Room)].
- pose proof(chain_determined _ _ _ _ Sp1 _ Sy)as Same;rewrite Same.
exact(parked_buffers_observed s y root stack parent prev tail old top N Obs Mono Buff).
- pose proof(spill_child y ev rec parent prev kind msg _ NZ Link Sy)as Pushed.
pose proof(chain_determined _ _ _ _ Sp1 _ Pushed)as Same;rewrite Same.
pose proof(parked_buffers_observed s y root stack parent prev tail old (load_table(memory y)rec 56) N Obs Lo Buff)as Prior.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;repeat split;assumption.
Qed.
End Qz2967.

Module Qz2968.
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
Import Qz238a Qz2c8 Qzd95 Qzdb Qz1c2a Qz95d Qz1 Qz253 Qz1853 Qze5 Qzdf3 Qz2389 Qz3e Qz191 Qz7e Qz50 Qz51 Qz19b Qz5 Qz96d Qz342.
Open Scope N_scope.

Definition after_child_frame:=match after_child_scratch with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma capture_child_frame:after_child_scratch=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]after_child_frame.
Proof. reflexivity. Qed.

Theorem frame_mem_binding_slots {F}(s t:state 64 F) ev empty keys:
prefix_target child_msg_mark keys (snd depth_parts)=Some child_msg_site ->
(forall key,List.In key keys ->framed key clear_at_call=true /\ key<>strlit "msg" /\ key<>strlit "empty") ->
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s child_msg_site v /\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots keys s v /\globals v=globals s /\
gas_cell v ev 216=panSem.Word(n2w 0) /\
(forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->has_word v(strlit "child_mem_mark")fp) /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(cleared_generic_slots s t ev empty keys Keys C E Empty Run)as(u & z & At & Tail & Slots & Outer & G & Zero & Foot).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ At Tail)as(v & last & Path & Here & Args & Bind).
destruct(before_mark_state _ _ _ _ _ Path) as(w & Prefix & Data).
assert(Cu:code u=guest_table)by(rewrite(reached_code _ _ _ _ At);exact C).
pose proof(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Exit).
rewrite Tail in Back;injection Back as <-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold gas_cell;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp fp Sp Fp.
rewrite capture_child_scratch in Path.
destruct(caller_path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(arg & _ & Next).
destruct(path_binding_result child_msg_mark _ _ _ (strlit "child_mark") One (strlit "scratch_mark") [] after_child_scratch eq_refl Next)as(pc & ls & rt & val & mid & (vs & A & L & _) & B & Rest).
injection A as <-.
set(st:=set_var(strlit "call_data")arg u)in *.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))
by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hsp:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))
by(unfold st;cbn[set_var set_locals globals];now rewrite G).
pose proof(mark_binding_return _ _ _ _ _ _ _ _ _ Fn Hsp L B)as Go.
rewrite capture_child_frame in Rest.
destruct(path_binding_result child_msg_mark _ _ _ (strlit "child_mem_mark") One (strlit "frame_mem_mark") [] after_child_frame eq_refl Rest)
as(pc2 & ls2 & rt2 & val2 & mid2 & (vs2 & A2 & L2 & _) & B2 & Rest2).
injection A2 as <-.
set(st2:=set_var(strlit "child_mark")val(set_locals(locals st)mid))in *.
assert(Fn2:FLOOKUP(code st2)(strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))
by(unfold st2;cbn[set_var set_locals code];rewrite(proj1(proj2 Go));unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st2)(strlit "frame_mem_ptr")=Some(ValWord fp))
by(unfold st2;cbn[set_var set_locals globals];rewrite(proj1 Go);unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(mark_binding_return _ _ _ _ _ _ _ _ _ Fn2 Hs L2 B2)as(_ & _ & ->).
assert(Test:spine_keeps(strlit "child_mem_mark")child_msg_mark after_child_frame=true)by(vm_compute;reflexivity).
unfold has_word;rewrite(caller_path_keeps _ _ _ _ _ _ Rest2 Test);apply lk_same.
Qed.
End Qz2968.

Module Qz2969.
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
Import Qz2968 Qz21bc Qzdf4 Qzdf2 Qzdf0 Qzdb Qz2b0 Qzf59 Qz1 Qz46 Qzdf3 Qzf56 Qz191 Qz4d0 Qz63 Qz259 Qz2e4 Qzf54 Qzecc Qz7e Qz50 Qz19b Qz5 Qz96d Qz1c8 Qz249 Qzdf1 Qz64.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.

Definition frame_mem_keys:=strlit "out_start"::strlit "caller"::strlit "to"::child_argument_keys.
Theorem frame_mem_binding {F}(s t:state 64 F) ev empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s Qzdf3.child_msg_site v /\
evaluate(Qzdf3.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots frame_mem_keys s v /\globals v=globals s /\
gas_cell v ev 216=panSem.Word(n2w 0) /\
(forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->has_word v(strlit "child_mem_mark")fp) /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply frame_mem_binding_slots;[reflexivity|].
intros key [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate ||reflexivity.
Qed.

Theorem frame_mem_launch {F}(s t:state 64 F) ev rec tail empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->separated_records ev rec tail ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached begin_generic s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
has_word site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 152=gas_cell s ev 168 /\gas_cell site m 160=gas_cell s ev 176 /\
gas_cell site ev 216=panSem.Word(n2w 0) /\has_word site(strlit "child_mem_mark")fp /\
same_slots [strlit "out_start";strlit "out_size"] s site /\
gas_cell site ev 32=gas_cell s ev 32 /\
state_frame t=state_frame last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(quiet_generic_arguments s ->quiet_transfer site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(frame_mem_binding s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Zero & Mark & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qzdf3.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body) as Shape.
destruct(rv) as[[m]| |];try discriminate Shape.
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body) as Launch.
assert(Cv:code v=guest_table) by(rewrite(reached_code _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(child_entry_arguments(dec_clock v) vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(child_message_inherits_access (set_locals ls(dec_clock v)) endc ev fp sp gas bank (ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia) Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(child_message_globals (set_locals ls(dec_clock v)) endc fp sp (ValWord m) Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).
assert(Old:forall off,off=168 \/off=176 ->gas_cell v ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply Frame;intros i In Eq;apply Qz64.offset_equal in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(constructed_child_message_footprint (set_locals ls(dec_clock v)) endc fp sp gas bank (ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(reached_domain _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].
split;[exact(eq_trans A (Old 168 (or_introl eq_refl)))|split;[exact(eq_trans B (Old 176 (or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(gas_cell endc ev 216=panSem.Word(n2w 0));unfold gas_cell;rewrite Far by lia;exact Zero|].
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply (Mark sp);now rewrite <-G|].
split.
{ intros key [<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold frame_mem_keys,child_argument_keys;cbn;auto 10. }
split.
{ change(gas_cell endc ev 32=gas_cell s ev 32);unfold gas_cell;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(generic_child_addresses v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);
unfold has_word;rewrite Slots by (unfold frame_mem_keys;cbn;auto);assumption. }
intro Q;change(quiet_transfer endc m);eapply constructed_generic_quiet;[exact Cv|exact(quiet_arguments_at_binding s v Q (fun k I=>Slots k (or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a [LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite frame_slot_offset in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qz2969.

Module Qz296a.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qza8 Qz198 Qzee0 Qz2b9 Qz3 Qz1 Qz9b0 Qze5 Qz7f Qz7 Qz191 MessageFields Qz259 Qz353 Qz19d Qzf5b Qz7e Qz50 Qz51 Qz5 Qz49 Qz25a Qz8c Qz131.
Open Scope N_scope.

Lemma frame_mem_launch_exit {F} root(start s t:state 64 F)m ret :
code s=guest_table ->has_word s(strlit "cm")m ->reached root start launch_tail s ->
evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists entry pushed value,reached root start(function_body guestFn_start_child)entry /\
evaluate(function_body guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\
state_frame t=state_frame pushed /\state_frame entry=state_frame s /\has_word entry(strlit "cm")m /\has_word entry(strlit "kind")(n2w 1) /\
scalar_locals entry resume_args /\same_slots [strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"] s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t)) in E.
destruct(call_then_return _ _ _ _ _ _ E) as(vs & p & ls & rt & rv & z & A & L & Body & Exit).
rewrite evaluate_eqn in Exit;cbn [evaluate_body eval]in Exit;injection Exit as _ <-.
assert(Tick:clock s<>0).
{ destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (discard "start_child" launch_args) eq_refl) E) as(mid & Call & _).
intro Z;rewrite evaluate_eqn in Call;cbn [discard evaluate_body] in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:Qz7e.entry_call s (strlit "start_child")launch_args p ls rt) by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(start_scalar_inputs s vs p ls rt C L) as Keys.
cbn [launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval] in A.
change(eval s (Var Local(strlit "cm"))) with (FLOOKUP(locals s)(strlit "cm")) in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k) eqn:? in A;[|discriminate A] end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(start_program,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
injection A as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key [<-|[<-|[<-|[<-|[]]]]];symmetry;assumption.
Qed.

Local Opaque evaluate.
Theorem frame_mem_open_caller {F} root(start s t:state 64 F) msg ret:
reached root start(function_body guestFn_start_child)s ->has_word s(strlit "cm")msg ->
has_word s(strlit "kind")(n2w 1) ->scalar_locals s resume_args ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start open_target u /\evaluate(open_target,u)=(Some(panSem.Return ret),last) /\
memory_globals u=memory_globals s /\memory_globals t=memory_globals last /\
has_word u(strlit "cm")msg /\has_word u(strlit "kind")(n2w 1) /\scalar_locals u(strlit "csnap"::resume_args) /\same_slots [strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"] s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & [= <-] & Body & ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in *.
assert(Mu:has_word u(strlit "cm")msg /\has_word u(strlit "kind")(n2w 1))
by(unfold u,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(child_prelude,u)=(None,u)).
{ rewrite evaluate_eqn;cbn [child_prelude function_body guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(seq_return_after child_prelude _ u last ret (fun a b x Bad=>falls_through_sound child_prelude eq_refl a b _ Bad) Body)
as(z & First & Guard);rewrite P in First;injection First as <-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(raise_guard_passed g q _ _ _ eq_refl Guard)as Pass end.
destruct(after_raise_guard _ _ _ _ _ _ _ Guard)as(_ & Tail).
rewrite evaluate_eqn in Tail;cbn [evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
split.
2:{ intros key [<-|[<-|[<-|[<-|[]]]]];unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
intros key [<-|In].
+ exists(n2w 0);unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(Scalars key In)as(w & Val);exists w;unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn [resume_args List.map List.In]in In;intuition discriminate|exact Val].
Qed.

Theorem frame_mem_open_resume {F} root(start s t:state 64 F) m ret:
code start=guest_table ->has_word s(strlit "cm")m ->reached root start Qz259.launch_tail s ->
evaluate(Qz259.launch_tail,s)=(Some(panSem.Return ret),t) ->
exists en opened frame ready endcall rv,reached root start(function_body guestFn_frame_open)en /\has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 1) /\memory_globals en=memory_globals s /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start after_open ready /\state_frame ready=state_frame opened /\scalar_locals ready(strlit "csnap"::resume_args) /\
evaluate(after_open,ready)=(Some(panSem.Return rv),endcall) /\memory_globals t=memory_globals endcall /\same_slots [strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"] s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(path_code _ _ C0 _ _ Site)as C;destruct(frame_mem_launch_exit root start s t m ret C Cm0 Site Exec)as(st & pushed & rv & Reach & Child & End & EntryFrame & Mc & Kind & Keys & Slots).
destruct(frame_mem_open_caller root start st pushed m rv Reach Mc Kind Keys Child)as(caller & endcall & At & Run & Data & Exit & Cm & K & Scalars & Kept).
assert(Cc:code caller=guest_table)by(exact(path_code _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" open_arguments)after_open,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" open_arguments)after_open)caller)in At.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & value & opened & Args & Look & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn [discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:Qz7e.entry_call caller(strlit "frame_open")open_arguments p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn [open_arguments extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Cc,frame_open_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in * end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in * end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(memory_globals caller=memory_globals s);exact(eq_trans Data(f_equal (@memory_globals _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans (f_equal (@memory_globals _)End) Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.

Local Opaque evaluate guest_table.

(* resume_record_frame with the saved marks at +48/+56 and the untouched link cells. *)
End Qz296a.

Module Qz296b.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qza8 Qz198 Qzee0 Qz2b9 Qz3 Qz1 Qz9b0 Qze5 Qz7f Qz7 Qz191 MessageFields Qz259 Qz353 Qz19d Qzf5b Qz7e Qz50 Qz51 Qz5 Qz49 Qz25a Qz8c Qz131.
Open Scope N_scope.

Import Qz354 Qz355 Qz44b Qz449 Qz1d Qz13d2 Qz13cd Qzdb.

Lemma tail_launch_record {F}(start site ready entry final t:state 64 F) child rec:
code start=guest_table ->reached Qz1d.entry_call start Qz259.launch_tail site ->
clock t<=clock site ->same_slots [strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"] site ready ->
(forall m,has_word ready(strlit "child_mark")m ->gas_cell entry rec 48=panSem.Word m) ->
(forall m,has_word ready(strlit "child_mem_mark")m ->gas_cell entry rec 56=panSem.Word m) ->
w2n rec+104<=w2n child ->observed_equal entry final child rec ->memory t=memory final ->
launched_record start t rec.
Proof.
intros M R Time Slots Saved SavedFp Gap Watch End.
assert(Site:reached Qz1d.entry_call start(discard "start_child" launch_args)site)
by(eapply reached_child;[exact R|apply seq_left_run]).
destruct(reached_start_phase start _ _ M Site)as(mode & Checked & Seen).
change(admissible mode(strlit "start_child")launch_args=true)in Checked.
destruct(launch_arguments _ _ Checked)as(-> & _).
destruct Seen as(old & sp & fp & _ & _ & _ & _ & W & V).
exists sp,fp;split.
- unfold gas_cell;rewrite End,Watch by(exact(band_observes_link child rec rec 48 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
apply Saved;unfold has_word;rewrite Slots by(now left);exact W.
- split.
+ unfold gas_cell;rewrite End,Watch by(exact(band_observes_link child rec rec 56 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
apply SavedFp;unfold has_word;rewrite Slots by(now right;left);exact V.
+ exists (discard "start_child" launch_args),site,launch_args.
exact(conj Site(conj (conj eq_refl eq_refl)(conj Time(conj W V)))).
Qed.
End Qz296b.

Module Qz296c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1b12 Qz284d Qzdb Qz3 Qz1 Qz150 Qz46 Qz2b2 Qze5 Qz1b09 Qzd8a Qz1b1a Qz2f0 Qz17 Qz1c46 Qz1b00 Qz1b8e Qz7e Qz40a Qzeed Qzeba Qz5 Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition launch_packet_seed (s:S) child rec :=
full_packet s child rec /\packet_placement s child rec /\
(forall a,owned_packet_cell s child a ->
a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n child)).

Theorem launch_open_packet input ctxt s0 k (op opened entry:S) parent kind msg child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_frame_open)op ->
mapped op ->guest_arenas op ->empty_word op ->active_child op parent ->continuation_word op ->
has_word op(strlit "kind")kind ->has_word op(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
mapped entry ->globals entry=globals opened ->(forall a,~resume_record_cells rec a ->memory entry a=memory opened a) ->
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->w2n rec+104<=w2n child ->launch_packet_seed entry child rec.
Proof.
intros D start Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap.
pose proof(open_preserves_arenas op opened _ Mo Arena Open Logic.I)as After.
pose proof(mapped_preserved _ _ _ _ Open Mo)as Mz.
pose proof(global_word_after _ _ _ _ (strlit "evm_empty") Empty Open)as Em.
rewrite G in R.
destruct(installed_full_packet input ctxt s0 k op opened kind msg(ValWord child) D Reach Kind Msg Open After Em)
as(c & r & [= <-] & Cr & _ & Full).
rewrite R in Cr;injection Cr as <-.
destruct(frame_open_where input ctxt s0 k op opened kind msg(ValWord child) D Reach Kind Msg Open After Em)
as(c & r & [= <-] & Cr & Where).
rewrite R in Cr;injection Cr as <-.
destruct(frame_open_placement op opened parent kind msg(ValWord child) Mo Empty Act Cur Kind Msg Open)
as(c & r & l & [= <-] & Cr & Slot & Pl).
rewrite R in Cr;injection Cr as <-.
destruct Fr as(_ & Top & _).
specialize(Full ltac:(lia)).
change scratchEnd with 2965299200 in Top.
assert(Above:forall a,w2n rec+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i & I & ->);rewrite frame_slot_offset in A by(pose proof(w2n_lt child);lia);lia. }
assert(Fields:forall i,i<=232 ->gas_cell entry child i=gas_cell opened child i).
{ intros i I;apply Above;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Same:forall a,owned_packet_cell opened child a ->memory entry a=memory opened a).
{ intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[apply Fields;lia|apply Fields;lia|now apply Above]. }
split.
- apply(full_packet_frame opened entry child rec Full(mapped_addrs opened entry Mz Men));[intros low L;unfold allocated_through;rewrite G;exact L|exact Same].
- split.
+ exists l;split;[|rewrite Fields by lia;exact Slot].
intros b cap B C;rewrite Fields in B,C by lia;exact(Pl b cap B C).
+ intros a A;exact(Where a(owned_cell_transfer opened entry child rec a Full Same A)).
Qed.
End Qz296c.

Module Qz296d.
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
Import alignment.
Import SourceSemantics Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qz296c Qz21b6 Qz21b8 Qz243e Qz243d Qz21ba Qz21b7 Qzdb Qz3 Qz2f5 Qz1 Qz352 Qz150 Qz46 Qz2b2 Qze5 Qz1c4c Qz13af Qzd8a Qz2f0 Qz17 Qz1b00 Qz2ff Qz60f Qz1b33 Qz2ee Qzecc Qz7e Qz50 Qzeed Qz5 Qz1d Qz1c4b Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* Publication can carry the initial log capacity, including on the
   quiet route where the transfer code is skipped. *)
Theorem opened_packet_fresh input ctxt s0 k lower (op opened entry final:S) parent kind msg fp sp child cr out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_frame_open)op ->
mapped op ->guest_arenas op ->active_child op parent ->continuation_word op ->
has_word op(strlit "kind")kind ->has_word op(strlit "msg")msg ->
FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(function_body guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
reached Qz1d.entry_call start(function_body guestFn_frame_start)entry ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->w2n cr+104<=w2n child ->scratchStart<=w2n cr ->
gas_cell entry child 112=panSem.Word msg ->(quiet_transfer entry msg \/readable_start_mode entry child cr msg) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock final ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
launch_packet_seed entry child cr ->~packet_loss_shape final.
Proof.
intros D start Mtop Reach Mo Arena Act Cur K M Fp Sp Open Gentry Keep Re Ev' Cur' Fr Gap Bottom Ptr Mode U P Time Body (Pkc & _ & Wc).
pose proof(path_mapped _ _ _ _ Mtop Re)as Men.
assert(Emp:empty_word entry)by exact(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Re (or_introl eq_refl)).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Room:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply frame_slot_offset;lia).
assert(ScrE:forall a,owned_packet_cell entry child a ->scratchStart<=w2n a)
by(intros a A;destruct(Wc a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,owned_packet_cell entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)
by(intros a A;destruct(Wc a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).

destruct Mode as[Quiet|Mode].
{ destruct Arena as(hp & f & sp0 & (_ & Fe & Se) & _ & _ & Low & Fit & Top & _).
rewrite Fp in Fe;injection Fe as <-;rewrite Sp in Se;injection Se as <-.
destruct(opened_child_handle_layout op opened parent kind msg fp sp (ValWord child) Mo Act Cur K M Fp Sp Low Fit Top Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite <-Gentry,Cur' in Cur3;injection Cur3 as <-.
refine(quiet_start_no_loss input ctxt s0 k entry final child cr out (cr+n2w 103)%w msg
D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE Ptr Quiet Body _ _).
- apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo).
intros cell Later;apply Keep;intros(off & Offs & ->).
rewrite !frame_slot_offset in Later by lia;lia.
- rewrite frame_slot_offset by lia;lia. }
assert(MoveC:forall en,reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
forall a,owned_packet_cell entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->transfer_call_frame en a).
{ intros en R Eq a Own.
apply(readable_paid_prologue_word input ctxt s0 k lower entry en cr child msg D U P Re
ltac:(rewrite Body;exact Time) Ev' Fr Ptr Bottom Mode R Eq).
destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
pose proof(proj2(proj2 Mode))as Frc.
assert(Starter:starter_log final child).
{ refine(frame_start_starter input ctxt s0 k entry final child cr out (cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body Frc _).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(frame_start_keeps_packet input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body)as(_ & Ocf & _).
assert(ActF:active_child final child).
{ unfold active_child;rewrite<-Ev';exact(run_keeps_key _ _ (proj1 active_writer_table)(function_body guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity) _ _ Body). }
exact(starter_no_loss final child ActF Starter (fun a A=>ScrE a(Ocf a A))).
Qed.
End Qz296d.

Module Qz296e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzdb Qz2f5 Qz352 Qze5 Qz7f Qz1b80 Qz1b8a Qz45b Qz45f Qz1b89 Qz4b3 Qz16ba Qz1c9d Qz2ee Qz4e0 Qzecc Qz19d Qz7e Qz461 Qz51 Qz466 Qz1a3 Qz5 Qz1d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition startup_field ev a:=precompile_observed_cell ev a \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Theorem dispatch_field input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial) prologue_dispatch mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->startup_field ev a ->
evaluate(prologue_dispatch,mid)=(r,last) ->launch_flow r ->
memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,memory_globals t=memory_globals s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:preserves_phrase prologue_dispatch mid P prologue_dispatch).
{ refine(invariant_check_sound _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(read_only_sound _ index_allow_sound p Q s t rr (path_code _ _ C _ _ At) E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=path_code _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+ destruct Enter as(vs & _ & L & _);rewrite Cs in L;apply(Same s t);[|exact H].
exact(index_allow_sound _ Read _ _ _ _ L (set_locals ls(dec_clock s)) t rr Cs Body).
+ apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP guest_table(strlit "run_precompile")=Some([(strlit "idx",One)],(precompile_dispatch,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:Qz7e.entry_call s(strlit "run_precompile")args precompile_dispatch ls rt)by(exists vs;auto).
split.
* pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Cs Enter (eq_refl:leaves_active(strlit "run_precompile")=true))as B.
rewrite(run_keeps_key _ _ (proj1 active_writer_table) (_,set_locals ls(dec_clock s)) Cs B rr t Body);exact(proj1 H).
* transitivity(memory s a);[|exact(proj2 H)].
destruct Outside as[Out|[->| ->]].
-- exact(initialized_dispatch_keeps_observed_cell input ctxt initial k p s args ls rt ev a rr t D
(reached_trans _ _ _ _ _ _ Site At) Here Enter (proj1 H) Record Floor Out (modexp_division_frame a Floor) Body Good).
-- exact(initialized_dispatch_keeps_handles input ctxt initial k p s args ls rt ev 88 rr t D
(reached_trans _ _ _ _ _ _ Site At) Here Enter (proj1 H) Record (or_introl eq_refl) Body Good).
-- exact(initialized_dispatch_keeps_handles input ctxt initial k p s args ls rt ev 136 rr t D
(reached_trans _ _ _ _ _ _ Site At) Here Enter (proj1 H) Record (or_intror eq_refl) Body Good). }
exact(proj2(Keep mid r last (reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.

Theorem quiet_field input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1d.entry_call (set_clock k initial) prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->startup_field ev a ->
gas_cell en ev 112=panSem.Word msg ->quiet_transfer en msg ->
evaluate(prologue,en)=(r,t) ->finish_or_error r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=guest_table)by(change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(path_code _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(quiet_prologue_dispatch en t ev msg r C Active Ptr Quiet Good Run)as[(_ & Same)|(mid & last & Prefix & Msg & Same & Dispatch & End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(prologue_domains en t ev msg r Active Ptr Run Good)as(Domain & _).
pose proof(prologue_loads_message en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en (Seq prologue_prefix prologue_dispatch)(prologue_entry en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached Qz1d.entry_call(set_clock k initial)prologue_dispatch mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(dispatch_field input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.
End Qz296e.

Module Qz296f.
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
Import Qz1b06 Qz296e Qzdb Qz3 Qz2f5 Qz2a5 Qz2df Qz2da Qz2d9 Qz352 Qz46 Qz2b2 Qze5 Qz1b09 Qzd8a Qz1b1a Qz2f0 Qz45b Qz17 Qz1b00 Qz2ff Qz1b65 Qz1b6d Qz2ee Qz1b8e Qz1b13 Qzecc Qz19d Qz7e Qz50 Qz51 Qz40a Qz1a3 Qz5 Qz1d Qz1b1b Qz1b24 Qz2ed Qzed0 Qz162.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.

(* frame_start keeps the active frame's full packet and its operand bank fields. *)

Lemma quiet_prologue_packet input ctxt s0 k p z rr ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start prologue p ->
active_child p ev ->frame_record ev ->full_packet p ev rec ->
(forall a,owned_packet_cell p ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
gas_cell p ev 112=panSem.Word msg ->quiet_transfer p msg ->
evaluate(prologue,p)=(rr,z) ->finish_or_error rr ->prologue_packet_q p ev rec z.
Proof.
intros D start M Root Act Fr Pk Scr Out Ptr Quiet Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply(q_step p p z ev rec (conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))) Mp(mapped_preserved _ _ _ _ Run Mp)).
- intros low Init.
refine(prologue_writer_inv p z (fun u=>allocated_through low(globals u)) 0 rr (proj1 Mp) Run Flow (N.le_0_l _) _ Init _).
+ intros u t E;rewrite(f_equal snd E:globals t=globals u);auto.
+ intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ L.
exact(prologue_writer_heap_floor u t f args body ls rt r low (path_code _ _ (proj1 Mp) _ _ At)(mutates_names f Wr)Enter L Ex Fl).
- intros a A.
refine(quiet_field input ctxt s0 k p ev msg a rr z D Root Act Fr _ _ Ptr Quiet Run Flow).
+ destruct A as[O|[->| ->]];[exact(Scr a O)|rewrite Off by lia;lia|rewrite Off by lia;lia].
+ destruct A as[O|[->| ->]].
* destruct(Out a O)as[H|[H|H]];[right;now left|right;now right|left;now left].
* left;right;exists 8;split;[right;left;reflexivity|reflexivity].
* left;right;exists 232;split;[right;right;right;reflexivity|reflexivity].
Qed.
Theorem quiet_start_keeps_packet input ctxt s0 k s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
(forall a,owned_packet_cell s ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
full_packet t ev rec /\(forall a,owned_packet_cell t ev a ->owned_packet_cell s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(frame_start_bound_result _ _ _ (proj1 Ms) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:memory_globals en=memory_globals s)by(unfold memory_globals;rewrite Mem,Glo;reflexivity).
destruct(q_transfer s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen & Oen & _ & _ & _).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\finish_or_error rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,handler_outside ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_frame_keys st u ev rec err rv [strlit "heap_ptr"] heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+ rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Hb & Kb).
destruct(startup_tail_writes _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,handler_outside ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(mapped_preserved _ _ _ _ B Men)as Mz.
pose proof(mapped_preserved _ _ _ _ Run Ms)as Mt.
destruct(quiet_prologue_packet input ctxt s0 k en z rr ev rec msg D M Ren ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
ltac:(change(gas_cell(state_frame en)ev 112=panSem.Word msg);rewrite Entry;exact Ptr) ltac:(change(quiet_transfer(state_frame en)msg);rewrite Entry;exact Quiet) B Flow)as(Pz & Oz & K8 & K232 & K88).
assert(Hpz:exists hp,heap_ptr_at z hp)
by(destruct Pz as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp & H & _);exists hp;exact H).
destruct Hpz as(hp & Hpz).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->handler_outside ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia
|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,owned_packet_cell z ev a ->memory t a=memory z a)
by(intros a A;exact(Kt a(cell_handler_outside z ev rec hp a(full_pair z ev rec Pz)Fr Hpz Rlow A))).
split;[|split;[|split;[|split]]].
- apply(full_packet_frame z t ev rec Pz(mapped_addrs z t Mz Mt));[|exact Keep].
intros low(h & H & L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(owned_cell_transfer z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
Qed.
End Qz296f.

Module Qz2970.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz440 Qz296c Qz296f Qz243e Qz243d Qzdb Qz3 Qz2f4 Qz46 Qz2b2 Qze5 Qz1c4c Qz1b09 Qzd8a Qz444 Qz17 Qz942 Qz1b00 Qz60f Qzecc Qz7e Qz5 Qzee9 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example child_start_cap_k:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem started_packet input ctxt s0 k lower s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
gas_cell s ev 112=panSem.Word msg ->(quiet_transfer s msg \/readable_start_mode s ev rec msg) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
launch_packet_seed s ev rec ->launch_packet_seed t ev rec.
Proof.
intros D start M Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run (Pk & (l & Pl & Slot) & Where).
assert(Range:forall a,owned_packet_cell s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->w2n rec<=w2n a).
{ pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
intros a A;destruct A as[O|[->| ->]].
- destruct(Where a O)as[->|[->|(Lo & _)]];[| |lia];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Scr:forall a,owned_packet_cell s ev a ->scratchStart<=w2n a)
by(intros a A;exact(N.le_trans _ _ _ Rlow(Range a(or_introl A)))).
assert(Out:forall a,owned_packet_cell s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a).
{ intros a A;destruct(Where a A)as[L|[L|(_ & L)]];auto. }
assert(Result:full_packet t ev rec /\(forall a,owned_packet_cell t ev a ->owned_packet_cell s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w).
{ destruct Mode as[Quiet|Paid].
- exact(quiet_start_keeps_packet input ctxt s0 k s t ev rec ret msg D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run).
- refine(frame_start_keeps_packet input ctxt s0 k s t ev rec ret D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out _ Run).
intros en R SF a A.
exact(readable_paid_prologue_word input ctxt s0 k lower s en rec ev msg D U Pairs Rs ltac:(rewrite Run;exact Time)
E Fr Ptr Rlow Paid R SF a (Range a A)). }
destruct Result as(Full & Sub & K8 & K232 & K88).
split;[exact Full|split;[|intros a A;exact(Where a(Sub a A))]].
exists l;split.
- intros base cap B C;apply Pl;unfold gas_cell in *;[rewrite <-K8;exact B|rewrite <-K232;exact C].
- unfold gas_cell in *;rewrite K88;exact Slot.
Qed.
End Qz2970.

Module Qz2971.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2735 Qz23dc Qz27a3 Qz243e Qz243d Qzdb Qz3 Qz2f5 Qz1247 Qz2df Qz2da Qz2d9 Qz352 Qz13ae Qz46 Qz2b2 Qze5 Qzd8a Qz1ff5 Qz2f0 Qz45b Qz17 Qz946 Qz1b89 Qz2ff Qz60f Qz4b3 Qz1fef Qz2ee Qz19d Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz2cd Qz2d4 Qzd8b Qz1b1b Qz1b24 Qz2ed Qzed0.
Import Qzecc Qz1c9f Qz239d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz27a4 Qz1b24 Qz1b1d Qz1b25 Qz351 Qz4ac Qzee9 Qz440 Qz2f4 Qz444 Qz117c Qz45f Qz51 Qz322 Qz942 Qz2ee Qz1b6b Qz1965 Qz1b1c Qz2f0 Qz1219 Qzef9 Qzedb.
Local Example child_start_cap_k:
excludes_site sp_unsafe neutral (function_body guestFn_frame_start)=true /\
check_live false (function_body guestFn_frame_start)=true /\directly_safe(function_body guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem started_bank input ctxt s0 k lower s t ev rec ret msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
gas_cell s ev 112=panSem.Word msg ->(quiet_transfer s msg \/readable_start_mode s ev rec msg) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
placed_stack s ev ->bank_excludes_record s ev rec ->
startup_stack t ev rec /\bank_excludes_record t ev rec.
Proof.
intros D start MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run Placed Bank.
pose proof(path_mapped _ _ _ _ MappedStart Rs)as M.
assert(Both:active_child t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
operand_fields_preserved s t ev).
{ destruct Mode as[Quiet|Paid].
- destruct(quiet_start_links input ctxt s0 k s t ev rec msg ret D Rs E Cur Fr Rlow Gap Ptr Quiet Run)
as(Act & Cont & _).
split;[exact Act|split;[exact Cont|]].
intros a O.
exact(proj2(startup_protected_cell s t ev rec a ret M Empty E Cur Fr Gap
(proj1(operand_stack_field_offset ev rec a Fr Gap O))
(quiet_protect input ctxt s0 k D s ev rec msg Rs E Cur Fr Rlow Gap Ptr Quiet a (or_introl O)) Run)).
- destruct(paid_start_debit input ctxt s0 k lower s t ev rec ret msg D MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Paid U Pairs Time Run)
as(Act & Cont & _ & Keep).
split;[exact Act|split;[exact Cont|]].
intros a O.
destruct(operand_stack_field_offset ev rec a Fr Gap O)as(Away & Low).
refine(Keep a ltac:(lia) (or_intror Low) _ Away).
destruct O as(i & I & ->);left;right;exists i;split;[cbn[List.In]in I;intuition congruence|reflexivity]. }
destruct Both as(Et & Ct & Fields).
pose proof Placed as(base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Floor & Order & _).
destruct Bank as(b & n & old & B & Cap & Old & Bound & Side);rewrite Top in Old;injection Old as <-.
destruct child_start_cap_k as(Ex & Live & CapSafe).
assert(Init:scratch_order (w2n rec)(globals s))by(exists fp,top;auto).
destruct(cap_run _ s t _ _ (proj1 M) Ex Live CapSafe Init Run Logic.I)as(f & sp & Fptr & Sp & Range).
pose proof Fptr as Fpost;change(FLOOKUP(globals t)frame_ptr_key=Some(ValWord f))in Fptr;rewrite(unchanged_frame_pointer (function_body guestFn_frame_start) s t _ (proj1 M) eq_refl Run)in Fptr;unfold frame_ptr_key in Fptr;rewrite Fp in Fptr;injection Fptr as <-.
assert(Next:startup_stack t ev rec).
{ split;[exact Et|split;[exact Ct|]].
split;[exact(global_word_after _ s t _ _ Empty Run)|].
apply(placed_stack_from_fields s t ev Placed Fields);exists fp,sp;intuition lia. }
assert(NewBank:bank_excludes_record t ev rec).
{ exists b,n,sp;assert(W:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia. }

exact(conj Next NewBank).
Qed.
End Qz2971.

Module Qz2972.
Import Qz296d Qz21b6 Qz21bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2735 Qz23dc Qz27a3 Qz243e Qz243d Qzdb Qz3 Qz2f5 Qz1247 Qz2df Qz2da Qz2d9 Qz352 Qz13ae Qz46 Qz2b2 Qze5 Qzd8a Qz1ff5 Qz2f0 Qz45b Qz17 Qz946 Qz1b89 Qz2ff Qz60f Qz4b3 Qz1fef Qz2ee Qz19d Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz2cd Qz2d4 Qzd8b Qz1b1b Qz1b24 Qz2ed Qzed0.
Import Qzecc Qz1c9f Qz239d.
Import Qz296c Qz2970 Qz284d Qz1b09 Qz1b8e Qz1b1a Qz40a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz27a4 Qz1b24 Qz1b1d Qz1b25 Qz351 Qz4ac Qzee9 Qz440 Qz2f4 Qz444 Qz117c Qz45f Qz51 Qz322 Qz942 Qz2ee Qz1b6b Qz1965 Qz1b1c Qz2f0 Qz1219 Qzef9 Qzedb.
Import HostMemory.
Import ListNotations.
Import Qz2971 Qzef7 Qzeba Qzeed Qz150 Qz1 Qz2a5 Qz5f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition ready_operand_bank (s:S) child rec :=
startup_stack s child rec /\bank_excludes_record s child rec /\
(forall t:S,mapped t ->memory_globals t=memory_globals s ->launch_packet_seed t child rec /\~packet_loss_shape t).

Lemma published_child_packet (s:S) child rec:
mapped s ->ready_operand_bank s child rec ->full_packet s child rec /\packet_placement s child rec.
Proof.
intros M (_ & _ & Next).
destruct(Next s M eq_refl)as((Pk & Place & _) & _);exact(conj Pk Place).
Qed.

Lemma ready_operand_data (s t:S) child rec:
memory_globals t=memory_globals s ->ready_operand_bank s child rec ->ready_operand_bank t child rec.
Proof.
intros G (St & B & More).
split;[exact(startup_stack_data s t child rec G St)|split;[exact(bank_exclusion_data s t child rec G B)|]].
intros y Y E;exact(More y Y (eq_trans E G)).
Qed.

Theorem opened_operand_bank input ctxt s0 k lower (op opened entry final:S) parent kind msg fp sp len child rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start(function_body guestFn_frame_open)op ->mapped op ->guest_arenas op ->empty_word op ->active_child op parent ->continuation_word op ->
has_word op(strlit "kind")kind ->has_word op(strlit "msg")msg ->
FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell op msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(function_body guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->(forall a,~resume_record_cells rec a ->memory entry a=memory opened a) ->
reached Qz1d.entry_call start(function_body guestFn_frame_start)entry ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->gas_cell entry child 112=panSem.Word msg ->(quiet_transfer entry msg \/readable_start_mode entry child rec msg) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock final ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return ret),final) ->
ready_operand_bank final child rec.
Proof.
intros D start M Reach Mo Arena Empty Act Cur Kind Msg Fp Sp Fit Where Room Len Good Open G Keep
Hit E R Fr Ptr Mode U P Time Run.
pose proof(open_preserves_arenas op opened _ Mo Arena Open Logic.I)as After.
destruct(opened_placed_stack op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room
Len Good Open After)as(c & r & [= <-] & _ & C & Low & Gap & Placed & _).
rewrite <-G,R in C;injection C as <-.
destruct(opening_bank_excludes_record op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room
Len Good Open)as(c & r & [= <-] & C & Bank).
rewrite <-G,R in C;injection C as <-.
assert(Fields:forall i,List.In i [8;16;232] ->gas_cell entry child i=gas_cell opened child i).
{ intros i I;apply Keep;intros(j & Small & Eq).
pose proof(proj2(operand_stack_field_offset child rec _ Fr Gap (ex_intro _ i(conj I eq_refl))))as H.
rewrite Eq,frame_slot_offset in H by(pose proof(w2n_lt child);lia);lia. }
pose proof(path_mapped _ _ _ _ M Hit)as Men.
pose proof(launch_open_packet input ctxt s0 k op opened entry parent kind msg child rec
D Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap)as Seed.
pose proof(started_packet input ctxt s0 k lower entry final child rec ret msg D M Hit
(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Hit (or_introl eq_refl))
E R Fr Gap Low Ptr Mode U P Time Run Seed)as(Pk & (l & Pl & Slot) & Loc).
enough(Both:startup_stack final child rec /\bank_excludes_record final child rec).
{ split;[exact(proj1 Both)|split;[exact(proj2 Both)|]].
intros t Mt Eq.
split.
2:{ intro Loss.
exact(opened_packet_fresh input ctxt s0 k lower op opened entry final parent kind msg fp sp child rec ret
D M Reach Mo Arena Act Cur Kind Msg Fp Sp Open G Keep Hit E R Fr Gap Low Ptr Mode U P Time Run Seed
(packet_loss_data t final Eq Loss)). }
pose proof(f_equal fst Eq:memory t=memory final)as Mem.
split.
- apply(full_packet_frame final t child rec Pk(mapped_addrs final t (mapped_preserved _ _ _ _ Run Men) Mt)).
+ intros low Al;rewrite(f_equal snd Eq:globals t=globals final);exact Al.
+ intros a _;now rewrite Mem.
- split.
+ exists l;split;[|unfold gas_cell;rewrite Mem;exact Slot].
intros b cap B C;unfold gas_cell in B,C;rewrite Mem in B,C;exact(Pl b cap B C).
+ intros a A;exact(Loc a(owned_cell_transfer final t child rec a Pk ltac:(intros;now rewrite Mem) A)). }
refine(started_bank input ctxt s0 k lower entry final child rec ret msg D M Hit
(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Hit (or_introl eq_refl))
E R Fr Gap Low Ptr Mode U P Time Run _ _).
- destruct Placed as(b & h & n & f & top & W).
exists b,h,n,f,top;rewrite !Fields by(cbn;tauto);now rewrite G.
- destruct Bank as(b & n & top & W).
exists b,n,top;rewrite !Fields by(cbn;tauto);now rewrite G.
Qed.
End Qz2972.

Module Qz2973.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz239d Qz2969 Qz296a Qz239b Qz243b Qz243e Qz243d Qzdb Qz3 Qz2b0 Qz2a5 Qz1 Qz13d2 Qz13cd Qz13ce Qz46 Qz2b2 Qze5 Qz13af Qzdf8 Qzd8a Qz1b1a Qz4aa Qz17 Qz946 Qzdc8 Qz2b4 Qz504 Qzef7 Qz2ff Qz60f Qz2e4 Qzf54 Qzecc Qz7e Qz50 Qz51 Qz843 Qzeee Qzeba Qz1a3 Qz5 Qz1d Qz1c4b Qz96d Qz162 Qzf53 Qz5f.
Import Qz296b Qz44b.
Import Qz2972 Qz22 Qzd91 Qz4b7 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma published_buffer input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->(quiet_generic_arguments s \/readable_launch_rows s) ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
launched_record (set_clock k s0) t r /\
(forall c,active_child t c ->ready_operand_bank t c r) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory t)r 56)).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:separated_records ev rec [])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(frame_mem_launch s t ev rec [] empty (proj1 Ms) Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
destruct(frame_mem_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:continuation_word en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(resume_record_marks begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & SavedFp & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell site msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }

assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite (Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i & I & ->);rewrite frame_slot_offset in H by lia;lia. }
pose proof(opening_keeps_registered en opened entry s msg (proj1 Me) Gen Gentry _ Open)as Registered.
assert(Observed:(quiet_transfer entry msg \/readable_start_mode entry child cr msg) /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\observed_equal entry final child cr).
{ destruct Rows as[Quiet|Rows].
- assert(Q:quiet_transfer entry msg).
{ exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell (Qt Quiet)). }
destruct(quiet_start_links input ctxt s0 k entry final child cr msg out D
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_ & CurF & Watch & _).
exact(conj (or_introl Q)(conj CurF Watch)).
- assert(Q:readable_start_mode entry child cr msg).
{
- split.
+ apply NNPP;intro Miss.
refine(missing_readable_launch_rows s entry site msg hp _ _ (fun i I=>Fields i ltac:(lia)) Args Miss Rows).
* constructor.
-- exact Hp.
-- unfold heap_ptr_at;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _ (or_intror(or_introl eq_refl))).
-- exact(Registered _ (or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(opened_child_handle_layout en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by lia;lia. }
destruct(frame_open_operand_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open)
as(ch & cr0 & base0 & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr msg out D U Pairs (N.le_trans _ _ _ Time Cl)
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_ & CurF & Watch & _).
exact(conj (or_intror Q)(conj CurF Watch)). }
destruct Observed as(Mode & CurF & Watch).
assert(SavedCell:gas_cell entry cr 56=panSem.Word fp).
{ apply SavedFp;unfold has_word;rewrite Slots by(cbn;auto);exact Mark. }
intros r Rr;rewrite(f_equal snd Final:globals t=globals final),CurF in Rr;injection Rr as <-.
split.
{ refine(tail_launch_record (set_clock k s0) site ready entry final t child cr
(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Root R)
_ Slots Saved SavedFp Gap Watch (f_equal fst Final)).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Run Launch).
pose proof(evaluate_clock _ _ _ _ Launch);lia. }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
assert(Same:forall a,~Qzeed.resume_record_cells cr a ->memory entry a=memory opened a).
{ intros a A;rewrite Keep by exact A;now rewrite(f_equal memory AF:memory ready=memory opened). }
pose proof(opened_operand_bank input ctxt s0 k lower en opened entry final ev(n2w 1)msg fp msg _ child cr out
D Init (reached_trans _ _ _ _ _ _ Root LocalOpen) Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _)) Room (load_cell_word en msg 120) CodeRoom Open Gentry Same
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Ptr Mode U Pairs ltac:(lia) Body)as St.
pose proof(ready_operand_data final t child cr Final St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as ActiveEnd;unfold active_child in A,ActiveEnd;rewrite ActiveEnd in A;now injection A as <-. }
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(theWord(gas_cell t cr 56)))).
unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(band_observes_link child cr cr 56 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
unfold gas_cell in SavedCell;rewrite SavedCell;exact Fp.
Qed.
End Qz2973.

Module Qz2974.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz2967 Qz2866 Qz2973 Qz2853 Qz243b Qz13ce Qz46 Qze5 Qz113c Qz17 Qz60f Qzf54 Qz7e Qz843 Qz5 Qz1d Qz96d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma generic_saved_buffer input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->(quiet_generic_arguments s \/readable_launch_rows s) ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
placed_frame_buffer s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory t)r 56)) /\
saved_buffer t ev (load_table(memory t)r 56).
Proof.
intros D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run (fp & Ptr & Base & Len & Fit) r Cur.
pose proof(proj2(proj2(published_buffer input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run r Cur)))as Mark.
split;[exact Mark|];rewrite Mark in Ptr;injection Ptr as <-.
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a).
{ destruct Mode as[Quiet|Rows].
- exact(quiet_upper input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap Stack Quiet Run).
- exact(paid_upper input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U Pairs Time Run). }
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=216 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(Fields:forall i,i<=40 ->load_table(memory t)ev i=load_table(memory s)ev i).
{ intros i Bound;unfold load_table;f_equal;apply Keep;[rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia. }
unfold saved_buffer;rewrite !Fields by lia;auto.
Qed.
End Qz2974.

Module Qz2975.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import string.
Import Qz441 Qz440 Qz23ef Qz2f4 Qz1bf Qz1ffe Qz43e Qz31a Qz31c Qz19d Qz31f Qz7e Qz5 Qz96d Qz5f.
Open Scope N_scope.

Import Parameters.
Local Opaque guest_table guestAst evaluate.

Definition cursor_site (p:prog 64):bool:=match p with
|Dec k _ _ _=>bool_decide(k=strlit "empty")
|DecCall k _ _ _ _=>bool_decide(k=strlit "child_mark")
|_=>false end.
Example cursor_excluded:forallb(excluded_entry cursor_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Section Reach.
Context {F:Type}(start:state 64 F)(lower floor:N).
Let root:=frame_dispatch_call.
Hypothesis Code:code start=guest_table.
Hypothesis Arenas:forall p s args,reached root start p s ->calls_here p(strlit "frame_mem_alloc")args ->
lower<=clock s ->guest_arenas s.
Let AtFloor (s:state 64 F):=fp_floor floor(globals s).
Let Valid p (s:state 64 F):=directly_safe p /\(lower<=clock s ->AtFloor s).
Let Closed p:=excludes_site cursor_site arena_family p=true.
Lemma cursor_child_post p s q u:reached root start p s ->directly_safe p ->child_run p s q u ->
global_post (fp_floor floor) lower q u.
Proof.
intros Site Pure Edge;destruct(arena_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(fp_post root start Code fp_dispatch_root floor lower Arenas (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(fp_writer_order root start Code fp_dispatch_root floor lower Arenas p s q u Site Writer).
Qed.
Lemma cursor_child_range p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->AtFloor u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(cursor_child_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(cursor_child_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(cursor_child_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(cursor_child_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem cursor_observer:AtFloor start ->directly_safe root ->
forall p s,reached root start p s ->cursor_site p=true ->lower<=clock s ->AtFloor s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(arena_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(cursor_child_range _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body cursor_site arena_family cursor_excluded _ _ _ _ _ _ C Enter (arena_writer_allowed f W)).
+ right;exact(exclusion_step cursor_site arena_family cursor_excluded _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach cursor_site arena_family cursor_excluded p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Reach.

Theorem launch_cursor_floor {F}(s t:state 64 F) lower p old fresh:
code s=guest_table ->
(forall q u args,reached frame_dispatch_call s q u ->calls_here q(strlit "frame_mem_alloc")args ->
lower<=clock u ->guest_arenas u) ->
reached frame_dispatch_call s p t ->(p=begin_generic \/p=nonce_tail false) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fresh) ->w2n old<=w2n fresh.
Proof.
intros M A R Case Time H T.
destruct(cursor_observer s lower (w2n old) M A (ex_intro _ old (conj H (N.le_refl _))) dispatch_directly_safe
p t R ltac:(destruct Case as[->| ->];reflexivity) Time)as(fp & Ptr & Bound).
rewrite T in Ptr;injection Ptr as <-;exact Bound.
Qed.

(* The same reflected exclusion applies below the capture site. *)
End Qz2975.

Module Qz2976.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz440 Qz2967 Qz2975 Qz23ef Qz2f4 Qz1bf Qz1ffe Qz90 Qz19d Qz31f Qzf5b Qz7e Qz843 Qz1a3 Qz5 Qz96d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

(* The nonce check in a creation and the opening of its child have
   different entry states but use the very same frame pointer. *)
Definition captured_buffer (d y:S) parent rec lower:Prop:=
exists p a q z t v,
(p=begin_generic \/p=nonce_tail false) /\reached frame_dispatch_call d p a /\lower<=clock a /\
(q=begin_generic \/q=open_target) /\reached frame_dispatch_call d q z /\
evaluate(q,z)=(Some(panSem.Return v),t) /\lower<=clock t /\globals y=globals t /\
let mark:=load_table(memory y)rec 56 in
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord mark) /\
FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord mark) /\saved_buffer y parent mark.

Lemma captured_bounds (d y:S) parent rec lower old top:
code d=guest_table ->
(forall q u args,reached frame_dispatch_call d q u ->calls_here q(strlit "frame_mem_alloc")args ->
lower<=clock u ->guest_arenas u) ->
captured_buffer d y parent rec lower ->
FLOOKUP(globals d)(strlit "frame_mem_ptr")=Some(ValWord old) ->
FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->
let mark:=load_table(memory y)rec 56 in w2n old<=w2n mark<=w2n top /\saved_buffer y parent mark.
Proof.
intros M A (p & a & q & z & t & v & P & At & Time & Q & Site & Run & Late & Exit & Old & Mark & Saved) Ptr End.
split;[split|exact Saved].
- exact(launch_cursor_floor d a lower p old _ M A At P Time Ptr Old).
- rewrite Exit in End.
assert(Ex:excludes_site fp_unsafe fp_family q=true)by(destruct Q as[->| ->];vm_compute;reflexivity).
assert(Safe:directly_safe q)by(destruct Q as[->| ->];intros k In;vm_compute;reflexivity).
destruct(fp_mono_run q z (path_code _ _ M _ _ Site) Ex Safe (w2n(load_table(memory y)rec 56)) lower
(fun node u args Sub=>A node u args(reached_trans _ _ _ _ _ _ Site Sub))
_ t Run Logic.I Late (ex_intro _ _ (conj Mark (N.le_refl _))))as(fp & Fp & Le).
rewrite End in Fp;injection Fp as <-;exact Le.
Qed.
End Qz2976.

Module Qz2977.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz1b68 Qz2974 Qz2967 Qz2976 Qz2737 Qz243b Qz1f55 Qz13ce Qz1bf Qze5 Qz2e3 Qzd8a Qz113c Qz17 Qz13a3 Qz60f Qzf54 Qz31f Qz7e Qz51 Qz5 Qz1d Qz96d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma generic_capture input ctxt s0 k lower (d s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
reached frame_dispatch_call d begin_generic s ->mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->(quiet_generic_arguments s \/readable_launch_rows s) ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
placed_frame_buffer s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->
captured_buffer d t ev r lower.
Proof.
intros D Root Site M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur.
destruct(generic_saved_buffer input ctxt s0 k lower s t ev rec D Root M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur)as(Mark & Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
exists begin_generic,s,begin_generic,s,t,(ValWord(n2w 1)).
refine(conj(or_introl eq_refl)(conj Site(conj (N.le_trans _ _ _ Time Le)(conj(or_introl eq_refl)(conj Site
(conj Run(conj Time(conj eq_refl(conj Mark(conj Mark Saved)))))))))).
Qed.

Lemma capture_frame (d t u:S) parent rec lower:
memory_globals u=memory_globals t ->captured_buffer d t parent rec lower ->captured_buffer d u parent rec lower.
Proof.
intros Eq(p & a & q & z & last & v & P & At & Time & Q & Site & Run & Late & Exit & Rest).
exists p,a,q,z,last,v;refine(conj P(conj At(conj Time(conj Q(conj Site(conj Run(conj Late _))))))).
split;[rewrite(f_equal snd Eq:globals u=globals t);exact Exit|].
unfold saved_buffer;rewrite(f_equal fst Eq:memory u=memory t);exact Rest.
Qed.

Lemma captured_bank (start s d y:S) parent prev tail lower:
code d=guest_table ->globals d=globals s ->
(forall q u args,reached frame_dispatch_call d q u ->calls_here q(strlit "frame_mem_alloc")args ->
lower<=clock u ->guest_arenas u) ->
banked_buffer_head start s ->banked_launch_head start y ->
current_chain s parent prev tail ->launch_result s y parent prev ->
(forall ev,active_child y ev ->placed_frame_buffer y ev) ->
(forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->
FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->w2n old<=w2n top) ->
(~active_child y parent ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->
captured_buffer d y parent rec lower) ->
banked_buffer_head start y.
Proof.
intros M Eq Ar Bank Live Chain (Obs & Len & Case) Pl Mono Capture.
destruct Case as[(E & C & _) | (child & rec & kind & msg & E & C & Fr & Gap & High & NZ & Link & _)].
- refine(launch_buffer_bank start s y parent prev tail parent prev Bank Live Chain Obs E C (Pl _ E) _).
intros old top A B;left;exact(conj eq_refl(conj eq_refl(Mono old top A B))).
- refine(launch_buffer_bank start s y parent prev tail child rec Bank Live Chain Obs E C (Pl _ E) _).
intros old top A B;right;exists kind,msg;split;[exact NZ|split;[exact Link|]].
assert(Diff:~active_child y parent).
{ destruct Bank as(e & r & frames & root & stack & ((A0 & R0 & _) & _) & Nest & _).
destruct Chain as(A1 & R1 & _).
unfold active_child in A0;rewrite A1 in A0;injection A0 as <-;rewrite R1 in R0;injection R0 as <-.
destruct(nested_frame_geometry _ _ _ Nest)as((_ & Sep & _) & _).
intro Same;unfold active_child in E,Same;rewrite E in Same;injection Same as ->;lia. }
exact(captured_bounds d y parent rec lower old top M Ar (Capture Diff rec C) ltac:(now rewrite Eq) B).
Qed.
End Qz2977.

Module Qz2978.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import Parameters.
Import Qz1b68 Qz2977 Qz2976 Qz2738 Qz2737 Qz1f55 Qz3 Qz1 Qz2df Qz1bf Qz1ffe Qze5 Qz2e3 Qzd8a Qz473 Qz113c Qz17 Qz90 Qz10 Qz31f Qz7e Qz50 Qz45c Qz1919 Qz5 Qz1cd2 Qzc Qzed0 Qz5f.
Import Qz44b Qz9ff Qzdb Qz946.
Import Qz2972.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition record_at_exit (start d y:S) rec :=
forall t,memory t=memory y ->clock t<=clock(snd(evaluate(frame_dispatch_call,d))) ->
launched_record start t rec.

Lemma record_at_exit_run (start d y mid:S) rec p h r:
reached frame_dispatch_call d p h ->evaluate(p,h)=(r,mid) ->
memory y=memory mid ->launched_record start mid rec ->record_at_exit start d y rec.
Proof.
intros Visit Run Mem Pair t E Time.
pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run in H;cbn[snd]in H.
apply(move_launched_record start mid t rec Pair ltac:(lia));unfold gas_cell;now rewrite E,Mem.
Qed.

Definition capture_on_switch (start d y:S) ev lower:Prop:=
~active_child y ev ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->
captured_buffer d y ev rec lower /\record_at_exit start d y rec /\
(forall c,active_child y c ->ready_operand_bank y c rec).

Theorem capture_dispatch op (start a out:S) ev rec lower:
List.In op [240;241;242;244;245;250] ->

eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached frame_dispatch_call a (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return r),y) ->
launch_result a y ev rec /\capture_on_switch start a y ev lower) ->
(forall h y exn,reached frame_dispatch_call a (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
launch_fault a y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->launch_result a out ev rec /\capture_on_switch start a out ev lower.
Proof.
intros Kind Fetch M Fe Gap Success Failed Call.
pose proof(reached_root frame_dispatch_call a)as Site.
split.
- exact(activation_credit_dispatch op frame_dispatch_call a a out ev rec Kind Site Fetch M Fe Gap
(fun h y r V E R=>proj1(Success h y r V E R)) Failed Call).
- set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry frame_dispatch_call a a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:activation_opcode op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(opcode_installed op Valid))as Fn.
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
+ destruct(handler_return_gen frame_dispatch_call a en z op _ _ rv (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(capture_on_switch start a (state_frame z) ev lower).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
+ destruct(handler_exception_gen frame_dispatch_call a en z op _ _ exn (activation_route op Kind) Fn (proj1 M) Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Bad:launch_fault a z ev rec).
{ change(launch_fault a (state_frame z) ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Bad as(Ez & Cz & Bz & Obs & Len & Pay).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev";strlit "cur_cont"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
intros No;exfalso;apply No;change(active_child (state_frame out) ev);rewrite End.
change(active_child u ev);unfold active_child;rewrite Keys by(now left);exact Ez.
Qed.

Definition bank_return (start s y:S):=
(forall e,active_child s e ->~active_child y e ->
forall r,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord r) ->launched_record start y r /\
(forall c,active_child y c ->ready_operand_bank y c r)) /\
(banked_launch_head start y ->(forall e,active_child y e ->placed_frame_buffer y e) ->
banked_buffer_head start y).

Theorem bank_dispatch op (start s a out y:S) ev rec tail lower:
banked_buffer_head start s ->clock y<=clock out ->
current_chain s ev rec tail ->state_frame a=state_frame s ->state_frame y=state_frame out ->
(forall p u args,reached frame_dispatch_call a p u ->calls_here p(strlit "frame_mem_alloc")args ->
lower<=clock u ->guest_arenas u) ->
lower<=clock out ->
List.In op [240;241;242;244;245;250] ->

eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached frame_dispatch_call a (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(panSem.Return r),y) ->
launch_result a y ev rec /\capture_on_switch start a y ev lower) ->
(forall h y exn,reached frame_dispatch_call a (function_body(opcode_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(opcode_decl op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
launch_fault a y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->bank_return start s y.
Proof.
intros Bank Bound Chain E End Ar Time Kind Fetch M Fe Gap Success Failed Call.
destruct(capture_dispatch op start a out ev rec lower Kind Fetch M Fe Gap Success Failed Call)as(Result & Switch).
assert(Sw:capture_on_switch start a y ev lower).
{ change(capture_on_switch start a (state_frame y) ev lower);rewrite End;exact Switch. }
split.
{ intros e A;pose proof(proj1 Chain)as B;unfold active_child in A,B;rewrite B in A;injection A as <-.
intros No r Cur;destruct(Sw No r Cur)as(_ & Origin & Ready);split;[|exact Ready];apply(Origin y eq_refl);rewrite Call;exact Bound. }
intros Live Pl.
refine(captured_bank start s a y ev rec tail lower (proj1 M) (f_equal globals E) Ar Bank Live Chain _ Pl _ _).
- change(launch_result (state_frame s)(state_frame y) ev rec);rewrite <-E,End;exact Result.
- intros old top Ptr Top.
rewrite <-(f_equal globals E:globals a=globals s)in Ptr.
rewrite(f_equal globals End:globals y=globals out)in Top.
destruct(dispatch_fp_mono a out (w2n old) lower None (proj1 M) Ar Call Logic.I Time
(ex_intro _ old (conj Ptr (N.le_refl _))))as(fp & F & FloorEnd).
rewrite Top in F;injection F as <-;exact FloorEnd.
- intros No r Cur;exact(proj1(Sw No r Cur)).
Qed.
End Qz2978.

Module Qz2979.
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

Import Qz1b68 Qz27f4 Qz1979 Qz21b3 Qz2097 Qz2063 Qz1a55 Qz2430 Qz22f6 Qz1f41 Qz1f55 Qzd62 Qz3 Qz437 Qz1b19 Qz436 Qz1bf Qz1c5 Qz1c6 Qz1ffe Qz1c2 Qz2e3 Qzd8a Qz473 Qz113c Qz13c1 Qzd57 Qz1ad0 Qzf43 Qzf Qz17 Qz2a3 Qzdfe Qz13a3 Qz2c4 Qz2ff Qz60f Qz31f Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz5f.
Import Qz2978 Qz946.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)).

Theorem bank_activation_dispatch lower input ctxt s0 k sys x y kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->
Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) ->
G x ->readable_launcher bs tx msg fence first x ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
guest_arenas x ->metered_head x ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
record_launch (dec_clock x) y ->
(forall en (b:word 8) h z r ev rec tail,
(exists pc,en=frame_call_state(before_selection(dec_clock x))pc) ->
reached frame_iteration (dec_clock x) frame_dispatch_call en ->state_frame en=state_frame x ->
List.In(w2n b)[240;241;242;244;245;250] ->
current_chain x ev rec tail ->placed_frame_buffer x ev ->
reached frame_dispatch_call en (function_body(opcode_decl(w2n b))) h ->
state_frame h=state_frame en ->evaluate(function_body(opcode_decl(w2n b)),h)=(r,z) ->
(exists v,r=Some(panSem.Return v)) ->capture_on_switch start en z ev lower) ->
bank_return start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena
(base & credit & (_ & e & q & A & _ & Al & _) & _) Run
(pc & b & u & Pc & Fetch & Price & Kind & Site & Call & End) Rule.
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
pose proof Bank as(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buffer & _).
pose proof(proj1 Live)as(E & R & _).
unfold active_child in E,A;rewrite E in A;injection A as <-.
assert(C:current_chain x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep)) ev rec tail C)as((l & X) & _).
pose proof(xinv_data x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof Arena as(hp & fp & sp & (Hp & _) & _).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys
(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head x Pr)))).
destruct(frame_loop_enter x On)as(w & Guard & Pos & Tick).
pose proof(reached_trans _ _ _ _ _ _ Path (buffer_prefix_reached head x Pr))as Visit.
assert(Iter:reached main sys frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Disp.
pose proof(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Disp))as EndTime.
rewrite Call in EndTime;cbn[snd]in EndTime.
refine(bank_dispatch (w2n b) start x en u y ev rec tail lower Bank (reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Call) C eq_refl End _ EndTime
Bytes Fetch Mx Fr Gap _ _ Call).
{ intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[alloc_site];apply bool_decide_spec;reflexivity).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Equal;exact(declaration_base _ _ _ D)).
exact(alloc_arenas start st p lower M Base U P Alc(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Disp Sub))Low). }
all:intros h z v Hit H Body;
pose proof(launch_outcome start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out.
- exact(conj Out(Rule en b h z _ ev rec tail (ex_intro _ pc eq_refl) Site eq_refl Bytes C Buffer Hit H Body (ex_intro _ v eq_refl))).
- exact(Out eq_refl).
Qed.
End Cleanup.
End Qz2979.

Module Qz297a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235d Qz22b1 Qz25b0 Qz2405 Qz240a Qz23f7 Qz2408 Qz25b1 Qz23ef Qz242d Qz1a59 Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qz1bf Qze5 Qzdf8 Qzd57 Qz17 Qzdfe Qz2ff Qz7e Qz50 Qz1a3 Qz1a51 Qz5 Qz1181 Qzd8a Qz1d Qz9ec Qz1c8.
Import Qzf61 Qz2322 Qz2387 Qz46.
Import lemmas.
Import Qz23fb Qz113c Qz1cb1 Qz22 Qz843.
Import Qz946 Qz449 Qz44b Qz240a Qz23f7.
Open Scope N_scope.


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Theorem buffer_after_nonce input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after stop o ev rec ca sender,creation_exit t r stop o /\
reached(creation_body second)h (nonce_tail false)after /\
evaluate(nonce_tail false,after)=(o,stop) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
has_word after(strlit "sender_address")sender /\readable_key bs tx msg fence first after sender /\
has_word after(strlit "contract_address")ca /\created_key after bs tx msg fence first ca /\
executing_stack_state s ev rec /\
placed_frame_buffer after ev /\record_words s after rec /\above_active_frame s after ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap (pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
_ & _ & _ & _ & At & Out & Setup & Generic & Flow & _ & Fr & Gap & Pre & _ & _ & _ & Post & _ & Back & _ & (LivePost & Rec & _ & _ & Log & Zero) &
prior & ca & _ & LiveP & Hp & Al & _ & _ & _ & _ & _ & _ &
_ & entry & after & stop & sender & Witness & LiveU & Record & Fields & R & Tables & Stack & High & Heap & CA & Sender & Key & Next & Run & Final).
pose proof LiveP as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(creation_exit_run _ _ _ _ _ _ _ Out Generic (eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
destruct Setup as(p & c & _ & _ & Original & Old & _ & _ & _ & _ & _ & _ & (tail & root & stack & _ & _ & hp & _ & _ & _ & _ & _ & Up & _) & _).
pose proof(proj1 Pre)as(E0 & C0 & _);pose proof(proj1 Old)as(E1 & C1 & _).
unfold active_child in E0,E1;rewrite E0 in E1;injection E1 as <-;rewrite C0 in C1;injection C1 as <-.
split;[exact Original|].
split.
{ destruct(proj1(proj2 LiveU))as(ptr & Name & Base & Len & Fit).
destruct Witness as(_ & Mark & _ & _ & v & fin & RunC & BackC).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Site
(reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Post Mark)))))as Me.
exists ptr;split.
- rewrite(f_equal globals BackC:globals after=globals fin).
rewrite(creation_writer_keys entry fin guestFn_modify_state_commit v (proj1 Me) (or_intror(or_intror eq_refl)) RunC
(strlit "frame_mem_ptr") ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(Keep:forall i,i<=40 ->load_table(memory after)ev i=load_table(memory entry)ev i).
{ intros i Small;unfold load_table;rewrite High;[reflexivity|].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Keep by lia;exact(conj Base(conj Len Fit)). }
split.
{ intros i I;unfold gas_cell.
assert(Slot:w2n(rec+n2w i)%w=w2n rec+i)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
rewrite High,Record,Rec by lia;exact(proj1(proj2 Up) i I). }
split.
{ intros q H;rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hi) & _);exact(Hi q H). }
exact(commit_packet_at s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ entry after sender
D Site (reached_trans _ _ _ _ _ _ Via (reached_trans _ _ _ _ _ _ At Post)) SK Before After HighGap Fr Gap Witness LiveU Stack High (proj1 Heap)).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Theorem buffer_begin_from_loss input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
mapped h ->watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m site last o,creation_exit t r last o /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after creation_begin site /\
create_flow o /\evaluate(creation_begin,site)=(o,last) /\
has_word site(strlit "cm")m /\has_word site(strlit "contract_address")ca /\
has_word site(strlit "child_mark")sp /\has_word site(strlit "child_mem_mark")fp /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals site=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 16=panSem.Word sender /\gas_cell site m 32=panSem.Word ca /\
gas_cell site m 152=gas_cell after ev 168 /\gas_cell site m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first after sender /\created_key site bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
executing_stack_state s ev rec /\
placed_frame_buffer after ev /\record_words s after rec /\above_active_frame s after ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(buffer_after_nonce s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap Loss)
as(a & stop & o & ev & rec & ca & sender & Return & Path & Run & Flow & Fr & Gap & Stack & Tables & Sender & Key & Ca & New & Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
destruct(creation_marks a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_run x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)
ltac:(rewrite G;exact Sp) ltac:(rewrite G;exact Fp) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ (conj Sp (conj Fp Family))))))))).
refine(created_key_keep a site bs tx msg fence first ca _ New).
intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.

Theorem buffer_kind_from_loss input ctxt s0 k d kb h t second r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->
mapped h ->watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
exists after ev rec ca sender sp fp m en fin o,
state_frame t=state_frame fin /\
((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
(evaluate(creation_body second,h)=(r,t) ->launched_pair start t sp fp) /\
reached(creation_body second)h (nonce_tail false)after /\
reached(nonce_tail false)after (function_body guestFn_start_child)en /\
create_flow o /\evaluate(function_body guestFn_start_child,en)=(o,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals after |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell after ev 168 /\gas_cell en m 160=gas_cell after ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\
frame_record ev /\w2n rec+104<=w2n ev /\executing_stack_state after ev rec /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first after sender /\created_key en bs tx msg fence first ca /\
FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
executing_stack_state s ev rec /\
placed_frame_buffer after ev /\record_words s after rec /\above_active_frame s after ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(buffer_begin_from_loss input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap M Loss)
as(a & ev & rec & ca & sender & sp & fp & m & site & last & v & Return & Path & Next & Flow & Tail &
Cm & Ca & Ms & Fs & Low & Bound & Room & Parent & G & From & To & A & B & Outside & Fr & Gap &
Stack & Tables & Key & New & Ptr).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Path) Next)as Msite.
destruct(creation_kind site last m sp fp ca v (proj1 Msite) Cm Ms Fs Ca Flow Tail)
as(en & fin & o & At & Eq & Msg & Kind & Mark & Mem & Start & Size & Contract & Scalar & Run & End & Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back & Exit).
split;[exact Back|split;[exact Exit|]].
split.
{ intro Full.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ Via Sub))as Here.
exists (panLang.Call(Some(None,None))(strlit "start_child")create_args),site,create_args.
split;[eapply reached_child;[exact Here|apply seq_left_run]|].
split;[split;reflexivity|split;[|exact(conj Ms Fs)]].
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Sub Full Tail).
pose proof(evaluate_clock _ _ _ _ Tail);lia. }
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal (@memory 64 _) Eq:memory en=memory site)as W.
unfold gas_cell;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ Ptr)))))).
exact(created_key_keep site en bs tx msg fence first ca (preserve_reservations_frame site en _ _ _ _ _ Eq) New).
Qed.
End Loss.
End Qz297a.

Module Qz297b.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qzf61 Qz235d Qz22b1 Qz25b0 Qz23fa Qz25b4 Qz25b1 Qz297a Qz113c Qz2564 Qz240c Qz2414 Qz25b5 Qz2437 Qz23ef Qz242d Qz2322 Qz1f41 Qz21ae Qzd62 Qzdb Qz2b9 Qz3 Qz1 Qz13ce Qz436 Qz1bf Qz46 Qz2b2 Qze5 Qzdf8 Qz1cb1 Qzd57 Qz17 Qzdfe Qz2ff Qz60f Qzf5b Qz7e Qz50 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1181 Qz1d Qz9ec Qz1c8.
Import Qz449 Qz44b Qz240a Qz23f7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem parked_cursor_open input ctxt initial k sys d (s h t:S) second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(creation_body second)h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->mapped h ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
exists a z last ev rec ca sender sp fp m v,
(evaluate(creation_body second,h)=(r,t) ->launched_pair boot t sp fp) /\
reached(creation_body second)h (nonce_tail false)a /\
reached frame_dispatch_call d open_target z /\evaluate(open_target,z)=(Some(panSem.Return v),last) /\
state_frame t=state_frame last /\mapped z /\frame_record ev /\w2n rec+104<=w2n ev /\
w2n m+176<=w2n sp /\w2n sp<=w2n rec /\
empty_word z /\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 2) /\
scalar_locals z(strlit "csnap"::resume_args) /\has_word z(strlit "child_mark")sp /\
has_word z(strlit "child_mem_mark")fp /\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
has_word z(strlit "out_start")(n2w 0) /\has_word z(strlit "out_size")(n2w 0) /\
has_word z(strlit "contract_address")ca /\
gas_cell z m 16=panSem.Word sender /\gas_cell z m 32=panSem.Word ca /\
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\
readable_key bs tx msg fence first z sender /\created_key z bs tx msg fence first ca /\
(forall q,w2n sp<=w2n q ->memory z q=memory a q) /\
executing_stack_state s ev rec /\placed_frame_buffer a ev /\record_words s a rec /\above_active_frame s a ev /\
commit_packet s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb /\
packet_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss (x & Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(buffer_kind_from_loss s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r
D Site Via Order Before After High M Loss)as(a & ev & rec & ca & sender & sp & fp & m & en & fin & o &
Back & Result & Pair & At & Next & Flow & Run & Cm & Kind & Ca & Mark & MemoryMark & Off & Size & Scalars & Low & Bound & Room & _ &
Gl & From & Cell & _ & _ & Outside & Fr & Gap & Stack & T & Sender & K & Sp & Fp & Orig & Placed & Saved & Above & Watch & Step).
destruct Result as[(rv & w & Value & Ret)|(ex & Err & Same)];[|congruence].
pose proof(creation_tables a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(creation_trace_run en fin m ca o (proj1 Me) Cm Kind Cell Flow Run)
as(z & last & Loc & Trace & Guard & Rest & Exit).
destruct(creation_depth en z last m o (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm Flow Rest)
as[(fault & Fail & _)|(v & depth & Done & _ & _ & Open & Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(trace_watch input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo
D Site Path U P Time Floor (storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)
Order Before After Me Te K Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
pose proof(reached_trans _ _ _ _ _ _ Path (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I H;unfold has_word;rewrite(proj2 Loc)by auto;exact H. }
exists a,z,last,ev,rec,ca,sender,sp,fp,m,v.
split;[exact Pair|].
split;[exact At|].
refine(conj Start(conj Eval(conj(eq_trans Back Exit)(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _)))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold has_word;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key [<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0 & H);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact MemoryMark]|split;[exact Fp|]].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;exact Fp|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[resume_args List.map List.In];auto 8|exact Ca]|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold gas_cell;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(readable_key_keep a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(runtime_tables_heap_frame a en bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
refine(conj Orig(conj Placed(conj Saved(conj Above(conj(conj Watch Step)_))))).
exact(guard_rows input ctxt initial k sys d s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After
Next Gl Low (fun q H=>Outside q(or_introl H)) Trace eq_refl Step).
Qed.
End Qz297b.

Module Qz297c.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qz241a Qzdb Qz2b9 Qz3 Qz2a5 Qz1 Qz17 Qz4ad Qzf5b Qz7e Qz50 Qz51 Qzeee Qzeed Qz5.
Import Qz449 Qz44b Qz240a Qz23f7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem creation_cursor_site {F} root(start z t:state 64 F) m ca ev rec sp ret:
mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")(n2w 2) ->
scalar_locals z(strlit "csnap"::resume_args) ->
has_word z(strlit "child_mem_mark")sp ->has_word z(strlit "out_start")(n2w 0) ->
has_word z(strlit "out_size")(n2w 0) ->has_word z(strlit "contract_address")ca ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start open_target z ->evaluate(open_target,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(function_body guestFn_frame_open)en /\state_frame en=state_frame z /\
has_word en(strlit "msg")m /\has_word en(strlit "kind")(n2w 2) /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(function_body guestFn_frame_start)entry /\mapped entry /\globals entry=globals opened /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\
gas_cell entry cr 56=panSem.Word sp /\
(forall mark,has_word z(strlit "child_mark")mark ->gas_cell entry cr 48=panSem.Word mark) /\

(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(creation_open_call root start z t m ret (proj1 M) Cm Kind Reach Run)
as(en & opened & frame & ready & Path & Msg & Tag & E & Open & After & B & L & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(frame_open_saved_link en opened ev rec(n2w 2)m frame (proj1 Me) Ee Ce Tag Msg Open)
as(child & cr & -> & Act & C & (Parent & Prev & K & Ptr)).
destruct(frame_open_record_cells en opened ev(n2w 2)m _ Me Ee (ex_intro _ rec Ce) Tag Msg Open)
as(c & r & [= <-] & _ & Cr & Gap & _).
rewrite C in Cr;injection Cr as <-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite B;exact(mapped_preserved _ _ _ _ Open Me)).
assert(Sr:scalar_locals ready(strlit "csnap"::resume_args))by(unfold scalar_locals,has_word;rewrite L;exact Sc).
destruct(resume_record_marks root start ready t cr ret After Mr ltac:(rewrite G;exact C) Sr Rest)
as(entry & final & out & Site & Mp & Ge & Ss & Sp & Links & Other & Call & End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
refine(conj(Sp sp _)(conj _(conj _(conj Call End)))).
- unfold has_word;now rewrite L.
- intros mark Wm;apply Ss;unfold has_word;now rewrite L.
- intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qz297c.

Module Qz297d.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qz239f Qz235d Qz297b Qz2404 Qz241d Qz297c Qz25b1 Qz241e Qz241f Qz2437 Qz2967 Qz2976 Qz23ef Qz2451 Qz243e Qz243d Qz242d Qz1a59 Qz1f41 Qzd59 Qzd62 Qzdb Qz3 Qz13cd Qz1b19 Qz436 Qz1bf Qz46 Qz2b2 Qzdf8 Qzd8a Qz113c Qzd57 Qz17 Qzdfe Qz13a3 Qz60f Qzf5b Qz7e Qz9ff Qz50 Qz51 Qz843 Qz1a3 Qz5 Qz1d Qz9ec Qz162 Qz1c8 Qz5f.
Import Qz449 Qz44b Qz240a Qz23f7.
Import Qz2972 Qz22 Qzd91 Qz4b7 Qz150.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_published_buffer input ctxt s0 k sys d (s h t:S) second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached Qz1d.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(creation_body second)h ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(frame_dispatch_call,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->mapped h ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
watched_after_loss s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
forall root stack parent cont tail l,
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
exists a fp cr,reached(creation_body second)h (nonce_tail false)a /\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\load_table(memory t)cr 56=fp /\
(evaluate(creation_body second,h)=(r,t) ->launched_record boot t cr) /\
(forall c,active_child t c ->ready_operand_bank t c cr) /\
captured_buffer d t parent cr lower.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(parked_cursor_open input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)
as(a & z & last & ev & rec & ca & sender & sp & fp & m & v & Pair & Nonce & Reach & Eval & Back & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Mark & Fp & Zp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
Orig & Placed & Saved & Above & Commit & LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(creation_cursor_site frame_dispatch_call d z last m ca ev rec fp v Mz Cm Kind Sc Mark Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
SavedFp & SavedSp & Other & Call & End).
pose proof(creation_open_arenas input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact Target) Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(readable_creation_frame_tables bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(reached_domain _ _ _ _ At)(eq_sym(reached_domain _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:switch_heap z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns (preserve_reservations_frame z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold gas_cell;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach (proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper by(rewrite frame_slot_offset by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender (proj1 Sw) Sender). }
assert(Start:readable_start_mode entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr m out D U P TimeE
(reached_trans _ _ _ _ _ _ Site At) Act C Fc Bottom Gap Link Start Call)
as(Active & Continuation & Watch & Extra & ChildMsg).
pose proof(eq_trans (f_equal (@memory_globals _) Back:memory_globals t=memory_globals last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite frame_slot_offset in I by lia;lia. }
pose proof(proj1 Orig)as(OldEv & OldCur & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold active_child in OldEv,E0;rewrite OldEv in E0;injection E0 as <-.
rewrite OldCur in R0;injection R0 as <-.
exists a,fp,cr;split;[exact Nonce|split;[exact Fp|split]].
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- assert(LoadMark:load_table(memory t)cr 56=fp).
{ change(theWord(gas_cell t cr 56)=fp);unfold gas_cell;rewrite Memory,
(Watch _(band_observes_link child cr cr 56 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
unfold gas_cell in SavedFp;rewrite SavedFp;reflexivity. }
split;[exact LoadMark|].
split.
{ intro Run;exists sp,fp;split;[|split;[|exact(Pair Run)]].
- unfold gas_cell;rewrite Memory,(Watch _(band_observes_link child cr cr 48 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
exact(SavedSp sp Sp).
- unfold gas_cell;rewrite Memory,(Watch _(band_observes_link child cr cr 56 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
exact SavedFp. }
split.
{ assert(Init:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Aop:guest_arenas op)by(change(guest_arenas(state_frame op));now rewrite E).
assert(Sm:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(now rewrite Ge).
assert(Fm:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(now rewrite Ge).
assert(Evop:active_child op ev)by(unfold active_child;now rewrite Ge).
assert(Low:w2n fp<=w2n m).
{ destruct Aop as(h0 & f0 & s1 & (_ & F & S1) & _ & _ & _ & L & _).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord s1))in S1.
change(FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord f0))in F.
rewrite Fm in F;rewrite Sm in S1;injection F as <-;injection S1 as <-;exact L. }
pose proof(returned_frame_open_length op opened ev m fp m _ _ Mop Evop Msg Fm Sm Low
(or_intror(N.le_refl _)) Bound (load_cell_word op m 120) Open)as CodeRoom.
pose proof(opened_operand_bank input ctxt s0 k lower op opened entry final ev(n2w 2)m fp m _ child cr out
D Init (reached_trans _ _ _ _ _ _ Site Path) Mop Aop ltac:(unfold empty_word;now rewrite Ge) Evop ltac:(exists rec;now rewrite Ge)
Tag Msg Fm Sm Low (or_intror(N.le_refl _)) Bound (load_cell_word op m 120) CodeRoom Open G Other
(reached_trans _ _ _ _ _ _ Site At) Act C Fc Link (or_intror Start) U P TimeE Call)as St.
pose proof(ready_operand_data final t child cr Exit St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as B;unfold active_child in A,B;rewrite B in A;now injection A as <-. }
exists (nonce_tail false),a,open_target,z,last,v.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Reach))as TL.
rewrite Eval in TL;cbn[snd]in TL.
assert(TA:lower<=clock a).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Via Nonce))as BeforeRun.
pose proof(evaluate_clock (nonce_tail false) a)as BoundA.
destruct(evaluate(nonce_tail false,a))as[o0 t0]eqn:Ea.
specialize(BoundA _ _ eq_refl);cbn[snd]in BeforeRun;lia. }
refine(conj (or_intror eq_refl)(conj(reached_trans _ _ _ _ _ _ Via Nonce)(conj TA
(conj(or_intror eq_refl)(conj Reach(conj Eval(conj TL(conj(f_equal globals Back:globals t=globals last) _)))))))).
rewrite LoadMark;split;[exact Fp|split;[exact Zp|]].
destruct Placed as(ptr & Ptr0 & Base & Len & Fit);rewrite Fp in Ptr0;injection Ptr0 as <-.
assert(Fields:forall i,i<=40 ->load_table(memory t)ev i=load_table(memory a)ev i).
{ intros i BoundI;unfold load_table;rewrite AboveChild,High;try reflexivity;
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold saved_buffer;rewrite !Fields by lia;auto.
Qed.
End Qz297d.

Module Qz297e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2978 Qz21c5 Qz232b Qz2327 Qz2324 Qz235d Qz25a4 Qz25a3 Qz259e Qz25b1 Qz297d Qz2857 Qz23ef Qz223c Qz2447 Qz2435 Qz2430 Qz223e Qz1f41 Qz2244 Qz1843 Qzdb Qz3 Qz1cb0 Qz1cad Qz2da Qz1b19 Qz436 Qz1bf Qz46 Qz1c5 Qz2b2 Qz1c2 Qzd8a Qz113c Qz1c32 Qzd57 Qz1bed Qz1cab Qz45f Qz191 Qz17 Qzdfe Qz13a3 Qz1b00 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz162.
Import Qz2972.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Prefix.
Context (s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack ((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:heap_ptr_at s hp.
Hypothesis Hi:w2n hp<=scratchStart.

Lemma switch_no_refund:
~active_child t ev ->
creation_refunds_safe s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E & R & _).
pose proof(proj1(proj1 X))as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\active_child t ev).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away (proj1(proj1(Watch x Cls Away Hand Cell))))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }

destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj2(Keep (ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Prefix.

Section Prefix.
Context (s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)
(root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack ((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:heap_ptr_at s hp.
Hypothesis Hi:w2n hp<=scratchStart.

Lemma switch_watched (z:S):
(forall q,copy_clear ev rec q ->(forall i,List.In i refund_frame_fields ->q<>(ev+n2w i)%w) ->
handler_outside ev rec q ->cellP s ev rec q(memory s q) ->copy_watch s z bs tx msg fence first ev rec q) ->
rejection_tail z t ev ->active_child t ev.
Proof.
intros Watch Tail.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
assert(Keep:forall x,owned_packet_cell s ev x ->scratchStart<=w2n x ->
memory t x=memory s x /\active_child t ev).
{ intros x Own High.
destruct(reject_watch_seed s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls & Away & Cell).
destruct(packet_scratch_shape s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_ & Hand & _).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away (Watch x Cls Away Hand Cell))
as((_ & ((Et & _) & _) & _ & Eq) & _).
exact(conj Eq Et). }

destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj2(Keep (ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma switch_collision post last ca o:
watched_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true ->
(forall after stop,reached after_sender post (nonce_tail true)after ->
evaluate(nonce_tail true,after)=(o,stop) ->state_frame last=state_frame stop ->rejection_tail after t ev) ->
active_child t ev.
Proof.
intros (en & post' & stop & addr & Witness & Lu & _ & _ & _ & _ & St & Keep & (Pass & _) & _ & _ & _ & Next & Run & Finish) Refund.

refine(switch_watched post' _ (Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(nested_frame_geometry _ _ _ N0)as((Fr & Gap & _) & _).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg & _ & Apart & Eq) & _) & _).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more & T & Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold gas_cell in *.
+ rewrite <-Keep;[exact L8|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ rewrite <-Keep;[exact L232|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.

Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Lemma switch_creation_sender (s d h t:S) second r hp root stack parent cont tail l:
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached frame_iteration s frame_dispatch_call d ->state_frame d=state_frame s ->
reached frame_dispatch_call d(creation_body second)h ->state_frame h=state_frame s ->
mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->~active_child t parent ->
readable_sender_loss bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->
state_frame t=state_frame pre ->
readable_prepared_creation bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back (ev & rec & _ & _ & Stack & _ & _ & _ & Ok & _).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold active_child in Act,Parent;rewrite Parent in Act;injection Act as <-.
destruct(frozen_rejection s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l hp Nest X Hp Hi Ok (rejection_tail_same pre parent))as(K & A).
apply Lost;change(active_child (state_frame t) parent);rewrite Back;exact A. }
destruct(creation_run h t second r M Result Call)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path & Entry & Site & Out)].
{ destruct Result as[(v & V)|(e & E)].
- subst r.
assert(Cut:prefix_target create_mark [] (creation_body second)=Some(creation_binding second))
by(destruct second;[exact create2_cut|exact create_cut]).
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u & last & Path & _).
destruct(before_mark_frame _ _ _ _ _ Path)as(z & Z & _).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl (Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in *.
destruct(before_mark_frame _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(state_frame pre=state_frame en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail0 & root0 & stack0 & _ & _ & hp1 & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(readable_same bs tx msg fence first pre en (eq_sym Eq) Good)as Le.
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(gc_body,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->state_frame t=state_frame mid))
as(o & Body & Flow & Throw).
{ destruct(find_sender en mid o Me Flow Body)as[(Back & ex & Failed)|Run].
- exfalso;refine(Fail pre ex _ (eq_trans (Throw ex Failed)(eq_trans Back(eq_sym Eq))) Setup).
destruct Out as[(e & E0 & Run0 & _)|(v & w & Run0 & _)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold active_child in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

End Loss.

Section Loss.
Context (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Theorem capture_creation (s h t:S) pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let d:=frame_call_state(before_selection s)pc in
reached Qz1d.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->mapped d ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack ((parent,cont)::tail) ->xinv parent cont tail l s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
readable_launcher bs tx msg fence first s ->
readable_creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached frame_iteration s frame_dispatch_call d ->reached frame_dispatch_call d (creation_body second)h ->
state_frame h=state_frame s ->evaluate(creation_body second,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) ->
capture_on_switch start d t parent lower.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Ret Lost cr Cur.
assert(Flow:((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)))by now left.
pose proof(reached_trans _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock (reached_return_time _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws & item & labels & _ & _ & _ & _ & Prefix & _).
destruct(proj1 Prefix)as(heap & Heap & _ & Hi & _).

pose proof(switch_no_refund s t parent bs pl rows n bo arr tx log buf address msg fence first lo
root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(switch_creation_sender bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l
Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(ex & ->)];[exact I|reflexivity]).
pose proof(creation_sender_cases_at s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb
D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq
(readable_same bs tx msg fence first s h Eq Fresh) Fl Safe Sender)as Cases.
destruct(watched_packet_split s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss & Witness)].
- exfalso.
destruct Hit as(pre & u & ls & rt & mid & o & ev & rec & x & ls' & z & val & last &
Exec & EqPre & Origin & Entry & At & Outcome & Setup & Body & InnerFlow & Act & Fr & Gap & St &
Caller & Visit & Read & Post & Tail & Exit & OldWatch & Warm & prior & ca & Cut & PriorLive & Hp &
Align & Room & Limit & LocalKey & Clear & Alloc & Key & Alive & Nonce & Reject).
destruct Setup as(e & c & _ & _ & Stack & Live0 & _).
pose proof(proj1 St)as(E & R & _);pose proof(proj1 Live0)as(E0 & R0 & _).
unfold active_child in E,E0;rewrite E in E0;injection E0 as <-.
rewrite R in R0;injection R0 as <-.
pose proof(proj1 Stack)as(A & B & _);pose proof(proj1(proj1 X))as(A0 & B0 & _).
unfold active_child in A,A0;rewrite A in A0;injection A0 as <-.
rewrite B in B0;injection B0 as <-.
apply Lost.
exact(switch_collision s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap
Nest X Heap Hi _ last ca o Nonce Reject).
- destruct(creation_published_buffer input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness Ret
root stack parent cont tail l Nest X)as(a & fp & cr0 & Reach & _ & C & _ & Pair & Ready & Keep).
rewrite Cur in C;injection C as <-;split;[exact Keep|].
split;[|exact Ready].
exact(record_at_exit_run start d t t cr _ _ _ Via Run eq_refl (Pair Run)).
Qed.
End Loss.
End Qz297e.

Module Qz297f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2978 Qz2977 Qz2857 Qz23c8 Qz23ca Qz2245 Qz223c Qz1f44 Qz243b Qz2248 Qz223e Qz2244 Qz1ca3 Qz3 Qz13ce Qz1b19 Qz1bf Qz46 Qz248 Qz113c Qz22 Qz45f Qz191 Qz17 Qz946 Qz13a3 Qz90 Qz1b00 Qz2ff Qz60f Qz7e Qz51 Qz1a3 Qz5 Qz1d Qz96d Qz162 Qz5f.
Import Qz2973.
Import Qzd8a Qz2972.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma capture_paid input ctxt s0 k lower (s d h t:S) f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body f)h ->reached frame_dispatch_call d(function_body f)h ->lower<=clock t ->
(f=guestFn_op_call \/f=guestFn_op_callcode) ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
(forall pre rr,evaluate(before_mark funds_mark(function_body f),h)=(rr,pre) ->launch_flow rr ->
quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->
(forall target u en,caller_path funds_mark target u (function_body f) h ->
reached(function_body f)h begin_generic en ->memory_globals en=memory_globals u ->
paid_addresses u en ->readable_launch_rows en) ->
evaluate(function_body f,h)=(r,t) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
(forall pre,evaluate(before_mark funds_mark(function_body f),h)=(None,pre) ->placed_frame_buffer pre ev) ->
capture_on_switch start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready Rows HRun Flow Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Stack:forall pre (en:S) rr,evaluate(before_mark funds_mark(function_body f),h)=(rr,pre) ->launch_flow rr ->
memory_globals pre=memory_globals en ->executing_stack_state en ev rec).
{ intros pre en rr Pre L Data.
apply(executing_stack_data pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):Qz1b00.owned_packet_cell s ev(ev+n2w 88)%w)as Own.
destruct(packet_scratch_shape s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_ & Hand & _).
destruct(reject_watch_seed s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls & Away & Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark funds_mark(function_body f),h)=(rr,pre) ->launch_flow rr ->
rejection_tail pre t ev ->capture_on_switch start d t ev lower).
{ intros pre rr Pre L Tail.
destruct(frozen_rejection s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi (Ready pre rr Pre L) Tail)as(K & E).
intro No;contradiction. }
assert(Ga:forall en mid rr,reached(function_body f)h begin_generic en ->
evaluate(begin_generic,en)=(rr,mid) ->guest_arenas en).
{ intros en mid rr R Eval.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Hit R) ltac:(lia)). }
destruct(funds_run h t f r ev (fun _=>True) Kind Flow HRun (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ exact(Reject t _ Early eq_refl (rejection_tail_same t ev)). }
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(function_body f)h begin_generic en ->guest_arenas en).
{ intros en Here;destruct(evaluate(begin_generic,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(funds_success f h t r ev Kind Mh Flow Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & (target0 & Path0) & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
intros _ cr Ct.
split.
2:{ pose proof(record_at_exit_run start d t mid cr _ _ _ (reached_trans _ _ _ _ _ _ LocalHit Reach) Call (f_equal memory Back) )as FromRun.
rewrite(f_equal globals Back:globals t=globals mid)in Ct.
destruct(published_buffer input ctxt s0 k lower en mid ev rec D Root (path_mapped _ _ _ _ Mh Reach)
Arena Fr Gap St (or_intror Live) U P Le Call cr Ct)as(Origin & ReadyChild & _).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(ready_operand_data mid t child cr (f_equal (@memory_globals _) Back) (ReadyChild child _)).
unfold active_child in ActiveChild|-*;now rewrite(f_equal globals Back:globals t=globals mid)in ActiveChild. }
refine(capture_frame d mid t ev cr lower (f_equal (@memory_globals _) Back) _).
refine(generic_capture input ctxt s0 k lower d en mid ev rec D Root (reached_trans _ _ _ _ _ _ LocalHit Reach)
(path_mapped _ _ _ _ Mh Reach) Arena Fr Gap St (or_intror Live) U P Le Call _ cr _).
- unfold placed_frame_buffer;rewrite <-(f_equal fst Mem:memory pre=memory en),<-(f_equal snd Mem:globals pre=globals en).
exact(Pl pre Run).
- rewrite(f_equal globals Back:globals t=globals mid)in Ct;exact Ct.
Qed.
End Qz297f.
