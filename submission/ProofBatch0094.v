From Candidate Require Import ProofBatch0089 ProofBatch0079 ProofBatch0093 ProofBatch0054 ProofBatch0000 ProofBatch0073 ProofBatch0080 ProofBatch0071 ProofBatch0053 ProofBatch0020 ProofBatch0047 ProofBatch0084 ProofBatch0046 ProofBatch0009 ProofBatch0018 ProofBatch0035 ProofBatch0001 ProofBatch0056 ProofBatch0045 ProofBatch0023 ProofBatch0042 ProofBatch0069 ProofBatch0014 ProofBatch0065 ProofBatch0015 ProofBatch0062 ProofBatch0057 ProofBatch0043 ProofBatch0013 ProofBatch0044 ProofBatch0086 ProofBatch0005 ProofBatch0075 ProofBatch0061 ProofBatch0038 ProofBatch0039 ProofBatch0066 ProofBatch0024 ProofBatch0004 ProofBatch0060 ProofBatch0055 ProofBatch0059 ProofBatch0033 ProofBatch0022 ProofBatch0034 ProofBatch0006 ProofBatch0007 ProofBatch0072 ProofBatch0083 ProofBatch0037 ProofBatch0064 ProofBatch0052 ProofBatch0028 ProofBatch0036 ProofBatch0063 ProofBatch0067 ProofBatch0077 ProofBatch0016 ProofBatch0082 ProofBatch0091 ProofBatch0092 ProofBatch0003 ProofBatch0078 ProofBatch0051 ProofBatch0088 ProofBatch0074 ProofBatch0058 ProofBatch0027 ProofBatch0030 ProofBatch0076 ProofBatch0012 ProofBatch0026 ProofBatch0041 ProofBatch0085 ProofBatch0011 ProofBatch0081 ProofBatch0049 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0070 ProofBatch0019 ProofBatch0025.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qck0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qati QpX Qa29 QaHn Qas QU QvM QDT QpG QoH QaE QiL QQ QazT QauB Qar Qxh.
Import QcP6 QdiW Qkz QkH Q0D QhR Qu2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem sstore_cache_post {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count ws item:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
mapped s ->G s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/storage_query_at s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
G t ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
G t /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros G builder Cache Placed Gap M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(selected_cache s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret ws item Cache Placed Gap RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & Saved) & Old & New).
pose proof(selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs)) State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact Gt|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,registered_storage_table registry p ->exists q,List.In q next /\table_address q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p (src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End Qck0.

Module Qcx7.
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
Import Q2A Qiq Qkz QcA QkH QhR Q4k Qu2 Qb6 QY QT Qah QU Qap Qak QjM QQ QcZ Qtp Qp6 QNi Qab Qai QjV Qaf QJ Qde Qaa QFE QaH QaQ QFu QN Qam QG Qad QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_placed_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l & r & Min & tab & _ & _ & _ & _ & Slot & Below & _).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QY.gas_cell in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qak.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qaa.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account_optional,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qcx7.

Module Qck1.
Import Qcb QcJ.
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
Import QQY QkH QhR QbLx Qcx7 Qu2 QpX QmN QaHn QEV QaL5 Qas QT QU Qap QpG QaE QQ QcZ Qtp Qp6 QSA Qab Qai QJ Qde Qac Qaa QN QG Qxh QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_set_storage).

Theorem sstore_placed_selection input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed s ws bs ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\cache_placed en ws bs /\
cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Work Placed Cache Run Time.
pose proof(path_mapped _ _ _ _ Map (Qaa.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qaa.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
destruct(optional_placed_cache input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Sys (Qaa.reached_trans _ _ _ _ _ _ Path At) U P Read ltac:(lia) Work ltac:(lia) target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg
(cache_frame_eq s account ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Entry Cache)
(cache_placed_eq s account ws bs Entry Placed))as(Pa & Ca).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(cache_placed_eq after x ws bs E Pa)|].
split;[exact(cache_frame_eq after x ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first E Ca)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End Qck1.

Module QcP7.
Import Qcb QcJ.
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
Import list.
Import pan_commonProps.
Import QQY QkH QhR Qb2u Qu2 QpX QmN QckZ Qck0 Qck1 QEV Q0D Qas QT QU Qap QpG QaE QQ Qai QJ Qde QhW QaQ QN QG Qad QdJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem set_storage_low_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->w2n target+20<=w2n bs ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed y ws bs ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\exists next,R z next /\cache_placed z ws bs /\
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first /\storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
destruct(low_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Position)as(Phase & Block).
destruct(sstore_placed_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Work Placed Cache Body Bound)
as(en & fin & hp & outer & registry & count & _ & Pe & Ce & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof(beacon_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above ltac:(lia) A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(sstore_cache_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T ltac:(intros;left;lia) Update Gf We)
as(_ & next & Wf & Pf & Cf & Gap).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(cache_placed_eq fin z ws bs Frame Pf)|].
split;[exact(cache_frame_eq fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End QcP7.

Module Qcas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qjr QT Qay Qce Qgg QgU QRI Qan QJ QN Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qbo8.
Theorem sstore_witness_floor {F}(s en:state 64 F)hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached (function_body guestFn_op_sstore) s after_storage_mark en ->
exists top,heap_ptr_at en top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C H Lim At.
assert(Check:excludes_site mem_init_mark after_memory_init (function_body guestFn_op_sstore)=true)by(vm_compute;reflexivity).
refine(runtime_heap_floor (function_body guestFn_op_sstore) s (w2n hp) C _ witness_read_mark witness_read_excluded
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) _ _ At eq_refl).
intros p u args R Here.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ C Check R)as Absent.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
End Qcas.

Module QcP8.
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
Import list.
Import pan_commonProps.
Import QQY QkH QhR Qu2 QpX QmN Q8F QaWH QaRQ QEV Q0D Qke Qas QY QT Qap QpG Qaq QaE Qeg QQ Qa7 Qtp QSA Qab Qai Qan QJ Qde Qaa QN Qa9 QG Qaz Qbv QdJ Qae.
Import QaSW Qad Qcas.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem sstore_placed_original input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Slab & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Ph
(fun a L H=>Slab a ltac:(lia) H))as Pc.
destruct(original_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep K88 ltac:(lia) PW Pc Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(Pz & next & Cz & GapZ & LocZ & Carry).
split;[exact Pz|exists next;split;[exact Cz|split;[exact GapZ|split;[exact LocZ|]]]].
intros base Hbase;apply(Carry base).
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.
End QcP8.

Module QcP9.
Import Qcb QcJ Qar QaEr.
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
Import list.
Import pan_commonProps.
Import QQY QkH QcPV QhR Qcaq Qu2 QpX QmN Q8F Qayh QaMB QbLy QaWH QaRQ QEV Q0D Qke Qas QY QT QU Qap QpG Qaq QaE Qeg QQ Qa7 Qtp QSA Qab Qai Qan QJ Qde QhW Qac Qaa QN Qa9 QG Qaz Qbv QdJ Qae.
Import QaSW Qad Qcas.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_placed_reads input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
read_indexes x bs tx ->cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(beacon_sstore_original input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(account_block_key_frame_k u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(original_index_key z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(read_indexes_state_frame x z bs tx (eq_sym Close) Ix)) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
destruct(get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ K88 ltac:(lia) PW (cache_placed_eq z c ws bs Close Pz) LocZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time)as(PlacedOut & nextOut & CacheOut & GapOut & LocOut & Second).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase X Clear FitX.
refine(Second base _ X (First base _ X Clear FitX) FitX).
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Original Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.
End QcP9.

Module QaJl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QpG Qri QaPP QaE Qv2 Qtd.
Open Scope N_scope.

 
Lemma storage_buffer_rows {F}(x:state 64 F) bs pl rows n bo arr tx floor log old key address builder msg fence first lo L:
w2n key+128<=w2n log+journal_bytes ->
floored_rows x bs pl rows n bo arr tx floor log old address builder msg fence first lo L ->
floored_rows x bs pl rows n bo arr tx floor log key address builder msg fence first lo L.
Proof.
intros Low (prior & (rn & Count & Cap & Dir & Rest) & Floor).
exists prior;split;[|exact Floor].
exists rn;refine(conj Count(conj Cap(conj _ Rest))).
destruct Dir as(hp & outer & members & Eq & Grow & Id & Live & History).
exists hp,outer,members;refine(conj Eq(conj Grow(conj Id(conj _ History)))).
destruct Live as(Ts & Slot & Base & Align & Heap & Fit & J & Capacity & Rows & Owned).
refine(conj Ts(conj Slot(conj Base(conj Align(conj Heap(conj Fit(conj J(conj Capacity(conj _ Owned))))))))).
destruct Rows as(Root & Limit & Each & Apart).
refine(conj Root(conj Limit(conj _ Apart))).
intros r I;destruct(Each r I)as(Tr & (Size & _) & Bound & Far).
exact(conj Tr(conj(conj Size(N.le_trans _ _ _ Low Bound))(conj Bound Far))).
Qed.
End QaJl.

Module Qb2y.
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
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QBm.
Import QL1.
Import Q0L Qmh.
Import QU Qaf Q7W Qb1E Qbx Qaa Qac.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Definition binds_storage_key(p:prog 64):=match p with Dec k One(Var Global g)_=>bool_decide(k=strlit "key") &&bool_decide(g=evm_key_name)|_=>false end.
Definition key_bound_code:=match normal_tail_target binds_storage_key [] opcode with Some(Dec _ _ _ q)=>q|_=>Skip end.
Definition storage_call_mark(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "set_storage")|_=>false end.
Definition storage_actual_args: list(exp 64):=[Var Local(strlit "target");Var Local(strlit "key");Var Local(strlit "new_value")].
Definition storage_call_tail:=Seq(Call(Some(None,None))(strlit "set_storage")storage_actual_args)
(Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0)))).
Lemma sstore_key_check:normal_tail_target binds_storage_key [] opcode=Some(Dec(strlit "key")One(Var Global evm_key_name)key_bound_code) /\
normal_tail_target storage_call_mark [strlit "key"] key_bound_code=Some storage_call_tail /\keeps_key evm_key_name key_after_init_calls opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qb2y.

Module Qcat.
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
Import list.
Import Qayh QT QU Qub QuH QlQ Qan QJ QN Qa9.
Import QkW Qt6 Qdv QaRQ QL1 Q0L Qb2y QHP Qaq QQ QY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_write_entry {F}(h x:state 64 F) ev cm target kb site args p ls rt:
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
p=function_body guestFn_set_storage /\
has_word(set_locals ls(dec_clock x))(strlit "addr")target /\
has_word(set_locals ls(dec_clock x))(strlit "key")kb.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell At Here En.
assert(T:has_word x(strlit "target")target).
{ destruct(first_mark_run original_binding (strlit "set_storage") opcode
original_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(sstore_target h mid ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell
(caller_path_lexical _ _ _ _ _ Prefix))as T.
unfold has_word;rewrite(lreach_lkeep (strlit "target") original_phrase _ _ _ ltac:(vm_compute;reflexivity)Rest);exact T. }
assert(K:has_word x(strlit "key")kb).
{ destruct(first_mark_run binds_storage_key (strlit "set_storage") opcode
(Dec(strlit "key")One(Var Global evm_key_name)key_bound_code) h x site args eq_refl At Here)as(mid & Prefix & Rest).
destruct evm_startup_checks as(_ & _ & Closed & _).
pose proof(proj2(lreach_keeps_key _ _ Closed _ _ _ _ (proj1 M)(proj2(proj2 sstore_key_check))
(caller_path_lexical _ _ _ _ _ Prefix)))as G.
apply lreach_dec_inv in Rest;destruct Rest as[[-> _]|(v & E & _ & Next)];[contradiction|].
change(FLOOKUP(globals mid)evm_key_name=Some v)in E;rewrite G in E;unfold evm_key_name in E;rewrite Kb in E;injection E as <-.
unfold has_word;rewrite(lreach_lkeep (strlit "key") key_bound_code _ _ _ ltac:(vm_compute;reflexivity)Next).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Args.
change(List.In args [storage_actual_args])in Args;destruct Args as[<-|[]].
destruct En as(vs & A & Look & _).
unfold has_word in T,K;cbn[storage_actual_args OPT_MMAP eval]in A;rewrite T,K in A.
destruct(FLOOKUP(locals x)(strlit "new_value"))as[value|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(lreach_code _ _ _ _ (proj1 M) At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
repeat split;reflexivity.
Qed.
End Qcat.

Module QdiX.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbp QKr QaKx QkF QT Qub QuH QgQ QlQ Qan Qac QkW QN Qa9.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Import Qayh Qa4x.
Definition write_calls f:=original_calls f ||
List.existsb(fun n=>bool_decide(f=n))
(List.map strlit ["get_storage_original";"get_storage";"credit_state_gas_refund";"charge_state_gas"]).
Definition write_branch(p:prog 64):=match p with
|Seq (Call _ f _) _=>bool_decide(f=strlit "set_storage")
|_=>false end.
Definition write_phrase:=Eval vm_compute in match first_mark_before_call write_branch (strlit "set_storage")
opcode with Some p=>p|None=>Skip end.
Local Example write_checked:contextual_prefix_check sstore_leaf write_branch write_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sstore_before_write {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=guest_table ->P(state_frame h) ->
(forall p,sstore_leaf p=true ->lexical_frame opcode h P p) ->
lexical_frame_calls opcode h P write_calls ->
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
P(state_frame x).
Proof.
intros C Init Leaf Calls At Here.
destruct(first_mark_run write_branch (strlit "set_storage") opcode
write_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h P sstore_leaf write_branch write_calls _ _ _ _ C
Leaf Calls Prefix write_checked (lr0 _ _) Init)as Ready.
unfold write_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- destruct(call_leaf _ _ _ _ _ Branch)as(_ & ->);exact Ready.
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QdiX.

Module QbLz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdiX QVz Qayh Qa4x QaDp Qbay Qke QT Qcn Qaq Qb5 QbC QHP QQ QcZ Qab Qan QJ Qac Qmg QN Qa9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem sstore_write_flow {F}(h t:state 64 F) ev (P:state 64 F->Prop) r lower site0 x0 args0:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,
(prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->P x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->P x0.
Proof.
intros M Ev Fr Frame Move Write Init Run Time At Here.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active L))Ev). }
apply(Frame (state_frame x0) x0 eq_refl).
refine(sstore_before_write h x0 P site0 args0 (proj1 M) (Frame h (state_frame h) eq_refl Init) _ _ At Here).
- intros q Check x z o L Body Normal Px.
assert(Flow:launch_flow o).
{ destruct o as[res|];[destruct res|];try exact Logic.I;try contradiction;
destruct q;cbn[sstore_leaf Qmg.neutral_statement]in Check;try discriminate Check;
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;repeat match type of Body with context[match ?x with _=>_ end]=>destruct x end;discriminate. }
exact(Frame z (state_frame z) eq_refl (Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(sstore_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)(Frame (state_frame x) x eq_refl Px))).
- intros site x f args body ls rt L Call Check En z v Body Pre.
apply(Frame z (state_frame z) eq_refl).
pose proof(Frame (state_frame x) x eq_refl Pre)as Px.
pose proof(lreach_reached _ _ _ _ L)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit Call En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Cases: (prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/f=strlit "get_storage") \/
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true).
{ unfold write_calls,original_calls in Check;repeat rewrite orb_true_iff in Check.
destruct Check as[[A|B]|C];[left;now left|apply bool_decide_spec in B;left;right;now left|].
apply List.existsb_exists in C;destruct C as(n & In & E);apply bool_decide_spec in E;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];[left;auto|left;auto|right;reflexivity|right;reflexivity]. }
destruct Cases as[Ok|Gas].
+ exact(Write site f args x body ls rt v z Ok L Call Px En Body ltac:(lia)).
+ exact(Move x z Mx (sstore_frame_call x z ev f args body ls rt _ Mx Fr (Active site x L) Gas En Body Logic.I) Px).
Qed.
End QbLz.

Module QcQa.
Import Qcb QcJ Qar QaEr.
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
Import list.
Import pan_commonProps.
Import QbCz QQY Q1j QkH QaEu QbhJ QhR QVz Qati Qu2 QpX QmN Qa61 Q8F QaN7 QaDp QaO6 QbLy QbV7 QcP8 QcP9 QaWH QEV Q0D QbCr QbLz QamO Qas QY QT Qqf Qcn QsQ Qap QpG Qaq Qlb QaE QHP Qeg QQ Qa7 Qtp Qab Qai Qan QJ Qde QhW Qaa QN Qa9 QG Qaz Qbv QdJ Qae.
Import QaSW Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem write_site_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx /\
cache_placed x0 ws bs /\exists next,
cache_prefix x0 ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg /\block_witness_forest h ws bs beg last).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & Hp & _ & Limit & BT & TF & FM & MF & FH & Bs & _).
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & W & _).
destruct Ph as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(forest_graph_frame h h ws bs beg last bound kinds live child Graph Bs _ W (fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(C:=fun u:state 64 HostMemory=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx /\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix & Px & row & Cx & Sx).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj (read_indexes_state_frame x y bs tx Eq Ix)
(conj (cache_placed_eq x y ws bs Eq Px) (ex_intro _ row(conj
(cache_frame_eq x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx) Sx)))))).
- intros x y Mx Op (Gx & Rx & Ix & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
2:{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl. }
exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z ->Inv z)
by(intros ((A & B) & F) Cz;exact(conj A(conj B(conj (F Ix) Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & L).
apply(Keep (conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)
as(Wz & _ & _ & _ & Cz).
split.
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(beacon_sstore_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
* exact(sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ apply Keep.
2:{ exact(sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia) Forest Gh Rh At Here En Body Bound)as(Post & CurIx & _);exact(conj Post CurIx).
Qed.
End QcQa.

Module QdiY.
Import Qar QaEr.
Import Qcb QcJ.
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
Import list.
Import pan_commonProps.
Import Qbaz QQY Q1j QkH QaEu QbhJ QhR QVz Qu2 QpX QmN QcP7 Qa61 Q8F Qayh QaMB QaN7 QaDp QaO6 QbLy QbV7 QcP8 QcP9 QaWH QaJl Qcat QEV Q0D QbCr QcQa Qke QamO Qas QY QT Qqf Qcn QsQ Qap QpG Qaq Qlb QaE Qa4 QHP Qeg QQ Qa7 Qtp Qab Qai QJ Qde QhW Qac Qaa QN Qa9 QG Qaz Qbv QdJ Qae.
Import QaSW Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
w2n target+20<=w2n bs ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\exists L,R t L /\cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Target LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
assert(Position:w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64))by now left.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg /\block_witness_forest h ws bs beg last).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & Hp & _ & Limit & BT & TF & FM & MF & FH & Bs & _).
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & W & _).
destruct Ph as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(forest_graph_frame h h ws bs beg last bound kinds live child Graph Bs _ W (fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(C:=fun (u:state 64 HostMemory) L=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\exists L,R u L /\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Good Time).
- intros x y Mx Op (Gx & L & Rx & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+ exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & L & Rx & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z items ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+ apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
+ apply W;right;lia.
+ apply W;left;destruct Order;lia. }

+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(beacon_sstore_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
* exact(sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(beacon_sstore_original input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz) Iu). }
apply Keep.
2:{ exact(sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia) Forest Gh Rh At Here En Body Bound)as(Post & CurIx & _);exact(conj Post CurIx).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(sstore_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Top Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(write_site_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(set_storage_low_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Target Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & next & Wz & Pz & Cz & Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End QdiY.

Module QbLA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QVz QT QaW Qvo Qaq Qb5 Qlb Qa4 QS0 QQ Qf2 Q51 QJ QN Qw3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qbay Qcu QdN Qii QiR QY QZ QaK QbL.
Lemma sstore_stack_cells_keep {F}(x z:state 64 F) ev rec:
globals z=globals x ->
(forall i,List.In i [8;16;232] ->gas_cell z ev i=gas_cell x ev i) ->
startup_stack x ev rec ->startup_stack z ev rec.
Proof.
intros G W (E & R & B & b & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[unfold empty_word;now rewrite G|]]].
exists b,sp,cap,fp,top;rewrite !W by(cbn;auto);rewrite G;auto 8.
Qed.

Lemma sstore_frame_stack {F}(x z:state 64 F) ev rec f args p ls rt r:
mapped x ->frame_record ev ->startup_stack x ev rec ->
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->startup_stack z ev rec.
Proof.
intros M Fr Live Name En Run Good.
pose proof Live as(Ev & Cur & Base & Pl).
pose proof(proj1 M)as C.
pose proof(proj1(sstore_frame_call x z ev f args p ls rt r M Fr Ev Name En Run Good))as G.
assert(Placed:placed_stack z ev ->startup_stack z ev rec).
{ intros P;split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[unfold empty_word;now rewrite G|exact P]]]. }
assert(Far:forall j,List.In j [8;16;232] ->forall i,List.In i [64;72;192] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ destruct Fr as(_ & Hi & _);change scratchEnd with 2965299200 in Hi.
intros j J i I Eq;apply(f_equal w2n)in Eq.
cbn[List.In]in J,I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply member_name_in in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En Qvo.pop_lookup)as ->.
exact(Placed(stack_pop_placed(set_locals ls(dec_clock x))z ev r M Fr Ev Pl Run Good)).
- exact(Placed(slot_helper_placed x z (strlit "charge_gas") args p ls rt ev r eq_refl M Ev Pl En Run)).
- exact(Placed(slot_helper_placed x z (strlit "pc_add") args p ls rt ev r eq_refl M Ev Pl En Run)).
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En credit_lookup)as ->.
destruct credit_writes_checked as(A & K & W).
refine(sstore_stack_cells_keep x z ev rec G _ Live);intros j J.
exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r C Ev A K W credit_cw Run _(Far j J)).
- pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En QS0.charge_lookup)as ->.
destruct state_charge_writes_checked as(A & K & W).
refine(sstore_stack_cells_keep x z ev rec G _ Live);intros j J.
exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r C Ev A K W charge_cw Run _(Far j J)).
Qed.
End QbLA.

Module Qb2z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbp Qa4x QaDp QbLA Qke QY QT QZ Qaq QaI QaC Qb5 Qa4 QbC Qvk QQ QcZ Qab QeM Qcu Qan QJ Qac Qag Qmg QN Qa9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_leaf_stack {F}(h x z:state 64 F) ev rec q r:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
sstore_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->startup_stack x ev rec ->startup_stack z ev rec.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow Live.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qag.read_only Qac.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
exact(startup_stack_data x z ev rec Eq Live).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(sstore_stack_cells_keep x z ev rec (proj2(store_keeps_bindings _ _ _ _ Run)) _ Live).
intros j J;unfold QY.gas_cell.
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Eq.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
apply(f_equal w2n)in Eq;cbn[List.In]in J.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem sstore_stack_flow {F}(h t:state 64 F) ev rec r lower:
mapped h ->frame_record ev ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros M Fr Write Init Run Good Time.
refine(mapped_lexical_check opcode h (fun u=>startup_stack u ev rec) sstore_leaf sstore_calls M _ _ _ sstore_checked r t Init Run _).
- intros x y Mx Eq D B;exact(startup_stack_data x y ev rec Eq).
- intros q Check x o z L Px Body Flow.
exact(sstore_leaf_stack h x z ev rec q o (proj1 M)(proj1 Px)Fr Check L Body Flow Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
exact(startup_stack_data x z ev rec Eq Px).
+ exact(sstore_frame_stack x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qb2z.

Module Qbb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbLA Qb2z Qan6 QY QT QsQ QZ Qaq Qlb Qa4 QQ Qa8 Qcu Qan QJ QN Qa9 Qaz Qbv.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition storage_table_writers:=List.map strlit ["warm_storage_key";"get_storage_original";"get_storage";"set_storage"].

Theorem sstore_stack_tables {F}(h t:state 64 F) ev rec r lower kb bs:
mapped h ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros M Fr Key Fit Room Sk Write Init Run Good Time.
refine(sstore_stack_flow h t ev rec r lower M Fr _ Init Run Good Time).
intros site f args x body ls rt v z W L Here Px En Body Bound.
assert(NoWrap:w2n(block_key_address bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) \/ startup_stack z ev rec).
{ destruct W as[<-|[<-|I]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C (Sk site x L) NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Px En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
refine(sstore_stack_cells_keep x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold gas_cell;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qbb7.

Module Qcx8.
Import Qcb QcJ Qar QaEr.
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
Import list.
Import pan_commonProps.
Import QbCz QkH QaEu QVz Qati QpX QmN Qa61 QaN7 QaDp QaO6 QbLy QbV7 QaWH QEV Q0D QbLz QamO Qas QY QT Qcn Qap QpG Qaq QaE QHP Qeg QQ Qa7 Qtp Qab Qai Qan QJ Qde QhW Qaa QN Qa9 QG Qaz Qbv QdJ Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_write_indexes input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl<=w2n ws ->
(exists beg last,88<=beg /\block_witness_forest h ws bs beg last) ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position Below Forest Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx).

refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh Ih)) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(read_indexes_state_frame x y bs tx Eq Ix))).
- intros x y Mx Op (Gx & Rx & Ix).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->Inv z)
by(intros ((A & B) & F);exact(conj A(conj B(F Ix)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|]].
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ apply Keep;destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & _);exact(conj Post Iwarm).
+ apply Keep;exact(beacon_sstore_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
+ apply Keep;destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Below Forest Gh Rh At Here En Body Bound)as(Post & CurIx & _);exact(conj Post CurIx).
Qed.
End Qcx8.

Module Qcx9.
Import QaJT QjM.
Import Qcb QcJ.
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

Import extra.
Import Qiq QQY Q1j QkH QbhJ QhR Qb2u QQo Qati Qu2 QaLk QpX QAg QmN Qazz Qcx4 Q8F Qb2w QcPY QbV7 QdiY QaWH QaJl QaHn Qbb7 QaRQ QaKD Qcat QEV Q0D Qrq Qcx8 QaL5 Qke QamO Qas QY QT Qah QL1 Qij QMJ Qazj QaxS Qap QpG QaU Qaq Qts QaE Q7W Qeg QQ QSA Qab Qai Qcu Qaf QcC QJ QaY QhW Qac Qag Qaa Q0L QN Qa9 QeP QG Qaz Qbv QdJ Qae.
Import QaSW Qad Qde.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem sstore_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->installed_key_before start pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
w2n target+20<=w2n bs ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
pose proof(cache_input_gap pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia) ltac:(lia) Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg /\block_witness_forest s ws bs beg last).
{ pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & W & _).
destruct Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(forest_graph_frame s s ws bs beg last bound kinds live child Graph Bs _ W (fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg & last & Lbeg & Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
exists L;exact(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
assert(Fh:block_witness_forest h ws bs beg last).
{ change(block_witness_forest (state_frame h) ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BK.
destruct(sstore_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BK Ch Sep OriginHead InputGap Position O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End)
as(Gy & L0 & Ry & Py & next & Cy & Sn & Locations & Carry).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}

assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
refine(sstore_stack_tables h y ev rec r lower kb bs Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px En Call Bound.
- destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call).
- destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Room Away Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in *.
exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
- pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap
(or_introl Position) Below (ex_intro _ beg(ex_intro _ last(conj Lbeg Fh))) Gh Rh At Here En Call Bound)
as(_ & _ & Stay).
exact(Stay rec Base Bs0 Px).
- pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
destruct(beacon_write_indexes input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap
(or_introl Position) Below (ex_intro _ beg(ex_intro _ last(conj Lbeg Fh))) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix).
destruct(sstore_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Room Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(low_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) (read_indexes_state_frame x c bs tx eq_refl Ix) Position)as(Phase & Block).
destruct(sstore_lookup input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
apply(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish)).
exact(selected_stack en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update).
Qed.

Theorem sstore_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->installed_key_before start pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
w2n target+20<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position (ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows) Gs Fetch Run.
destruct(sstore_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items D M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run)
as(L & Rt & Pt & next & Ct & GapT & Lt & _).
exists ws,next,L;exact(conj Work(conj PW(conj Pt(conj Lt(conj Ct(conj GapT Rt)))))).
Qed.
End Qcx9.

Module QbV8.
Import QjM.
Import Qcb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QFS QawR Qt9 QpX QAg QbyN Qas QT Qap Qq6 QaU QaK QaE QpV QQ QaS Qai QeI QJ Qaa QN QG Qaz QdJ.
Import QbQl Qrq QoH Qja QGJ Q0L QL1 Qk6.
Import Qcx9 QhW QY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Definition low_storage_operand {F}(s:state 64 F)(bs pl:word 64):=
forall ev,active_child s ev ->exists cm target,
w2n pl<=w2n cm /\w2n cm+40<=scratchStart /\
gas_cell s ev 112=Word cm /\gas_cell s cm 32=Word target /\w2n target+20<=w2n bs.

Theorem sstore_layout_step input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->installed_key_before start pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->low_storage_operand s bs pl ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Reads Older Above Packet Target Layout.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(Target ev E)as(cm & target & PC & Fit & Ptr & Cell & Where).
exact(sstore_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target D M Base Sys (reached_trans _ _ _ _ _ _ Path At) Time U P Sponge Nib (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Reads Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key PC Fit Ptr Cell Where Layout Before Fetch Call).
Qed.
End QbV8.

Module QcQb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QFS QawR Qt9 QpX QAg QbyN Qas QT Qap Qq6 QaU QaK QaE QpV QQ QaS Qai QeI QJ Qaa QN QG Qaz QdJ.
Import QbQl Qrq QoH Qja QGJ Q0L QL1 Qk6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Theorem sload_layout_step input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->installed_key_before start pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
storage_operand s bs tx pl ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target
(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(Target ev E)as(cm & target & PC & Fit & Ptr & Cell & Where).
assert(K:lookup_key s bs tx target).
{ destruct Where as[LowT|Known];[exact(low_lookup_key s bs pl rows n bo arr tx log _ msg fence first target (proj1 Ix) LowT)|exact Known]. }
pose proof(proj2(key_facts_of_lookup s bs tx target(proj2(proj2(proj1 Ix)))K))as Account.
destruct(sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys (reached_trans _ _ _ _ _ _ Path At) (ex_intro _ driver Path) Time U P Sponge Nib Early PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key Fit ltac:(right;lia) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(Rt & Pt & next & Ct & GapT & LocT & _).
exists ws,next,items;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT Rt)))))).
Qed.
End QcQb.

Module QcQc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG Qiq QcA QbG7 QFS QGN QOm QS7 Qas QT Qmt Qg1 Qah QC8 QU QL1 QaU Qbf QbM Qaq Qc5 Qmk Qb4 Qdi QbB QQ Qrk QaS QdL Qab QaB QeI Qcu Qaf QJ Qde Qac QSg QbdC Qaa Q0L QN Qam QG Qad Qdn.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import QbyQ QwH Qu2 Qrq QkH QEV Qaeb QaE QiE QxP.

Lemma priced_storage_layout {F}(start a b:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec (op:word 8):
mapped a ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->
(forall k,List.In k Qaeb.rollback_counter_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start b bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M Fr Low Gap St Price Fetch Body J Before After (ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
pose proof C as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in P;rewrite H in P;injection P;auto).
subst h.
destruct(priced_dispatch_footprint a b ev rec hp op Price Fetch M Fr Low Gap St H Max Body)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab a b ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(rows_heap_step a b hp hp bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact W]. }
split.
+ exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(cache_regions_frame a b hp hp ws item R (N.le_refl _) _ D B _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).
* intros c len q Seg Fit;apply W.
pose proof(cache_regions_fit a hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame a b bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
* apply Keys;cbn;tauto.
* apply Keys;cbn;tauto.
* intros q Cell;apply W;exact(lookup_layout_below a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Layout q Cell).
Qed.

Lemma bank_storage_layout {F}(start a b:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec (op:word 8):
mapped a ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->
extended_bank_byte(w2n op)=true ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start b bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M Fr Low Gap St Check Fetch Body.
exact(priced_storage_layout start a b bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op
M Fr Low Gap St (or_introl(bank_priced op Check)) Fetch Body (bank_counters a b op Check M Fetch Body)).
Qed.
End QcQc.

Module Qcya.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import QT QU QGu QC6 QaE Qlw QQ Qab QJ Qh4 QaGm Qauy Qbi QaH QbKy QN Qam Qar Qad Qd1 Qb0 Qae.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Theorem jdel_group {F} root(start s t:state 64 F)hp log target key n ret owns peers:
mapped start ->reached root start(function_body guestFn_jdel)s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
truncate_row s hp target ->has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top /\reusable_instance_group t top owns(target::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M At H Fit J Cap N Tr T K Group Ne Bounds Log Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(Bounds _ _ Log)as(_ & _ & Limit).
destruct(returning_jdel_writer_frame root start s t hp log (table_address target) key n ret
(path_mapped _ _ _ _ M At) H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap T K N At Run)
as[Same|(en & fin & rv & top & Visit & RunD & Frame & Te & Ke & Al & Span & Ge & De & Be & W)].
- exists hp;split;[unfold heap_ptr_at;rewrite(f_equal snd Same:globals t=globals s);exact H|].
split;[lia|split].
+ apply(runtime_group_data_frame s t hp hp _ _ Group (N.le_refl _) D B);intros;now rewrite(f_equal fst Same:memory t=memory s).
+ intros;now rewrite(f_equal fst Same:memory t=memory s).
- assert(Keep:forall q b len a,List.In q(target::peers) ->instance_segments q b len ->contained_word b len a ->
memory en a=memory s a).
{ intros q b len a I Seg Cell.
destruct(proj1 Group q I)as((Base & Width & Wide & Rep) & Away).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg).
specialize(Away _ _ _ _ Log Seg);apply W;unfold contained_word,segment_apart in *;lia. }
pose proof(runtime_group_data_frame s en hp top _ _ Group (proj1 Span) De Be Keep)as G.
pose proof(proj1(proj1 G target(or_introl eq_refl)))as Ready.
assert(TrE:truncate_row en top target).
{ apply(truncate_row_raise_bound en hp top target);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp target Tr De Be);intros b len a Sg Cell;exact(Keep target b len a (or_introl eq_refl) Sg Cell). }
pose proof(proj1(path_mapped _ _ _ _ M Visit))as Code.
pose proof(runtime_delete_writes en fin target top rv Ready Code Te RunD)as Del.
assert(Out:forall b len a,apart_from(fun c k=>c=b /\ k=len)target ->contained_word b len a ->memory t a=memory en a).
{ intros b len a Away Cell;rewrite(f_equal (@memory 64 _) Frame:memory t=memory fin).
apply Del;intros(c & k & Sg & C);specialize(Away b len c k (conj eq_refl eq_refl) Sg).
unfold contained_word,segment_apart in *;lia. }
exists top;split.
+ unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Frame:globals t=globals fin),
(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;tauto) Code RunD),Ge,!FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Bad];[reflexivity|exact(False_rect _ (Bad eq_refl))].
+ split;[exact(proj1 Span)|split].
* apply group_cons.
-- apply(runtime_group_data_frame s t hp top owns peers (group_sub s hp owns (target::peers) peers (fun q I=>or_intror I) Group) (proj1 Span) D B).
intros q b len a I Seg Cell;rewrite <-(Keep q b len a (or_intror I) Seg Cell).
apply(Out b len a);[|exact Cell].
intros c k d m [-> ->] Sg;exact(proj2 Group target q (or_introl eq_refl)(or_intror I)(Ne q I) b len d m Seg Sg).
-- destruct(linked_member_delete en fin top target rv Ready(proj2 TrE)Code Te RunD)as(Ct & Lt).
destruct Ready as(Base & Width & Wide & _).
exact(proj1(truncate_row_data fin t top target (f_equal (@memory 64 _) Frame)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame)(conj (conj Base(conj Width(conj Wide Ct))) Lt))).
-- exact(proj2(proj1 Group target(or_introl eq_refl))).
-- intros q I E;split;[exact(proj2 Group target q (or_introl eq_refl)(or_intror I) E)|
exact(proj2 Group q target (or_intror I)(or_introl eq_refl)(not_eq_sym E))].
* intros b len a Own Away Cell;transitivity(memory en a).
-- apply(Out b len a);[|exact Cell].
intros c k d m [-> ->] Sg;exact(proj2(proj1 Group target(or_introl eq_refl)) b len d m Own Sg).
-- pose proof(Bounds b len Own);apply W;unfold contained_word,segment_apart in *;lia.
Qed.
End Qcya.

Module QdiZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qcx6 Qiq Qkz QkH QhR Qcya Qcan Qa1X Q0D QEZ QY QT Qah QU QC6 Qyh QpG QaE QaD QQ Qab QJ QbK QauB QbPY QaH Q4Y QN Qam Qar QG Qaz QaJ Qad.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Import ListNotations.

Theorem transient_journal_cache {F}(start s t:state 64 F) tab ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
leaf_table_slot s tx 64 tab ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
cache_placed s ws bs ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
((exists value,has_word s(strlit "value")value /\reached QG.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(function_body guestFn_jdel)s /\evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K Slot (prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & _) & _) Placed Cache Gap RM Cases.
pose proof Lay as(H & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r & Sr & Tr & _).
assert(Ar:table_address r=tab)by(rewrite(proj2 Slot)in Sr;injection Sr;auto).
subst tab.
destruct(write_cache_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Placed Gap Ext Lay)as(Gr & Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 64 r Lay ltac:(cbn;tauto) Sr Tr)as Ir.
set(active:=(old++fresh)++warm)in *.
set(rest:=remove_address r active).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:reusable_instance_group s hp owns(r::(L++rest))).
{ apply(group_sub s hp owns(L++active));[|exact Gr].
intros q [<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(remove_spec _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->table_address r<>table_address q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I)))]. }
assert(Post:forall top row,heap_ptr_at t top ->w2n hp<=w2n top ->table_address row=table_address r ->
reusable_instance_group t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\table_address q=table_address m).
{ intros m I;destruct(classic(table_address m=table_address r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply remove_spec;auto|reflexivity]. }
assert(G:reusable_instance_group t top owns(L++row::rest)).
{ apply(group_sub t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
destruct(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L (row::rest) ws item kb L
Lay Cache Placed Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne)as(_ & P & C & _);exact(conj P C). }
destruct Cases as[(value & V & At & Run)|(At & Run)].
- assert(Query:storage_query_at s hp r(block_key_address bs)).
{ right;apply(rollback_sk_buffer_resident_query s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Ir).
destruct(bound_row_nth _ _ _ 7%nat (Build_record_table 64 52 56 8) Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(gas_cell s tx 64=Word(table_address q))in Val;rewrite Sr in Val;injection Val as A.
assert(Iq:List.In q(L++active))by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(E:r=q)by(eapply(reusable_address_unique s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(table_bytes r=52)in Width;lia. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(jset_group s t hp log r (block_key_address bs) value ret owns (L++rest) Ms H Fit J Cap Tr Query T K V Group Diff Bounds Log Run)
as(top & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top row Pt (proj1 Grow) Id Gt Keep (run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_jset,s)(proj1 Ms) eq_refl _ _ Run) Dom Byte).
- destruct(jdel_group QG.entry_call start s t hp log r (block_key_address bs) rn ret owns (L++rest) M At H Fit J Cap N Tr T K Group Diff Bounds Log Run)
as(top & Pt & Grow & Gt & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top r Pt Grow eq_refl Gt Keep (run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_jdel,s)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run) Dom Byte).
Qed.
End QdiZ.

Module Qdi0.
Import Qb2k Qaw.
Import Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QEV QY QT QU QBJ QsQ QpG Qlb QaE QaD QQ QcPt Qg9 Qaf Qan Qbo2 QJ Q4Y QN QG Qaz QaJ QcPu Qau Q6h.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Import Qbvx QdiZ QkH Qu2 QhR QQY Q0D QaH.
Theorem transient_tail_cache {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
(forall tab,gas_cell u tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
P u ->cache_placed u ws bs ->cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros args site P M At Kind Before Low After Key Floor Rows Placed Cache Gap Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
destruct(bound_row_nth _ _ _ 7%nat (Build_record_table 64 52 56 8) Tx eq_refl)as(q & _ & (Dom & _) & _).
set(en:=set_locals ls(dec_clock u))in *.
assert(SlotE:leaf_table_slot en tx 64 tab)by exact(conj Dom Slot).
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qg9.call_child _ _ _ _ _ _ _ Here En))as Visit.
assert(Back:cache_placed z ws bs /\cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed (empty_locals(set_locals(locals u)z)) ws bs /\
cache_prefix (empty_locals(set_locals(locals u)z)) ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros(Pz & Cz);split.
- exact(cache_placed_eq z (empty_locals(set_locals(locals u)z)) ws bs eq_refl Pz).
- exact(cache_frame_eq z (empty_locals(set_locals(locals u)z)) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz). }
apply Back.
refine(transient_journal_cache start en z tab v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K SlotE Inp (cache_placed_eq u en ws bs eq_refl Placed)
(cache_frame_eq u en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Gap _ _).
- destruct Kind as[->| ->].
+ pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
destruct(transient_journal_set_rows start en z tab val v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M Before Low After Visit Body T K V SlotE (Floor tab Slot) Inp)as((_ & (_ & _ & _ & _ & _ & RM & _) & _) & _);exact RM.
+ pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
destruct(owner_jdel_rows start en z 64 tab (block_key_address bs) v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia) Low Before After Visit Body T K ltac:(cbn;tauto) SlotE Inp (Floor tab Slot))as((_ & (_ & _ & _ & _ & _ & RM & _) & _) & _);exact RM.
- destruct Kind as[->| ->].
+ pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V);left;exists val;auto.
+ pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;auto.
Qed.
End Qdi0.

Module Qbo9.
Import QbhC QbLs Qcxz QaCe Qas Qbl Qbd.
Import Qaw.
Import Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbP Qbp QaA QEV QaCM Qa0G QaJU Qbvx Qdv QY QT QU Qn8 QcP QnM QpG QZ Qlr Qt6 Qlb QaE QQ Qa7 Qat Qab Qyb Qg9 QJ Qac Qaa QN Qa9 QG Qaz Qbv Qzn Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Definition beacon_pair_step {F}bs pl rows n bo arr tx log builder msg fence first(s t:state 64 F):Prop:=
forall buf cell dir lower packet last,builder=BuilderKeyBuffer buf ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet last in
let G:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
G s ->G t.

Import Qdi0 QkH QcA QQY QhR Qu2 Q0D Qdi QaH.
Import alignment.

Lemma cache_heap_step {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
cache_placed x ws bs ->cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at x hp ->heap_ptr_at y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
cache_placed y ws bs /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C P);intros;apply Keep;lia.
- split.
+ exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame x y hp stop ws item Ready (proj1 Bounds) (Keys (strlit "ws") ltac:(discriminate)) D B _).
intros base len a R W;apply Keep.
pose proof(cache_regions_fit x hp ws item Low Ready base len R);unfold contained_word in W;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds (Keys (strlit "bs") ltac:(discriminate)) (Keys (strlit "ts") ltac:(discriminate)) D B _).
intros a Cell;apply Keep;exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Theorem transient_cache {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret ws item kb:
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
(forall tab,gas_cell e tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
cache_placed e ws bs ->cache_prefix e ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P M0 At Order KeyGap After Sk Floor So Rows K88 Kbs Placed Cache Sep Run.
pose proof Order as(Early & _).
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qlb.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
assert(C2x:cache_prefix x2 ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(cache_prefix_frame e x2 ws item kb bs pl rows n bo arr tx log builder msg fence first Cache K88 Kbs Order
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) _);intros;apply W;assumption. }
assert(P2x:cache_placed x2 ws bs).
{ apply(cache_placed_slab e x2 ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed);intros;apply W;left;lia. }
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,gas_cell x2 tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab S;apply Floor;unfold gas_cell in *;rewrite W in S by(right;lia);exact S. }
set(Post:=fun u:state 64 F=>cache_placed u ws bs /\cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Eq (Px & Cx);exact(conj(cache_placed_eq x y ws bs Eq Px)(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx)). }
eapply(Move t2);[reflexivity|].
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(transient_tail_cache start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before Low After K2 F2 R2 P2x C2x Sep Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(F5:forall tab,gas_cell x5 tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab S;apply F2;unfold gas_cell in *;rewrite Keep in S by lia;exact S. }
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
assert(P2:heap_ptr_at x2 h).
{ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
assert(P5:heap_ptr_at x5 stop)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(cache_heap_step x2 x5 ws item kb bs pl rows n bo arr tx log builder msg fence first h stop
P2x C2x P2 P5 ltac:(unfold stop,heap_next;apply aligned_align) ltac:(lia) RestG (eq_trans D5 D4') (eq_trans B5 B4) Keep)as(P5x & C5x).
exact(transient_tail_cache start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before Low After K5 F5 R5 P5x C5x Sep Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qbo9.

Module Qck2.
Import Qaw Qbl QbT.
Import Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qhp QdV Qbp Qa4u QJf QVz QEV Qan6 Qbo4 QaEs QaRM QaLh QY QT QaW Qvo QpG QZ QbL Qaq QKO QaK Qlb QaE Qa4 Qls QQ Qa7 QPe QeK Qab QeM Qg9 Qcu QJ Qag Qmg QaL0 Qaa QN Qqy Qa9 QG Qw3 Qaz Qbv Qad Qae.
Import QaO4 QbhC QaCe Qby Qlj Qbd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qa1U QkH Q1j Qu2 QhR Q0D Qbo9 QEZ QQY.
Local Example tstore_stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem tstore_cache {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ev rec kb r ws item:
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let C:=fun x=>cache_placed x ws bs /\cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_cache_gap bs pl bo tx log msg fence L item ->C h ->
mapped start ->reached QG.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
startup_stack h ev rec ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
C t.
Proof.
intros Q Cache Kbs KW Sep InitCache M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Cache x /\Q x /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\startup_stack x ev rec).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B ((Px & Cx) & Rx & PairX & Slot & Current).
split.
{ split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;now rewrite(f_equal fst E:memory y=memory x).
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B _ Cx);
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
split;[|split].
2:{ refine(beacon_pair_then h x y bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(startup_stack_data x y ev rec E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(proj1 Out)].
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj InitCache(conj Rows(conj (beacon_pair_frame h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj (fun _ _=>eq_refl) Live)))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At ((Px & Cx) & Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
{ split.
- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply LowW;change(w2n heap_limit)with scratchStart in Max;lia.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x z _ _ D B LowW Cx).
+ intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))tstore_stack_ws f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At ((Px & Cx) & Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
{ split.
- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;pose proof(cache_slot_below_block x ws bs item (proj1 Cx) Px);lia.
- refine(cache_prefix_frame x z ws item kb bs pl rows n bo arr tx log builder msg fence first Cx Low Kbs Order G D B _).
intros;apply Words;assumption. }
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;subst builder.
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(beacon_key_buffer x z bs pl rows n bo arr tx log buf cell dir msg fence first lower owns kb 32
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) Pair RM ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_introl Kgap) _ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* apply(transient_stack x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At ((Px & Cx) & Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
pose proof(transient_stack x z ev rec Fr Current (transient_frame_keys x z args b ls rt o C En Body)
(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qqy.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qlb.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qg9.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split.
{ exact(transient_cache start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret ws item kb
M0 (reached_child _ _ _ _ _ _ Hit(Qg9.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)
Low Kbs (cache_placed_eq x en ws bs eq_refl Px) (cache_frame_eq x en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep Body). }
split;[exact Rz|split].
+ exact(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_then x en z bs pl rows n bo arr tx log builder msg fence first (beacon_pair_frame x en bs pl rows n bo arr tx log builder msg fence first eq_refl) PairEn)).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qck2.

Module QcQd.
Import Qaz.
Import QkA.
Import Qam.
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
Import Qazz QEV Qa1U QY QT Qah QL1 QMJ QBi Qazj QaxS Qvo QAe Qq6 QpG QaU QZ Qaq Qaso Qts QaE Q7W QQ QbO Qab Qai QeI Qcu Qaf QcC QJ Qag Qaa Q0L QN QG QaJ Qgz QaxT.
Import QaO4 Qbo4.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Import Qck2 QQY QkH Q1j Qu2 QhR Qrq Qiq QeP Qas.

Theorem tstore_layout_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lim Live Fields K0s Kpl PL
(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows) Fetch Run.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as <-;rename K0s into Key.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Post:=cache_placed t ws bs /\cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & Qt & St);destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(Pt & Ct).
exists ws,cache,items;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Sep Rt)))))). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
destruct(tstore_rows start h y bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ev rec kb r
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & Py & Saved & St).
split;[exact Ry|split;[|exact St]].
destruct(tstore_cache start h y bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ev rec kb r ws cache
ltac:(lia) ltac:(lia) Sep (conj (cache_placed_eq s h ws bs Eq Placed) (cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)as(Py0 & Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
-
exact(cache_prefix_data ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QcQd.

Module QaZq.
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
Import Qaeb QbhD QaOZ QaHm QbCn Qr1 QnM QG5 Qq6 QpG QaE Qlj QN Qad.
Import QbPZ Qaz.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Definition sk_safe (bs log a:word 64):=
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+64<=w2n a.

Theorem beacon_interval_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp a,heap_ptr_at s hp ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->sk_safe bs log a ->memory t a=memory s a) ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After G J D B W Rows.
assert(Live:rollback_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
{ apply(floored_live_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
destruct Rows as(prior & (rn & State) & Bound);exists prior;split;[exists rn,L;exact State|exact Bound]. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Keep:forall a,wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;apply(W hp a H).
- exact(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) I).
- exact(wit_below s bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a Before After Live H I).
- intros Low High;exact(rollback_footprint_sk_buffer s bs pl rows n bo arr tx log builder msg fence first kbuf a RM Low High ltac:(lia) I). }
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).
destruct(wfootprint_tables s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(apply G;cbn;tauto) ltac:(apply G;cbn;tauto) RM Ext)as((top & old' & fresh' & warm' & New) & Et).
pose proof(heap_fold t hp top Pt(proj1 New))as E;subst top.
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New (N.le_refl _) After D B _ _ _ Et _ _).
- intros key In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first [apply J;cbn;tauto|apply G;cbn;tauto].
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QaZq.

Module QaRR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qsm QMf QbP Qpz Qa3 Qb8 QY QT Qah QaU QZ Qaq QaK Qbb Qdi QQ QbO Qea Qab Qcu Qaf QJ Qlj QmR Qaip Qbi QN Qam QG Qw3 QaJ QkS Qad Q9S Qbe QaR Qae.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Parameters.

Definition outside_ancestor (bs a:word 64):=w2n a<w2n bs+56 \/w2n bs+72<=w2n a.
Theorem ancestor_sparse_dispatch {F}(start s t:state 64 F) ev rec op bs:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->ancestor_dispatch_check op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,outside_ancestor bs a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Check Fetch Fr Rec Gap St Bs Lb Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(dispatch_frame_hole s t ev rec _(outside_ancestor bs)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>catalog_hole s x ev rec(outside_ancestor bs)).
intros z r Run Good.
refine(checked_opcode_effects frame_dispatch_call s P
(fun x y D0 _ _=>catalog_hole_data s x y ev rec(outside_ancestor bs)D0)ancestor_boundary _ Ms 5 op
(dispatch_entry s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
apply orb_true_iff in B as[Basic|Action].
- destruct(stack_call_catalog_observation frame_dispatch_call s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Action;subst f.
pose proof(path_code _ _(proj1 Ms)_ _ Visit)as C.
assert(Dd:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en u _ C Body). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
pose proof(ancestor_return_word_frame en u bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Body)as(G & _).
assert(Keep:forall a,w2n bs+72<=w2n a ->memory u a=memory x a)by(intros a A;exact(proj2(ancestor_return_word_frame en u bs off a ret Bx Of Bound(or_intror A)Body))).
assert(Field:forall off0,off0<=232 ->gas_cell u ev off0=gas_cell x ev off0).
{ intros off0 H;unfold gas_cell;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(proj2(ancestor_return_word_frame en u bs off a ret Bx Of Bound A Body))(Wx a A Bnd)).
Qed.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaw Qsm QMf QbP Qpz Qa3 Qb8 QY QT Qah QaU QZ Qaq QaK Qbb Qdi QQ QbO Qea Qab Qcu Qaf QJ Qlj QmR Qaip Qbi QN Qam QG Qw3 QaJ QkS Qad Q9S Qbe QaR Qae.
Open Scope N_scope.


Lemma ancestor_lookup_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros (H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Stop Al Span BG TG Dom Byte Keep.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- assert(Fields:forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)).
{ intros row In;unfold gas_cell;apply Keep.
- unfold outside_ancestor;rewrite frame_slot_offset by(pose proof(w2n_lt hp);pose proof(planned_offsets 56 block_rows eq_refl)as Off;apply in_app_or in In as[Old|[<-|[]]];[specialize(Off row Old);lia|change(record_offset account_index_table)with 72;lia]).
apply in_app_or in In as[Old|[<-|[]]];[left;pose proof(planned_offsets 56 block_rows eq_refl row Old);lia|right;change(record_offset account_index_table)with 72;lia].
- assert(record_offset row<=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);lia|reflexivity]).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _ (or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;[right;lia|lia]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;[right;lia|lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
destruct(proj1 Gr r I)as(Ready & Away).
assert(Pfx:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(table_segment_above_block s hp r bs b len Ready Seg (Away _ _ _ _ Pfx Seg)).
destruct Ready as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & End).
unfold contained_word in Word;apply Keep;[right;lia|lia].
Qed.
End QaRR.

Module QbmC.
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
Import Qaeb QbhD QaOZ QaHm QbCn Qr1 QnM QG5 Qq6 QpG QaE Qlj QN Qad.
Import QbPZ Qaz.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.





Import QaRR Qbi Qdi QaH QvM QEh Qaw Qam Qar.

Lemma ancestor_counter:counter_route(n2w 64)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma ancestor_group_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder fence first hp group:
reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log builder fence first)group ->
(forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
forall r b len a,List.In r group ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros Group W r b len a I Seg [Lo Hi].
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp group r b len Group I Seg).
destruct(proj1(proj1 Group r I))as(Base & _ & Stride & Ready).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Seg).
apply W;[right;lia|lia].
Qed.

Theorem ancestor_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp old fresh warm:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After G J Dom Byt W Lay Layt Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _).
pose proof(proj1 Layt)as Pt.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
pose proof(ancestor_group_words s t bs pl rows n bo arr tx log builder fence first hp _ Gr W)as Keep.
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old fresh warm L
Rows Lay Layt (N.le_refl _) After Dom Byt _ _ _ _ _ _).
- intros key In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first [apply J;cbn;tauto|apply G;cbn;tauto].
- intros a [Lo Hi];apply W;[right;lia|lia].
- intros a [Lo Hi];apply W;[right;lia|lia].
- assert(Gt:reusable_instance_group t hp(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm))
by exact(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byt Keep).
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t hp hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t hp x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t hp x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ hp hp o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ hp hp f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ hp hp w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
- intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
exact(Keep r b len a (in_or_app _ _ _(or_intror InR)) Seg C).
- intros r I b len a Seg C;exact(Keep r b len a (in_or_app _ _ _(or_introl I)) Seg C).
Qed.
End QbmC.

Module QcQe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG Qiq QcA QbG7 QFS QGN QOm QS7 Qas QT Qmt Qg1 Qah QC8 QU QL1 QaU Qbf QbM Qaq Qc5 Qmk Qb4 Qdi QbB QQ Qrk QaS QdL Qab QaB QeI Qcu Qaf QJ Qde Qac QSg QbdC Qaa Q0L QN Qam QG Qad Qdn.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import QbyQ QwH Qu2 Qrq QkH QEV Qaeb QaE QiE QxP.

Import QaZq QEZ Q8F Qaw QfB Qar Qlj Qv9.
Import QaRR QbmC QMf.
Lemma blockhash_storage_layout {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M0 Site Fetch Fr Lo Gap Stack Call Before After (ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(cache_slot_below_block s ws bs item (proj1 C) Placed)as(_ & Span).
pose proof C as((h & H0 & A0 & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & _).
assert(h=hp)by(unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0;auto).
subst h.
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia) Call)
as(St & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch ancestor_counter Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B D;apply Mem;[exact B|lia]).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).
pose proof(ancestor_lookup_layout s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm
Lay Pt A (conj(N.le_refl _)Max) ltac:(apply G;cbn;tauto) ltac:(apply G;cbn;tauto) Dom Byte W)as Post.
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first C Placed).
intros;apply W;[left|];lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
exact(ancestor_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Ls hp old fresh warm
Before After G J Dom Byte W Lay Post Rows). }
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L _)))).
refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call).
* intros c len q Seg Fit;apply W.
-- unfold contained_word,outside_ancestor in *;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(Loc c len Seg)as[Pair|High];lia.
-- pose proof(cache_regions_fit s hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;exact(conj Post Sep).
Qed.
End QcQe.

Module Qdi1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG Qiq QcA QbG7 QFS QGN QOm QS7 Qas QT Qmt Qg1 Qah QC8 QU QL1 QaU Qbf QbM Qaq Qc5 Qmk Qb4 Qdi QbB QQ Qrk QaS QdL Qab QaB QeI Qcu Qaf QJ Qde Qac QSg QbdC Qaa Q0L QN Qam QG Qad Qdn.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import QbyQ QwH Qu2 Qrq QkH QEV Qaeb QaE QiE QxP.

Import QaZq QEZ Q8F Qaw QfB Qar Qlj Qv9 Qaz.
Lemma interval_storage_layout {F}(start a b:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped a ->w2n pl+64<=w2n bs ->
evaluate(frame_dispatch_call,a)=(None,b) ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
(forall hp q,heap_ptr_at a hp ->w2n pl<=w2n q ->w2n q+8<=w2n hp ->sk_safe bs log q ->memory b q=memory a q) ->
(forall k,List.In k Qaeb.rollback_counter_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start b bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M PL Body Keys W J Before After (ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
pose proof C as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in P;rewrite H in P;injection P;auto).
subst h.
pose proof(cache_slot_below_block a ws bs item (proj1 C) Placed)as(_ & Span).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab a b ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first C Placed).
intros;apply(W hp _ H);unfold sk_safe;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(beacon_interval_rows a b bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo Ls Before After Keys J D B _ Rows).
intros top q Ptr I Z S;apply(W top q Ptr);lia || assumption. }
split.
+ exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(cache_regions_frame a b hp hp ws item R (N.le_refl _) _ D B _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).
* intros c len q Seg Fit;apply(W hp q H);
pose proof(cache_regions_fit a hp ws item L R c len Seg)as(_ & _ & End);
unfold contained_word in Fit;unfold sk_safe;destruct Seg as[(-> & ->)|Seg];try lia;
destruct(Loc c len Seg)as[Pair|High];lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame a b bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
* apply Keys;cbn;tauto.
* apply Keys;cbn;tauto.
* intros q Cell;apply(W hp q H).
-- pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
-- exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
-- intros K1 K2.
destruct Cell as[I|[I|[I|(r & c & len & I & Seg & Fq)]]];unfold contained_word in *;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Key:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first (block_key_address bs) 64)
by(left;apply QfB.active_key_region).
specialize(Away _ _ c len Key Seg);unfold segment_apart in Away;lia.
Qed.
End Qdi1.

Module Qcau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG Qanl Qamp Q5q QVE Qiq QcA QkH QtH QOm Qas Qah Qav QL1 QaU Qwu QhN Qv9 Qdi QQ Qab QjV QrQ QJ Qde Qac Q0L QN Qam QG Qad Qae Qdn.
Import QeP Qlj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.


Example dispatch_digit_observer:digit_observer_checked invokes_dispatch=true.
Proof. vm_compute;reflexivity. Qed.

Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).


Import ListNotations.
Lemma cache_dispatch_frame (a b:state 64 F):
mapped a ->evaluate(frame_dispatch_call,a)=(None,b) ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
(forall kb ws item hp old fresh warm,
FLOOKUP(globals a)evm_key_name=Some(ValWord kb) ->
witness_cache_after_workspaces start ws ->
cache_prefix (state_frame a) ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
witness_storage_cache (state_frame a) hp ws item ->
runtime_lookup_layout (state_frame a) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
forall q,w2n q+8<=w2n hp ->
((exists c len,cache_regions ws item c len /\contained_word c len q) \/
lookup_layout_cell bs tx msg (List.app (List.app old fresh) warm) q) ->memory b q=memory a q) ->
C a ->C b.
Proof.
intros M Body Keys Keep Cache kb Key.
assert(K:FLOOKUP(globals a)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
pose proof Input as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & _).
assert(h=hp)by(change(heap_ptr_at a h)in H;change(heap_ptr_at a hp)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P;auto).
subst h.
specialize(Keep kb ws item hp old fresh warm K Work Input R Layout).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(cache_regions_frame (state_frame a)(state_frame b) hp hp ws item R (N.le_refl _) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).
+ intros c len q Seg Fit;apply Keep;[|left;exists c,len;auto].
pose proof(cache_regions_fit (state_frame a) hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame (state_frame a)(state_frame b) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Cell;apply Keep;[|now right];exact(lookup_layout_below (state_frame a) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Layout q Cell).
Qed.


End Cache.

Section Initialized.
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation C:=(fun start x:state 64 HostMemory.HostMemory=>sload_head_cache start (state_frame x) bs pl rows n bo arr tx log builder msg fence first).
Lemma arithmetic_cache input ctxt s0 k s t op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->evaluate(frame_dispatch_call,s)=(None,t) ->C start s ->C start t.
Proof.
intros D start M Site Check Fetch Warm Call.
destruct Warm as(ev & rec & a & b & Fr & Lo & Gap & St & Tables & _).
destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(block & ws & B & Wk & Fit).
pose proof Tables as(hp & old & fresh & warm & H & Al & Max & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in B;injection B as <-.
assert(Keep:(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+ exact(proj2(arith_interval_dispatch input ctxt s0 k s t ev rec _ ws D Site
(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C) Fetch Fr Lo Gap St Wk Call)).
+ exact(proj2(arith_interval_dispatch2 input ctxt s0 k s t ev rec _ ws D Site
(proj1(arith2_byte_checks _ C)) Fetch Fr Lo Gap St Wk Call)). }
destruct Keep as(Keys & Mem).

destruct(reached_digit_workspace start s invokes_dispatch frame_dispatch_call M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) dispatch_digit_observer eq_refl Site)as(d & Origin & K & _).
rewrite Wk in K;injection K as <-.
refine(cache_dispatch_frame start bs pl rows n bo arr tx log buf msg fence first s t (path_mapped _ _ _ _ M Site) Call (fun key I=>Keys key (in_or_app _ _ _ (or_introl I))) _).
intros kb world item top olds new hot _ (_ & _ & (digits & Ptr & Room) & _) _ Cache Layout q End Cell.
unfold heap_ptr_at in Ptr,Origin;rewrite Origin in Ptr;injection Ptr as <-.
pose proof Layout as(_ & _ & Cap & _);change(w2n heap_limit)with scratchStart in Cap.
apply Mem;[|lia].
destruct Cell as[(c & len & Seg & Cell)|Cell].
- unfold contained_word in Cell;destruct Seg as[(-> & _)|Seg];[lia|].
destruct Cache as(_ & _ & _ & Before & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia.
- pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
Qed.
End Initialized.
End Qcau.

Module QaZr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qanl Qamp Q5q QVE Qcau Qaeb QtH Qby Qd4 Qah Qav QaU Qwu QhN QQ Qab QeI Qcu QrQ QJ Qlj QN Qkd QwS QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.



Local Example dispatch_storage_index:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Lemma arithmetic_counters (op:word 8):read_arithmetic op ->counter_route(w2w op)=true.
Proof.
unfold w2w;intros [[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

Lemma arithmetic_interval input ctxt s0 k s t op pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start frame_dispatch_call s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
digit_workspace_before start pl ->driver_stack_placed s ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
(forall key,List.In key Qaeb.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start M Site Check Fetch Call Low (ev & rec & Fr & Lo & Gap & St).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(reached_digit_workspace start s invokes_dispatch frame_dispatch_call M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) dispatch_digit_observer eq_refl Site)as(ws & Origin & Wk & _).
specialize(Low ws Origin).
assert(Keep:startup_stack t ev rec /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+ exact(arith_interval_dispatch input ctxt s0 k s t ev rec _ ws D Site
(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C) Fetch Fr Lo Gap St Wk Call).
+ exact(arith_interval_dispatch2 input ctxt s0 k s t ev rec _ ws D Site
(proj1(arith2_byte_checks _ C)) Fetch Fr Lo Gap St Wk Call). }
destruct Keep as(Stack & Keys & Mem).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack)))|split;[exact Keys|split]].
- exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(frame_dispatch_call,s)(proj1 Ms)dispatch_storage_index _ _ Call).
- split;[exact(dispatch_counter_frame s t _ Ms Fetch (arithmetic_counters op Check) Call)|].
intros;apply Mem;lia.
Qed.
End QaZr.

Module Qb2A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QfB QmG Qcau QOm Qas Qah QaU Qak Qbb Qaso Qts QSZ Qv9 QQ QbO Qab QJ Qac QN Qam QG Qaz Qbv Qek Q9S Qae.
Import QeP Qlj.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qazz QEV Qa1U QY QT Qah QL1 QMJ QBi Qazj QaxS Qvo QAe Qq6 QpG QaU QZ Qaq Qaso Qts QaE Q7W QQ QbO Qab Qai QeI Qcu Qaf QcC QJ Qag Qaa Q0L QN QG QaJ Qgz QaxT.
Import QaO4 Qbo4.

Import QaZq Qaeb QAg Qby QwS Qd4 Qav QaQ QSZ.
Local Example tload_index:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Example tload_counter:counter_route(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem beacon_tload_interval input ctxt s0 k sys s t bs pl tx msg fence first owns log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
installed_key_before start pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
(forall key,List.In key Qaeb.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->sk_safe bs log a ->memory t a=memory s a.
Proof.
intros D start main M Sys Path Fetch Call KeyFloor PL KeyGap
(hp & old & fresh & warm & Ptr & A & Top & BT & TF & FM & MF & FH & Bs & Ts & _) (ev & rec & Fe & LowR & Gap & St).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Qav.declaration_base guestAst _ s0 D)as Base.
change(w2n hp<=scratchStart)in Top.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).
assert(Fresh:reached QG.entry_call start QcC.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys QcC.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
specialize(KeyFloor kb Init).
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fe LowR Gap St Key Sk ltac:(lia) ltac:(lia) Call)as(Stack & Keys & W).
split;[exists ev,rec;exact(conj Fe(conj LowR(conj Gap Stack)))|split;[exact Keys|split]].
- exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(frame_dispatch_call,s)(proj1 Ms)tload_index _ _ Call).
- split;[exact(dispatch_counter_frame s t _ Ms Fetch tload_counter Call)|].
intros a X Y Safe;specialize(Safe Ok1 KeyGap);apply W;[unfold tload_keep;lia|exact Y].
Qed.

Import QtH QaZr Qkd.
Theorem beacon_read_interval input ctxt s0 k sys s t (op:word 8) bs pl tx msg fence first owns log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
(read_arithmetic op \/w2n op=92) ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
digit_workspace_before start pl ->installed_key_before start pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
(forall key,List.In key Qaeb.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->sk_safe bs log a ->memory t a=memory s a.
Proof.
intros D start main M Sys Path Kind Fetch Call Digits KeyFloor PL KeyGap Tables Stack.
destruct Kind as[Ar|Code].
- destruct(arithmetic_interval input ctxt s0 k s t op pl D M (reached_trans _ _ _ _ _ _ Sys Path)
Ar Fetch Call Digits Stack)as(St & G & I & J & W).
exact(conj St(conj G(conj I(conj J(fun a L H _=>W a L H))))).
- unfold w2w in Fetch;rewrite Code in Fetch.
exact(beacon_tload_interval input ctxt s0 k sys s t bs pl tx msg fence first owns log
D M Sys Path Fetch Call KeyFloor PL KeyGap Tables Stack).
Qed.
End Qb2A.

Module QbCA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaeb QsK QgR Qtk Qby Qd4 QT Qah Qav Qdo Qap QaU QbM QaK Qct QeE QHc Qb4 QbB QQ QaS QbO Qab Qai Qdy QeI QJ QaY Qac Qlj Qaa QN QwS QG Qaqk Qyl Qad Qax Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.






Example memory_route_keys:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true /\
keeps_key(builder_index_name false)after_builder_name frame_dispatch_call=true /\
keeps_key(strlit "bal_accounts")after_builder_name frame_dispatch_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma memory_route_counter {F}(s:state 64 F) v:
read_memory_code s v ->counter_route(n2w v)=true.
Proof.
intros [->|[([->|[->|[->| ->]]] & _)|[->|[([|] & ->)|([->| ->] & _)]]]];vm_compute;reflexivity.
Qed.
End QbCA.

Module QcQf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QFS QawR Qt9 QpX QAg QbyN Qas QT Qap Qq6 QaU QaK QaE QpV QQ QaS Qai QeI QJ Qaa QN QG Qaz QdJ.
Import QbQl Qrq QoH Qja QGJ Q0L QL1 Qk6.
Import Qcx9 QhW QY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Import Qdi1 Qb2A QbCA QsK Qaeb QtH Qkd Qaw QaH QHc Qlj Qby Qyl Qah Qd4 Qad Qab Qtk Qae.
Theorem read_layout_step input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->digit_workspace_before start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->installed_key_before start pl ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
((read_arithmetic op \/w2n op=92) \/read_memory_code s (w2n op)) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding (Ix & (child & r & a & b & Fr & Lo & Gap & St & Links) & _)
Sponge Digits PL B After KeyGap Early Fetch Call Kind Layout.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Ix))as Tables.
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Max & _).
destruct Kind as[Ar|Mem].
- destruct(beacon_read_interval input ctxt s0 k sys s t op bs pl tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) log D M Sys Visit Ar Fetch Call Digits Early PL KeyGap Tables
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Lo(conj Gap(proj1(proj1 X))))))))as(_ & Keys & _ & J & W).
refine(interval_storage_layout start s t bs pl rows n bo arr tx log buf address msg fence first lo kb Ms PL Call Keys _ J B After Layout).
intros h q H L Upper Safe;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(W q L (N.le_trans _ _ _ Upper Max) Safe).
- destruct(memory_read_interval input ctxt s0 k s t (w2n op) ev rec hp D Site Mem (keccak_ready_at_dispatch start s M Base Site)
Ms Arena (proj1 X) Buf Fetch Fr Lo Gap Ptr Max Call)as(_ & Keys & W).
refine(interval_storage_layout start s t bs pl rows n bo arr tx log buf address msg fence first lo kb Ms PL Call _ _
(dispatch_counter_frame s t _ Ms Fetch (memory_route_counter s (w2n op) Mem) Call) B After Layout).
+ destruct memory_route_keys as(KT & KF & KA).
intros key I;apply List.in_app_iff in I as[I|[<-|[<-|[]]]].
* exact(Keys key I).
* exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(frame_dispatch_call,s)(proj1 Ms)KA _ _ Call).
* exact(run_keeps_key _ _ (proj1 system_account_index_name)(frame_dispatch_call,s)(proj1 Ms)KF _ _ Call).
+ intros h q H L Upper Safe;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
apply W;lia.
Qed.
End QcQf.

Module Qck3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaeb QMy QbyQ QauH QaW Qee Qfd QxP QaU Qaq QaK Qa4 Qql QQ QbO Qbyx QaO QeI Qcu Qac QN Qsx QaF.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.

Local Opaque opcode_bytes.

Import SourceSemantics.
Import ListNotations.



Lemma priced_dispatch_counters {F}(s t:state 64 F) ev rec (op:word 8):
mapped s ->frame_record ev ->startup_stack s ev rec ->
priced_stack_at s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall key,List.In key Qaeb.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fr St [StaticPrice|Case] Fetch Call.
{ pose proof Call as Run.
destruct StaticPrice as[Static|[Push|[Swap|[Data|[([|] & E)|([|] & E)]]]]].
{ exact(stack_rollback_globals s t _ 3 M Fetch Static Run). }
{ exact(dispatch_counter_frame s t _ M Fetch (push_counter_route _ Push) Run). }
all: apply(dispatch_counter_frame s t _ M Fetch);[apply counter_route_tail;unfold jump_byte,extended_swap_byte in *;lia|exact Run].
}
intros key In.
assert(Keep:forall z r,evaluate(dispatcher,dispatch_entry s(w2w op))=(r,z) ->finish_or_error r ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Run Good.
destruct Case as[Early|(e & Active & Short)].
{ now rewrite(f_equal (@globals 64 F)(early_unchanged s z op r Early M Run Good):globals z=globals s). }
unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
set(en:=dispatch_entry s(w2w op))in *.
set(Q:=fun x:state 64 F=>startup_stack x ev rec /\globals x=globals s).
assert(Act:Q z).
{ refine(short_operand_dispatch ev rec Q (fun x H=>proj1 H) _ _ en z (w2w op) r Short eq_refl M Fr
(conj St eq_refl) Run Good).
- intros x y E (C & G);exact(conj(startup_stack_data x y ev rec E C)(eq_trans(f_equal snd E)G)).
- intros site x f args cost Price Mx Frame Here p ls rt res y (C & G) Entry Body End.
pose proof(operand_catalog_invocation x site x ev rec f args cost Price Mx Frame Here p ls rt res y
(conj C(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Entry Body End)as Post.
exact(conj(proj1 Post)(eq_trans(proj1(operand_words x ev f args cost p ls rt res y Price Mx Fr (proj1 C) Entry Body End))G)). }
now rewrite(proj2 Act). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (w2w op) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Keep z _ Run Logic.I).
- pose proof(mapped_preserved _ (dispatch_entry s (w2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
change(FLOOKUP(globals(state_frame t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _ (Keep z _ Run eq_refl)).
exact(full_globals_sound key _ (preserves_key_sound key 6) exception_fn
ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) entry u _ (proj1 Mz) Body).
Qed.
End Qck3.

Module Qcav.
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
Import Qa8I Q2A Qkz QkH QhR Qu2 QT QU Qap Qtp Qp6 Qai Qaf QJ Qde Qaa QaH QN Qam QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem get_account_placement input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
intro Placed.
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(ProofBatch0089.Qa8I.tracked_account ws input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(cache_witness_tri ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
intros a L U0;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in Low;lia.
Qed.
End Qcav.

Module Qdi2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 Qcav QaGS Qa8I QQY Q1j QkH QhR Qu2 QY QT Qnp Qap Qak Qmd Qja Qa4 QqJ Qeg QgV QGJ QQ Qa7 QcW QjJ Qab Qai QJ QaY Qde Qaa QN Qqc Qalb QG Qw3 Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.


Theorem selfbalance_placed_cache input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
witness_cache_after_workspaces start ws ->
let P:=fun s=>cache_placed s ws bs /\cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first /\ rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_preserves body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Placed & Cc & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cache_placed_eq x y ws bs F Placed)|].
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Placed & Cc & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split.
{ apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & _ & Keep).
pose proof Cc as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia. }
split;[exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Placed & Cc & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(get_account_placement input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Key Cc Placed)|].
split;[exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Key Cc)|].
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.
End Qdi2.

Module QbyR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qiq QQY Q1j QkH QhR Qu2 Qdi2 QY QT Qah QU Qnp Qee Qap QaU Qaq Qak Qmd Qja Qa4 QqJ Qeg QgV QQ Qa7 QcW QbO QjJ Qab Qai QaO Qcu QJ Qde Qac Qag Qlj QmR Qaa QN QEz QG QaF Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Theorem simple_placed_cache {F} root(start s t:state 64 F) op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first:
List.In op simple_ops ->reached root start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let C:=fun x:state 64 F=>cache_placed x ws bs /\cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let Q:=fun x=>startup_stack x ev rec /\C x in
(forall h y r,reached root start (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->Q y) ->
evaluate(frame_dispatch_call,s)=(None,t) ->C t.
Proof.
intros Byte Site Fetch M Fr Lo Gap C Q Body Call.
pose proof(reached_dispatch_entry root start s t _ (proj1 M) Site Fetch Call)as At.
set(en:=dispatch_entry s(n2w op))in *.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }

assert(Post:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y Eq (St & K);split.
- exact(startup_stack_data x y ev rec (f_equal (@memory_globals F) Eq) St).
- destruct K as(P & K);split;[exact(cache_placed_eq x y ws bs Eq P)|].
exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq K). }
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen root start en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop At Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen root start en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop At Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w op) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Post z (set_locals (locals s) z) eq_refl (Transfer z _ Run Logic.I))).
- pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Post z entry eq_refl(Transfer z _ Run eq_refl))as((Ev & Cur & Empty & _) & Placed & Cache).
destruct(exception_catalog_footprint entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
split.
{ apply(cache_placed_eq u t ws bs End).
apply(cache_placed_slab entry u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n heap_limit)with scratchStart in Max;lia. }
refine(cache_frame_eq u t ws item kb bs pl rows n bo arr tx log builder msg fence first End _).
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first entry u _ _ D B _ Cache).
+ intros key I;apply Keys;apply in_or_app;now left.
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
+ intros q Bound;apply Words;lia.
Qed.

Theorem selfbalance_dispatch_placed_cache input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(forall h,reached main sys body h ->state_frame h=state_frame s ->w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
witness_cache_after_workspaces start ws ->cache_placed s ws bs ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Work Placed Input.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.

refine(simple_placed_cache main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as(_ & Lh).
pose proof(cache_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
destruct(selfbalance_placed_cache input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb
D Sys Site U V Time Floor Order N Lim Ch Th (TK h Site Eq) Work
(conj (cache_placed_eq s h ws bs Eq Placed)(conj Ch0(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))) Run Good)as(Py & Cy & Jy & _).
exact(conj(proj1(proj1(proj1 Jy)))(conj Py Cy)).
Qed.
End QbyR.

Module Qdi3.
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
Import Qk6 Qaw QaZh QT QU QaHm QvM Qoa Qap Q3M Qtp Qp6 Qai Qaf QJ QaH QN Qam QG QsX.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Theorem get_account_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
frozen (layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run)
as(Post & Own & Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(get_account_heap_grows s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Qdi3.

Module Qa67.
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
Import Qdi3 QaOZ QT QaW QU QaHm QnM Qap QpG Q3M QaE QiL Qtp Qp6 Qai QgC Qaf QJ QN Qam QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.



Lemma account_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_get_account,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_get_account)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.

Theorem account_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
heap_ptr_at s hp ->mutable_cells s t tx hp ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct(get_account_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(get_account_heap_grows s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & Ptr & Grow & _).
pose proof(heap_fold t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(account_journal_globals s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists log,journal_bytes;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Qa67.

Module Qa5S.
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
Import Qk6 Qa67 Qcap Qbr4 QT QU Qap QpG Qak QaE QGw QQ QcZ Qtp Qp6 QSA Qab Qai QJ Qaa Qbi QaH QFu QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem account_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
query_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(query_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(query_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(query_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(query_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(query_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(query_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(query_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(query_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account) s Ms _
en last key v At (proj1 A) (account_key_phase_frame true s en tx key Fr Kp)
(account_block_key_frame_k s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(query_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.

Theorem get_account_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(account_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_ & _ & _ & _ & Keep).
destruct RM as(hp & _ & _ & _ & H & _).
exact(account_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H (Keep hp H)).
Qed.
End Qa5S.

Module Qdi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 QaGS Qa5S QEV QY QT Qnp Qap QpG Qak Qmd QaE Qja Qa4 QqJ Qeg QgV QGJ QQ Qa7 QcW QjJ Qab Qai QJ QaY Qaa QN Qqc Qalb QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_rows input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo rows0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo rows0 /\rj_inv h ev rec tail l bs tx msg fence first s /\
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->finish_or_error r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
refine(selfbalance_body_preserves body h h t ev cm target r P (reached_root _ _)
(path_mapped _ _ _ _ M Root) Fr Lim C Target _ _ _ _ Live Run End).
- intros x (_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F (Rows & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo rows0 Before After F Rows)|].
exact(conj(rj_frame x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(indexed_stack_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(linked_frame_transfer x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx (Rows & J & Ix & L) Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(rows_stack_step stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo rows0 Check Mx Fr St Call Flow Before After Rows)|].
exact(conj(checked_stack_keep x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(indexed_stack_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr (conj St Ix) Call Flow))
(proj2(linked_phrase_flow stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr (conj St L) Call Flow)))).
- intros en z v Site Key (Rows & J & Ix & L) Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:lookup_key en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split.
{ exact(get_account_rows input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo rows0
D (reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) Floor Before After target Kp Kb Key Rows). }
split.
+ exact(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(reached_trans _ _ _ _ _ _ Sys Visit) U V Get (N.le_trans _ _ _ Time T) N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(account_read_post input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia) Get).
Qed.
End Qdi4.

Module Qcyb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU Qazz Qdi4 QEV QY QT Qap QpG QaU Qak QaE Qja QqJ Qeg QQ Qa7 QcW QjJ Qab Qai QJ Qac Qaa QN QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(forall h,reached main sys body h ->state_frame h=state_frame s ->w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Lo J Ix L Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
refine(simple_rows_dispatch main sys s t root stack ev rec tail 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items (or_introl eq_refl) At Fetch Ms N Lo Before After _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
destruct(selfbalance_rows input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items
D Sys Site U V Time Floor Order Before After N Lim Ch Th (TK h Site Eq)
(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))) Run Good)as(By & Jy & _).
exact(conj By(proj1(proj1(proj1 Jy)))).
Qed.
End Qcyb.

Module QcQg.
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
Import QFS QawR QsK Qt9 QbyR Qcyb Qrq Qas QT Qap QaU QaK Qts QaE QpV QQ QaS QbO Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem self_storage_layout_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
selfbalance_ready s bs tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time Funding Floor Fetch Call After Before Joint Ready
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
destruct(selfbalance_dispatch_placed_cache input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak ws item kb
D Root Site U P Time Floor Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Fetch Call Work Placed Prefix)as(Pt & Ct).
exists ws,item,L0;refine(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 _)))))).
exact(selfbalance_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first (n2w 0) address lo L0
D Root Site U P Time Floor Order Before After N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Live Fetch Call).
Qed.
End QcQg.

Module QcQh.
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
Import Qdp Qaw QaZh QbhD QaOZ QaW QU Qoa QnM QpG QaE QiL Qsi QQ QJn QgC Qarl QN Qam Qar QaJ QaR.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma mark_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(mark_read_call 40 "k",s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (mark_read_call 40 "k")
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.



Lemma code_mark_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L buf:
mapped s ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
linked_code_cache s tx buf ->
has_word s(strlit "k")buf ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows (hp & item & H & Slot & Row & Size & Older) K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
destruct(owning_linked_transaction_read_mark s t bs pl rows n bo arr tx log builder msg fence first O spec "k" buf item hp
Tables BsR TxR MsgR Member Slot H Row ltac:(left;left;rewrite Size;lia) M K Run)
as(Own & (stop & target & Ptr & (Grow & _) & _) & Keep).
pose proof(tx_mark_mutable s t bs tx msg fence first O hp spec "k" buf Tables Member M K Run
(or_intror(or_intror(or_introl eq_refl))) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(mark_journal_globals s t _ (proj1 M) Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End QcQh.

Module Qb2B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdp Qbp QaA QcQh QVz QEV QaCM QT QU Qba QcP QpG Qbg QFp QaE Qsi QQ Qcv Qat Qab Qbn Qag QSR QOO QN Qaz Qao Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Theorem get_code_rows {F}(s t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ret:
let buf:=block_key_address bs in
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(_ & (_ & _ & _ & _ & _ & (hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _) & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(operand_rows s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal (fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:floored_rows en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{ refine(operand_rows s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal (fun m=>m c)(f_equal fst Before))))). }
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(key_buffer_rows entry z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Lo Hi After Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around
(rows_frame_step en entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Pre))as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(code_mark_rows u mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items buf Mu After (rows_frame_step z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Ck) Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(operand_rows mid t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal (fun m=>m c)(f_equal fst All))))).
Qed.
End Qb2B.

Module Qcaw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 Qzg QpU Qb2B Qa5S QEV Qas QT QU QaXT QaFL Qap QpG Qak QaE Qja Qsi QQ QcZ Qa7 Qab Qai QJ QhW Qg6 Qac Qaa QaH QN QG Qaz Qao Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_rows input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
floored_rows ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(get_account_rows input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge Before After target Kp Kb Kaddr
(rows_frame_step ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(rows_frame_step last1 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2 (rows_frame_step z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
apply(rows_frame_step last2 last1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(rows_frame_step u2 last2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Final(rows_frame_step z2 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Cache2)).
Qed.
End Qcaw.

Module Qck4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU Qcaw Qa0F QT QU Qap QpG QZ QaE Qa7 QcW Qai Qcu QJ QaY QN QG Qaz Qax Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.
Theorem size_read_rows input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
startup_stack z ev rec /\floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After Rows.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

split.
- destruct(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & _) & _);exact Stack.
- pose proof(reached_return_time _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(ext_code_rows input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys Site U P (N.le_trans _ _ _ Time Ck) Sponge Gap After Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End Qck4.

Module QbG9.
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
Import Qpy QaA QpU QEV QaAm Qa8J Qas QY QT QU QOE QpG QdT QZ Qaq QaK QaE QQ QcW QbO QbA Qac QbE Qbx QB1 QN Qar Qc0 QhG Qad Qb0 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Lemma warm_address_rows {F}(s t:state 64 F) ev r hp addr ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit Before After Init.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
apply(rows_frame_step fin t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After (eq_trans EndFrame Inner)).
exact(warm_set_rows en fin bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items r hp addr (n2w 1) rv Men After
(rows_frame_step s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Init) (or_introl S152)
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) Hp (or_intror(conj High Fit)) eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma warm_after_rows {F}(s t:state 64 F) ev r hp addr c ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit Before After Init.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(rows_frame_step u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(rows_frame_step fin u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Inner).
exact(warm_address_rows en fin ev r hp addr rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit Before After (rows_frame_step s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact Init.
Qed.

Lemma bal_warm_rows {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck floor kbuf address lo items:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros M(N & Ix & LF & LH)Addr C E Before After Init.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(rows_frame_step z t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft).
exact(warm_after_rows en z ev a hp(ev+n2w 240)%w c rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
Before After (rows_frame_step s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Init)).
Qed.
End QbG9.

Module Qck5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 QdV QpU Q0a QazX Qa5S QVz QEV QbG9 QaAm Qas Qel QT QU Qnp QpB Qav Qap QpG QZ Qcj Qak Qmd QaE Qja Qa4 QbC QqJ QgV QQ QcZ Qa7 QcW Qea Qab Qai Qcu QJ QhW Qaa QN Qqc QG Qax Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_rows input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let Rows:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(ext=true ->forall en z v aa ak,
reached main sys (account_lookup_body ext) en ->guest_arenas en ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Rows en ->startup_stack z ev rec /\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(operand_rows h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Init)|apply(rows_frame_step l1 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F1)].
pose proof(operand_rows h u1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep1 Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(rows_frame_step l2 l1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F2).
pose proof(operand_rows u1 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep2 Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(operand_rows u2 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Rows2)|apply(rows_frame_step l3 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3)].
pose proof(operand_rows u2 u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep3 Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(rows_stack_step chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Lf Before After Rows3). }
pose proof(rows_stack_step chg u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Logic.I Before After Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof(bal_warm_rows u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") floor kbuf address lo items M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(rows_frame_step last l3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(rows_frame_step u5 en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows5).
assert(HZ:startup_stack z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(get_account_rows input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) Sponge Before After _ Kp Kb Kaddr RowsE). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(rows_stack_step T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf Before After
(rows_frame_step z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl (proj2 HZ))).
Qed.
End Qck5.

Module Qck6.
Import Qck4 QV3 Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU Qck5 QazX Qazz QaPW QEV QT Qap QpG QaU Qak QaE QqJ Qeg QQ Qa7 QcW QbO QjJ Qab Qai QJ QaY Qaa QN QEz QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.

Theorem account_dispatch_rows input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(simple_rows_dispatch main sys s t root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte At Fetch Ms N Lo Before After _ Call).
intros h y r Site Eq Run Good.
destruct(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & LF & Ih).
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(account_tail_reads input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty).
- exact(account_tail_reads input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty). }
destruct Post as(aa & ak & _ & Jy & Ly & Iy).
split;[|exact(proj1 Ly)].
destruct Kind as[->|[->| ->]].
- exact(account_tail_rows input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- exact(account_tail_rows input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After ltac:(discriminate) Bh).
- refine(account_tail_rows input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(size_read_rows input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End Qck6.

Module Qcax.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV Qbp QiG QpU QaCN QQY Q1j QkH Q42 QMy Qas QHy QY QT QU Qnp QZ Qaq QaK Qct Qa4 QqJ QVo Qy2 QWE QQ QYl QcW QbLi QRR QjJ Qab QhI Qim Qty QdR QJ Qac Qag Qjw QN Qar QgK QBY Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Section Operands.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma operand_cache (s:state 64 F) ev f args cost p ls rt r z:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
C s ->C z.
Proof.
intros Price M Fr Ev Entry Run Flow Cache.
destruct(operand_words s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first s z _ _ D B _ Cache).
- intros k _;now rewrite Keys.
- now rewrite Keys.
- intros a Small;apply Words;destruct Fr as(Lo & Hi & _);split;[|lia].
intros E;rewrite E in Small;rewrite frame_slot_offset in Small by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hi;lia);lia.
Qed.
Lemma cache_pop_step body(start s t o:state 64 F)root stack ev rec tail l a b key sh q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\C t /\meter_cells s t ev \/
exists u last v,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
C u /\meter_cells s u ev /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,v) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Cache Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(banked_stack_invocation body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(operand_cache s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0 Cache)as Cpost.
assert(Cells:meter_cells s z ev).
{ apply(meter_operand s z ev Fr);exact(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left].
2:{ split;[|split;[exact(cache_frame_eq z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)].
destruct Entry as(vs & A & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)stack_lookup Look)as Eb;subst bd.
pose proof(pop_exception_memory (set_locals ls(dec_clock s)) z tag ex (proj1 Ms) Body)as Mem.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
apply(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(bal_inv_data o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(cache_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj (operand_binding_buffer s u key _ [] ev 1 Price Ms Fr (proj1(proj1 LF)) Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma cache_access_step body(start s t o:state 64 F)root stack ev rec tail l a b key sh es q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\C t /\meter_cells s t ev \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
C u /\meter_cells s u ev /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Cache Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
assert(Cpost:C z).
{ refine(reader_invocation body start C (strlit "access_gas_cost") Ar _ Mst(panLang.DecCall key sh (strlit "access_gas_cost") es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Cache Entry Body Fl0).
intros x y;exact(cache_data_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first). }
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start (fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;unfold gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[exact(cache_frame_eq z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(cache_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma cache_reader_step body(start s t o:state 64 F)root stack ev rec tail l a b key sh f es q r:
arithmetic_reader 5 f=true ->
C s ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\C t /\meter_cells s t ev \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
C u /\meter_cells s u ev /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Ar Cache Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
assert(Cpost:C z).
{ refine(reader_invocation body start C f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Cache Entry Body Fl0).
intros x y;exact(cache_data_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first). }
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start (fun u=>meter_cells s u ev) f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;unfold gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[exact(cache_frame_eq z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)]].
set(u:=set_var key v(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key f es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(cache_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma cache_mask_step body(start s t o:state 64 F)root stack ev rec tail l a b key sh es q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
C u /\meter_cells s u ev /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Cache Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(operand_cache s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0 Cache)as Cpost.
assert(Cells:meter_cells s z ev).
{ apply(meter_operand s z ev Fr);exact(proj2(operand_words s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(cache_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|split;[exact(operand_binding_buffer s u key _ es ev 0 Price Ms Fr (proj1(proj1 LF)) Bind)|];split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End Operands.
End Qcax.

Module QakR.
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
Import QdV QaCN Qcax Qkz QQY Q1j QkH QhR QMy Qu2 Qas Qel QY QT QU QZ Qaq QaK Qa4 QbC QQ QgW Qea QRR QJn Qcu QJ Qac Qag QN Qam Qar Qw3 QaJ Qph Qad QaX Qb0 Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Definition placed_prefix {F}(x:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:=
cache_placed x ws bs /\cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first.

Lemma placed_frame_eq {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
state_frame y=state_frame x ->
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E (P & C);exact(conj(cache_placed_eq x y ws bs E P)
(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first E C)).
Qed.

Lemma placed_data_eq {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B (P & C);split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C P).
intros;now rewrite(f_equal fst E:memory y=memory x).
- exact(cache_data_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first E D B C).
Qed.

Theorem placed_supported_set {F}(s t:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (Placed & P) Member Field Row H Al Lim Sup M T K V Run.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret
Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)
as(stop & target & Ptr & (Grow & Cap) & _ & _ & _ & Post & Keep).
split.
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first P Placed).
pose proof(proj1 P)as(_ & _ & _ & _ & Low & _).
intros a L U;apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;left;right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;change sourceBase with 2701131776 in Low;lia.
- exact(cache_supported_set s t ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret P Member Field Row H Al Lim Sup M T K V Run).
Qed.

Section Operands.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma placed_operand (s:state 64 F) ev f args cost p ls rt r z:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
C s ->C z.
Proof.
intros Price M Fr Ev Entry Run Flow (Placed & Cache);split.
2:{ exact(operand_cache ws item kb bs pl rows n bo arr tx log builder msg fence first s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow Cache). }
apply(cache_placed_slab s z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n heap_limit)with scratchStart in Max.
intros a _ Bound;apply(proj2(operand_words s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)).
destruct Fr as(Lo & Hi & _);split;[|lia].
intros E;rewrite E in Bound;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hi;lia);lia.
Qed.

Lemma placed_stack_phrase stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow (Placed & Cache);split.
2:{ exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt s t ev rec fuel r Check M Fr St Run Flow Cache). }
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Check M Fr St Run Flow)as(_ & _ & Keep).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia.
Qed.
End Operands.
End QakR.

Module Qcay.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qpy QaA QpU Qkz QQY QkH QaAm Qas QY QT QU QdT QZ Qaq QQ QgW QcW QbA Qac QbE Qbx QB1 QN Qar QaJ Qc0 QhG Qad Qb0 Q3p Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.
Theorem warm_address_prefix {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first ws item kb hp r addr ret:
frame_record ev ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r=20 ->w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Row H Al Lim Bytes Hi Fit C M Ev S168 S152 Addr Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Size:w2n addr+table_bytes r<=dimword 64)by(now rewrite Bytes).
pose proof(cache_supported_set en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4) r hp addr(n2w 1)rv
(cache_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)
(or_introl eq_refl) S152 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) H Al Lim
(or_intror(conj Hi Size)) M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
exact(cache_frame_eq fin t ws item kb bs pl rows n bo arr tx log builder msg fence first FrT Cf).
Qed.

 
Theorem warm_charge_prefix {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first ws item kb hp r addr c ret:
frame_record ev ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r=20 ->w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Row H Al Lim Bytes Hi Fit C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(panLang.If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(cache_frame_eq u t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(warm_address_prefix en fin ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp r addr rv Fr
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) H Al Lim Bytes Hi Fit
(cache_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)M Ev S168 S152 eq_refl WCall)as Cf.
exact(cache_frame_eq fin u ws item kb bs pl rows n bo arr tx log builder msg fence first Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact C.
Qed.

 
Lemma local_warm_prefix {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck ws item kb:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(N & Ix & LF & LH)C Addr Cw E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,Cw;rewrite Addr,Cw in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(warm_charge_prefix en z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a(ev+n2w 240)%w c rv Fr
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row) Hp Al Lim Bytes Hi Fit
(cache_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(cache_frame_eq z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cz).
Qed.
End Qcay.

Module QbV9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV Qbp QiG QpU QaCN QQY Q1j QkH Q42 QMy Qas QHy QY QT QU Qnp QZ Qaq QaK Qct Qa4 QqJ QVo Qy2 QWE QQ QYl QcW QbLi QRR QjJ Qab QhI Qim Qty QdR QJ Qac Qag Qjw QN Qar QgK QBY Qao.
Import QakR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Section Operands.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma placed_pop_step body(start s t o:state 64 F)root stack ev rec tail l a b key sh q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\C t /\meter_cells s t ev \/
exists u last v,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
C u /\meter_cells s u ev /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,v) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Cache Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(banked_stack_invocation body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(placed_operand ws item kb bs pl rows n bo arr tx log builder msg fence first s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0 Cache)as Cpost.
assert(Cells:meter_cells s z ev).
{ apply(meter_operand s z ev Fr);exact(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left].
2:{ split;[|split;[exact(placed_frame_eq z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)].
destruct Entry as(vs & A & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)stack_lookup Look)as Eb;subst bd.
pose proof(pop_exception_memory (set_locals ls(dec_clock s)) z tag ex (proj1 Ms) Body)as Mem.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
apply(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(bal_inv_data o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(placed_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj (operand_binding_buffer s u key _ [] ev 1 Price Ms Fr (proj1(proj1 LF)) Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma placed_access_step body(start s t o:state 64 F)root stack ev rec tail l a b key sh es q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\C t /\meter_cells s t ev \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
C u /\meter_cells s u ev /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Cache Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
assert(Cpost:C z).
{ refine(reader_invocation body start C (strlit "access_gas_cost") Ar _ Mst(panLang.DecCall key sh (strlit "access_gas_cost") es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Cache Entry Body Fl0).
intros x y;exact(placed_data_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first). }
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start (fun u=>meter_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;unfold gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[exact(placed_frame_eq z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(placed_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma placed_reader_step body(start s t o:state 64 F)root stack ev rec tail l a b key sh f es q r:
arithmetic_reader 5 f=true ->
C s ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\C t /\meter_cells s t ev \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
C u /\meter_cells s u ev /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Ar Cache Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
assert(Cpost:C z).
{ refine(reader_invocation body start C f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Cache Entry Body Fl0).
intros x y;exact(placed_data_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first). }
assert(Cells:meter_cells s z ev).
{ refine(reader_invocation body start (fun u=>meter_cells s u ev) f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;unfold gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[exact(placed_frame_eq z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cpost)|];intros i I;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)]].
set(u:=set_var key v(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key f es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(placed_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma placed_mask_step body(start s t o:state 64 F)root stack ev rec tail l a b key sh es q r:
C s ->mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
C u /\meter_cells s u ev /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Cache Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(placed_operand ws item kb bs pl rows n bo arr tx log builder msg fence first s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0 Cache)as Cpost.
assert(Cells:meter_cells s z ev).
{ apply(meter_operand s z ev Fr);exact(proj2(operand_words s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(placed_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cpost)|];split;[exact Cells|split;[exact(operand_binding_buffer s u key _ es ev 0 Price Ms Fr (proj1(proj1 LF)) Bind)|];split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End Operands.
End QbV9.

Module QbyS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qpy QaA QpU Qkz QQY QkH QaAm Qas QY QT QU QdT QZ Qaq QQ QgW QcW QbA Qac QbE Qbx QB1 QN Qar QaJ Qc0 QhG Qad Qb0 Q3p Qae.
Import QakR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.
Theorem warm_address_placed {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first ws item kb hp r addr ret:
frame_record ev ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r=20 ->w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Row H Al Lim Bytes Hi Fit C M Ev S168 S152 Addr Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Size:w2n addr+table_bytes r<=dimword 64)by(now rewrite Bytes).
pose proof(placed_supported_set en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4) r hp addr(n2w 1)rv
(placed_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)
(or_introl eq_refl) S152 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) H Al Lim
(or_intror(conj Hi Size)) M eq_refl eq_refl eq_refl SetCall)as Cf.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
exact(placed_frame_eq fin t ws item kb bs pl rows n bo arr tx log builder msg fence first FrT Cf).
Qed.

 
Theorem warm_charge_placed {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first ws item kb hp r addr c ret:
frame_record ev ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes r=20 ->w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->
placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Row H Al Lim Bytes Hi Fit C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(panLang.If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(placed_frame_eq u t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(warm_address_placed en fin ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp r addr rv Fr
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) H Al Lim Bytes Hi Fit
(placed_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)M Ev S168 S152 eq_refl WCall)as Cf.
exact(placed_frame_eq fin u ws item kb bs pl rows n bo arr tx log builder msg fence first Inner Cf).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact C.
Qed.

 
Lemma local_warm_placed {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck ws item kb:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M(N & Ix & LF & LH)C Addr Cw E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,Cw;rewrite Addr,Cw in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(warm_charge_placed en z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a(ev+n2w 240)%w c rv Fr
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row) Hp Al Lim Bytes Hi Fit
(placed_frame_eq s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C)M Act S168 S152 eq_refl eq_refl Body)as Cz.
exact(placed_frame_eq z t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft Cz).
Qed.
End QbyS.

Module Qdi5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 QdV QpU QaGS QazX Qa8I Qcay Qcax QQY Q1j QkH Qa0F QaAm Qas Qel QT QU Qnp QpB Qav Qap QZ Qcj Qak Qmd Qja Qa4 QbC QqJ QgV QQ QcZ Qa7 QcW Qea Qab Qai Qcu QJ Qde QhW Qac Qag Qaa QN Qqc QG Qax Qae.
Import QakR.
Import QbV9 QbyS Qcav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_placed input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->placed_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall en z v,ext=true ->reached main sys (account_lookup_body ext) en ->
evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
guest_arenas en ->has_word en(strlit "addr")(ev+n2w 240)%w ->
(exists aa ak,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en) ->placed_prefix en ws item kb bs pl rows n bo arr tx log builder msg fence first ->placed_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
startup_stack t ev rec /\placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Work C0 Ext Run Good Low.
assert(Move:forall x y:state 64 HostMemory.HostMemory,state_frame y=state_frame x ->
startup_stack x ev rec /\placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
startup_stack y ev rec /\placed_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros x y Eq (St & C);exact(conj(startup_stack_data x y ev rec(f_equal (@memory_globals _)Eq)St)
(placed_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq C)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(placed_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done & Saved & _)|(u1 & l1 & _ & S1 & M1 & B1 & C1 & _ & _ & _ & R1 & F1)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l1 t F1)].
destruct(placed_mask_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & C2 & _ & _ & A2 & _ & R2 & F2);apply(Move l2 l1 F2).
destruct(placed_access_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done & Saved & _)|(u3 & l3 & c & S3 & M3 & B3 & C3cache & _ & _ & Loc3 & R3 & F3)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l3 l2 F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ split;[exact(proj1(indexed_stack_phrase_flow chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Lf))|].
exact(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Lf C3cache). }
pose proof(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3) E Logic.I C3cache)as C4cache.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(local_warm_placed u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") ws item kb
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) C4cache A4 C4 E5)as C5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & _ & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Move last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
pose proof(placed_frame_eq u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Cz:placed_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ destruct ext.
- exact(Ext en z v eq_refl Site Body ltac:(lia) Arena5 Kaddr (ex_intro _ aa(ex_intro _ ak Ben)) Cen).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
split.
+ exact(get_account_placement input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia) Work Sponge _ Kp Kb Kaddr (proj2 Cen) (proj1 Cen)).
+ exact(get_account_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia) Work Sponge _ Kp Kb Kaddr (proj2 Cen)). }
assert(Post:exists a1 b1,bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
destruct Ben as(_ & _ & (_ & Len) & Hen).
destruct(account_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(nested_frame_geometry _ _ _ N)as((_ & Gap & _) & _);lia) Body)as(Hz & Lz).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1 & b1 & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(bal_inv_frame h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)as B6.
pose proof(proj1(proj1(proj2(proj2 B6))))as St6.
split.
- exact(proj1(proj1(proj2(proj2(balance_phrase h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct M6 B6 Tail Lf))))).
- exact(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(placed_frame_eq z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)).
Qed.
End Qdi5.

Module Qcyc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdp Qaw Qbp QaA Qkz QcA QQY Q1j QkH QY QT QU Qba QcP Qbg QFp Qsi Qdi QQ Qcv Qa7 QgW Qa8 Qat Qab Qbn Qac Qag QSR QOO QN Qam Qar Qaz QaJ Qad Qao QaR Qb0 Qae.
Import QakR.
Import Qu2 QaCN.
Open Scope N_scope.

Import extra.
Local Opaque evaluate guest_table guestAst.


Lemma placed_code_key_frame {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first:
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
unchanged_around_bytes x y (w2n(block_key_address bs))52 ->
placed_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (Placed & C) Order G D B W;split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a L U;apply W;destruct Order;lia.
- exact(QaCN.cache_code_key_frame x y ws item kb bs pl rows n bo arr tx log builder msg fence first C Order G D B W).
Qed.

Lemma placed_code_mark {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first buf:
placed_prefix s ws row kb bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
mapped s ->has_word s(strlit "k")buf ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
placed_prefix t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix(hp & item & Ptr & Slot & Row & Size & Older)M K Run.
pose proof(proj2 Prefix)as(_ & _ & _ & h & old & fresh & warm & (H & Al & Limit & _ & _ & _ & _ & _ & _ & TG & _) & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(returning_mark_read s t 40 "k" tx(table_address item)buf(proj1 M)TG Slot K Run)as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Pe:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
assert(Field:gas_cell en tx 40=Word(table_address item))
by(change(gas_cell(state_frame en)tx 40=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
refine(placed_frame_eq fin t ws row kb bs pl rows n bo arr tx log builder msg fence first Exit _).
refine(placed_supported_set en fin ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 40 52 56 8)item hp buf(n2w 1)ret
(placed_frame_eq s en ws row kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix) Member Field(truncate_row_frame s en hp item Entry Row)Pe Al Limit _ Me T Key V Body).
left;left;rewrite Size;lia.
Qed.
Theorem get_code_placed {F}(s t:state 64 F) ws row kb bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in
placed_prefix s ws row kb bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
placed_prefix t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
pose proof(proj2 Prefix)as(_ & _ & _ & hp & _ & _ & _ & (Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _).
destruct(reached_read_prefix _(arithmetic_reader_sound 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(placed_data_eq s t ws row kb bs pl rows n bo arr tx log builder msg fence first Data D B Prefix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(placed_data_eq s en ws row kb bs pl rows n bo arr tx log builder msg fence first Before De Be Prefix)as Pre.
assert(Ce:linked_code_cache en tx buf)by(apply(linked_cache_frame s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(storage_key_result entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(storage_key_range entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt heap_limit);lia)Make)as(Gz & Around).
pose proof(placed_code_key_frame entry z ws row kb bs pl rows n bo arr tx log builder msg fence first (placed_frame_eq en entry ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)
(conj Lo Floor) Gz (proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:linked_code_cache entry tx buf)by(exact(linked_cache_frame en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(linked_cache_key_copy entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence(mark_read_call 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _(arithmetic_reader_sound 8)after_code_insert(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
assert(Cu:linked_code_cache u tx buf)by(exact(linked_cache_frame z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(placed_code_mark u mid ws row kb bs pl rows n bo arr tx log builder msg fence first buf (placed_frame_eq z u ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Ck) Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(placed_data_eq mid t ws row kb bs pl rows n bo arr tx log builder msg fence first All D B Imid).
Qed.
End Qcyc.

Module QbWa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 Qzg QpU Qa8I QaCN QQY QkH Qas QT QU QaXT QaFL Qap Qak Qja Qsi QQ QcZ Qa7 Qab Qai QJ Qde QhW Qg6 Qac Qaa QaH QN QG Qaz Qao Qae.
Import QakR.
Import Qcyc Qcav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_placed input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->placed_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
placed_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr High Fit Run.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)en).
{ eapply Qaa.reached_trans;[exact Visit|rewrite Sh;exact In]. }
assert(CacheZ:placed_prefix z ws row kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(placed_frame_eq ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Cen.
split.
- exact(get_account_placement input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia) Work Sponge target Kp Kb Kaddr (proj2 Cen)(proj1 Cen)).
- exact(get_account_cache input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia) Work Sponge target Kp Kb Kaddr (proj2 Cen)). }
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(placed_frame_eq last1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(get_code_placed en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2 (placed_frame_eq z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
apply(placed_frame_eq last2 last1 ws row kb bs pl rows n bo arr tx log builder msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(placed_frame_eq u2 last2 ws row kb bs pl rows n bo arr tx log builder msg fence first Final(placed_frame_eq z2 u2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache2)).
Qed.
End QbWa.

Module Qbpa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU QakR Qdi5 QbWa QbyR QaPW QT Qnp QV3 Qap QaU QZ Qak Qmd QqJ Qeg QgV QQ Qa7 QcW QbO QjJ Qab Qai QJ QaY Qde Qaa QN QEz QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem balance_dispatch_placed input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
witness_cache_after_workspaces start ws ->placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call Work Input.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op simple_ops)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(simple_placed_cache main sys s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(placed_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct Kind as[->|[->| ->]].
- exact(account_tail_placed input ctxt s0 k _ bal_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Work Ch0 ltac:(intros en z v E;discriminate E) Run Good Ty).
- exact(account_tail_placed input ctxt s0 k _ hash_tail bal_charge false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Work Ch0 ltac:(intros en z v E;discriminate E) Run Good Ty).
- refine(account_tail_placed input ctxt s0 k _ size_tail size_charge true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Site Time Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Floor U V Work Ch0 _ Run Good Ty).
intros en z v _ AtCode Body Low _ Addr (aa & ak & _ & _ & _ & (RM & CacheCode & Idx) & _) CacheEn.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(ext_code_placed input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
(ev+n2w 240)%w D Sys AtCode U V Low Floor Work CacheEn RM CacheCode Idx Order Addr Hi Fit Body).
Qed.
End Qbpa.

Module QcQi.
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
Import Qck6 Qbpa QFS QawR Qt9 Qrq Qas QT Qap QaU QaK Qts QaE QpV QQ QaS QbO Qai QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem account_storage_layout_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n(block_key_address bs)+64<=w2n log ->(op=49 \/op=63 \/op=59) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time Funding Floor Fetch Call After Before Joint KeyGap Kind
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
destruct(balance_dispatch_placed input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Kind Root Site U P Time Floor Order N Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Fetch Call Work (conj Placed Prefix))as(Pt & Ct).
exists ws,item,L0;refine(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 _)))))).
exact(account_dispatch_rows input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first (n2w 0) address lo L0
D Kind Root Site U P Time Floor Order N Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Before After KeyGap Live Fetch Call).
Qed.
End QcQi.

Module QcQj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbp QpU Qcax QQY QkH QbfB Q42 Qas QY QU Qct Qa4 QQ QJ Qac QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem cache_copy_bindings {F}(h t:state 64 F) q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:
cache_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped h ->placed_frame_buffer h ev ->bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\meter_cells h t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first /\meter_cells h u ev /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros C0 Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=> bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\meter_cells h t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first /\meter_cells h u ev /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
change (Post t).
assert(Back:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Frame [(Fin & Saved & K)|(u & last & c & A & M & Buf & I & Saved & K & D & C & E & Eq)].
- left;split;[exact(bal_inv_frame h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Saved)|].
intros i Off;unfold gas_cell;rewrite(f_equal (@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj Saved(conj K(conj D(conj C(conj E(eq_trans Frame Eq)))))))))). }
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root (copy_bindings q) h)as S0.
unfold copy_bindings in S0,Run.
destruct(cache_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done & Saved & K)|(u1 & l1 & v1 & S1 & M1 & B1 & C1 & K1 & Keep1 & L1 & R1 & F1)];[left;exact(conj Done(conj Saved(meter_cells_chain h h _ ev G0 K)))|].
apply(Back _ _ F1).
pose proof(meter_cells_chain h h u1 ev G0 K1)as G1.
pose proof(Keep1 Buf0)as Buf1.
destruct(cache_mask_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & C2 & K2 & Keep2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
pose proof(meter_cells_chain h u1 u2 ev G1 K2)as G2.
pose proof(Keep2 Buf1)as Buf2.
destruct(cache_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done & Saved & K)|(u3 & l3 & v3 & S3 & M3 & B3 & C3 & K3 & Keep3 & L3 & R3 & F3)];[left;exact(conj Done(conj Saved(meter_cells_chain h u2 _ ev G2 K)))|].
apply(Back _ _ F3).
pose proof(meter_cells_chain h u2 u3 ev G2 K3)as G3.
pose proof(Keep3 Buf2)as Buf3.
destruct(cache_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u3 l3 h root stack ev rec tail l a b _ _ _ r C3 Ms S3 B3 R3 Good)
as[(Done & Saved & K)|(u4 & l4 & v4 & S4 & M4 & B4 & C4 & K4 & Keep4 & L4 & R4 & F4)];[left;exact(conj Done(conj Saved(meter_cells_chain h u3 _ ev G3 K)))|].
apply(Back _ _ F4).
pose proof(meter_cells_chain h u3 u4 ev G3 K4)as G4.
pose proof(Keep4 Buf3)as Buf4.
destruct(cache_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u4 l4 h root stack ev rec tail l a b _ _ _ r C4 Ms S4 B4 R4 Good)
as[(Done & Saved & K)|(u5 & l5 & v5 & S5 & M5 & B5 & C5 & K5 & Keep5 & L5 & R5 & F5)];[left;exact(conj Done(conj Saved(meter_cells_chain h u4 _ ev G4 K)))|].
apply(Back _ _ F5).
pose proof(meter_cells_chain h u4 u5 ev G4 K5)as G5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(cache_reader_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u5 l5 h root stack ev rec tail l a b _ _ (strlit "sat_word") _ _ r Ar6 C5 Ms S5 B5 R5 Good)
as[(Done & Saved & K)|(u6 & l6 & v6 & S6 & M6 & B6 & C6 & K6 & Keep6 & L6 & R6 & F6)];[left;exact(conj Done(conj Saved(meter_cells_chain h u5 _ ev G5 K)))|].
apply(Back _ _ F6).
pose proof(meter_cells_chain h u5 u6 ev G5 K6)as G6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(cache_reader_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u6 l6 h root stack ev rec tail l a b _ _ (strlit "words_of") _ _ r Ar7 C6 Ms S6 B6 R6 Good)
as[(Done & Saved & K)|(u7 & l7 & v7 & S7 & M7 & B7 & C7 & K7 & Keep7 & L7 & R7 & F7)];[left;exact(conj Done(conj Saved(meter_cells_chain h u6 _ ev G6 K)))|].
apply(Back _ _ F7).
pose proof(meter_cells_chain h u6 u7 ev G6 K7)as G7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(cache_reader_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u7 l7 h root stack ev rec tail l a b _ _ (strlit "extend_memory_cost1") _ _ r Ar8 C7 Ms S7 B7 R7 Good)
as[(Done & Saved & K)|(u8 & l8 & v8 & S8 & M8 & B8 & C8 & K8 & Keep8 & L8 & R8 & F8)];[left;exact(conj Done(conj Saved(meter_cells_chain h u7 _ ev G7 K)))|].
apply(Back _ _ F8).
pose proof(meter_cells_chain h u7 u8 ev G7 K8)as G8.
pose proof(Keep8 Buf7)as Buf8.
destruct(cache_access_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u8 l8 h root stack ev rec tail l a b _ _ _ _ r C8 Ms S8 B8 R8 Good)
as[(Done & Saved & K)|(u9 & l9 & v9 & S9 & M9 & B9 & C9 & K9 & Keep9 & L9 & R9 & F9)];[left;exact(conj Done(conj Saved(meter_cells_chain h u8 _ ev G8 K)))|].
apply(Back _ _ F9).
pose proof(meter_cells_chain h u8 u9 ev G8 K9)as G9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(cache_reader_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u9 l9 h root stack ev rec tail l a b _ _ (strlit "add_sat") _ _ r Ar10 C9 Ms S9 B9 R9 Good)
as[(Done & Saved & K)|(u10 & l10 & v10 & S10 & M10 & B10 & C10 & K10 & Keep10 & L10 & R10 & F10)];[left;exact(conj Done(conj Saved(meter_cells_chain h u9 _ ev G9 K)))|].
apply(Back _ _ F10).
pose proof(meter_cells_chain h u9 u10 ev G9 K10)as G10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact C10|];split;[exact G10|]]]]].
split.
- unfold has_word in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat (rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold has_word;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QcQj.

Module QcQk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QpU QazX Qcay QcQj QQY Q1j QkH QZA QJf QNL QaAm Qna Qas Qel QY QU Qav QkY Qcj Qct Qak Qmd Qa4 QbC QqJ QgV QQ QcZ QcW Qea Qab Qai QJ Qac Qag Qbx Qaa QN QG Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem cache_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
cache_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Cache Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(cache_copy_bindings h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb Cache Ms Buf Bh Run0 Good)
as[(Done & Saved & K)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & Cache3 & K3 & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact Saved|intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K)]. }
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(cache_frame_eq l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3 (cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_charge u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf Cache3)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_charge u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I Cache3)as Cache4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(local_warm_prefix u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") ws item kb
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) Cache4 A4 C4 E5)as Cache5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Cache5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.
End QcQk.

Module QcQl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU Qiq Q1j QkH Qah Qic Qct QEH QQ QcW Qrp QJ QN QeP QG Qax Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Lemma cache_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ws item kb:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x t K _ Dom Be _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (expand_body,u) (proj1 M) eq_refl _ _ Body).
- intros addr Bound;apply Low;change(w2n heap_limit)with scratchStart;lia.
Qed.
End QcQl.

Module Qcyd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 Qzg QpU Qa8I QaCN QQY QkH Qas QT QU QaXT QaFL Qap Qak Qja Qsi QQ QcZ Qa7 Qab Qai QJ Qde QhW Qg6 Qac Qaa QaH QN QG Qaz Qao Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_cache input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->cache_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
cache_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr High Fit Run.
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)en).
{ eapply Qaa.reached_trans;[exact Visit|rewrite Sh;exact In]. }
pose proof(get_account_cache input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia) Work Sponge target Kp Kb Kaddr
(cache_frame_eq ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix))as CacheZ.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(cache_frame_eq last1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(get_code_cache en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2 (cache_frame_eq z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
apply(cache_frame_eq last2 last1 ws row kb bs pl rows n bo arr tx log builder msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(cache_frame_eq u2 last2 ws row kb bs pl rows n bo arr tx log builder msg fence first Final(cache_frame_eq z2 u2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache2)).
Qed.
End Qcyd.

Module QcQm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU QcQk QcQl Qcyd QQY QkH QZA Qa6Y Qa4w Qa0F QJf QNL Qas QT QU QpB Qic Qap QkY QZ Qct Qak QEH Qa4 QQ Qa7 QcW Qab Qai QJ QaY Qde Qac Qag Qbx Qaa QN QbhG QG QgK Qao Qax Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem cache_copy_lookup input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->cache_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first /\(len_aligned h ev ->metered_stack h u ev rec) /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Work Cache Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(cache_copy_charge input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Root Buf Bh U P Cache Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & CacheX & Gx & Addr & Rx & F)].
{ left;exact Done. }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(cache_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb
C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(reached_return_time _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(ext_code_cache input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys CodeSite U P (N.le_trans _ _ _ Time Ct) Sponge Work
(cache_frame_eq y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY) RM CodeCache Idx Order Kaddr Hi Fit Body)as CacheZ.
destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys (reached_trans _ _ _ _ _ _ At In) U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en en z (ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_trans _ _ _ _ _ _ At In) (reached_root _ _) U P Time Sponge Ix Order Kaddr (or_introl(conj Hi Fit)) Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:len_aligned h ev ->metered_stack h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached QG.entry_call start expand_body dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start dx C Inside)as(amount & Arg & Small).
pose proof(metered_expansion start h ev rec Ms Fr Gap dx y amount rv Inside M (Gx Al)
(proj1(proj1(proj1(proj2 Bx)))) Bf Ba Arg Small Eval)as Gy.
pose proof(metered_data h y u5 ev rec (f_equal (@memory_globals _)Frame)Gy)as G5.
refine(metered_fields h u5 u ev rec G5 (proj1(proj1(proj1(proj2 Bz)))) _).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(cache_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QcQm.

Module QcQn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QpU QazX QaCN Q1j QkH QZA Q1g Qpz Qamb Qel QT Qyx Qa6Z Qct Qa4 QbC Qt8 QQ QcW Qea Qab Qcu Qan QJ Qbt Qag QbE QN Qqc QgK Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(load_table(memory x)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).

Lemma cache_copy_buffer {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r ws item kb:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x z _ _ D B Low Cache).
- intros;rewrite G;reflexivity.
- rewrite G;reflexivity. }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma cache_copy_tail {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r ws item kb:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);exact(conj(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(buffer_data_transfer s t ev E Fp)(cache_data_eq s t ws item kb bs pl rows n bo arr tx log builder msg fence first E D H G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(cache_copy_buffer u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o ws item kb K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Cache))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Cache))E Logic.I)as(I & _ & K).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End QcQn.

Module Qb2C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qiq QQY Q1j QkH QOm QY QT Qah QU Qnp QL1 Qee Qap QaU Qaq Qak Qmd Qja Qa4 QqJ Qeg QgV QQ Qa7 QcW QbO QjJ Qab Qai QaO Qcu QJ Qac Qag Qlj QmR Qaa Q0L QN QEz QG QaF Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Theorem simple_cache {F} root(start s t:state 64 F) op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first:
List.In op simple_ops ->reached root start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let C:=fun x:state 64 F=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let Q:=fun x=>startup_stack x ev rec /\C x in
(forall h y r,reached root start (function_body(simple_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->Q y) ->
evaluate(frame_dispatch_call,s)=(None,t) ->C t.
Proof.
intros Byte Site Fetch M Fr Lo Gap C Q Body Call.
pose proof(reached_dispatch_entry root start s t _ (proj1 M) Site Fetch Call)as At.
set(en:=dispatch_entry s(n2w op))in *.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }

assert(Post:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y Eq (St & K);split.
- exact(startup_stack_data x y ev rec (f_equal (@memory_globals F) Eq) St).
- exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq K). }
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good;destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen root start en z op _ _ ret(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop At Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen root start en z op _ _ exn(simple_route op Byte)(simple_fn op Byte)(proj1 M)Hop At Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Post y z Fin(Body h y _ Visit Eq Eval eq_refl)). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w op) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Post z (set_locals (locals s) z) eq_refl (Transfer z _ Run Logic.I))).
- pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Post z entry eq_refl(Transfer z _ Run eq_refl))as((Ev & Cur & Empty & _) & Cache).
destruct(exception_catalog_footprint entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
refine(cache_frame_eq u t ws item kb bs pl rows n bo arr tx log builder msg fence first End _).
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first entry u _ _ D B _ Cache).
+ intros key I;apply Keys;apply in_or_app;now left.
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
+ intros q Bound;apply Words;lia.
Qed.

Theorem selfbalance_dispatch_cache input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
(forall h,reached main sys body h ->state_frame h=state_frame s ->w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame t) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.

assert(K:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,s) (proj1 Ms) eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(cache_frame_eq t (state_frame t) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(simple_cache main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as(_ & Lh).
pose proof(cache_frame_eq (state_frame s) h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
assert(Mem:memory h=memory s)by exact(f_equal (@memory 64 _) Eq).
assert(Ch:gas_cell h ev 112=Word cm)by(unfold gas_cell;rewrite Mem;exact C).
assert(Th:gas_cell h cm 32=Word target)by(unfold gas_cell;rewrite Mem;exact Target).
destruct(selfbalance_cache input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb
D Sys Site U V Time Floor Order N Lim Ch Th (TK h Site Eq) Work
(conj Ch0(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))) Run Good)as(Cy & Jy & _).
exact(conj(proj1(proj1(proj1 Jy)))Cy).
Qed.
End Qb2C.

Module Qcaz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbp QpU Qcax QQY QkH QbfB Q42 Qas QY QU Qct Qa4 QQ QJ Qac QN.
Import QakR.
Import QbV9 QbyS QbWa QbyR.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem placed_copy_bindings {F}(h t:state 64 F) q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:
placed_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped h ->placed_frame_buffer h ev ->bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\meter_cells h t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first /\meter_cells h u ev /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros C0 Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=> bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\meter_cells h t ev \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\placed_frame_buffer u ev /\bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first /\meter_cells h u ev /\
has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
change (Post t).
assert(Back:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Frame [(Fin & Saved & K)|(u & last & c & A & M & Buf & I & Saved & K & D & C & E & Eq)].
- left;split;[exact(bal_inv_frame h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[exact(placed_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Saved)|].
intros i Off;unfold gas_cell;rewrite(f_equal (@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj Saved(conj K(conj D(conj C(conj E(eq_trans Frame Eq)))))))))). }
assert(G0:meter_cells h h ev)by(intros i I;reflexivity).
pose proof(reached_root (copy_bindings q) h)as S0.
unfold copy_bindings in S0,Run.
destruct(placed_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done & Saved & K)|(u1 & l1 & v1 & S1 & M1 & B1 & C1 & K1 & Keep1 & L1 & R1 & F1)];[left;exact(conj Done(conj Saved(meter_cells_chain h h _ ev G0 K)))|].
apply(Back _ _ F1).
pose proof(meter_cells_chain h h u1 ev G0 K1)as G1.
pose proof(Keep1 Buf0)as Buf1.
destruct(placed_mask_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & C2 & K2 & Keep2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
pose proof(meter_cells_chain h u1 u2 ev G1 K2)as G2.
pose proof(Keep2 Buf1)as Buf2.
destruct(placed_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done & Saved & K)|(u3 & l3 & v3 & S3 & M3 & B3 & C3 & K3 & Keep3 & L3 & R3 & F3)];[left;exact(conj Done(conj Saved(meter_cells_chain h u2 _ ev G2 K)))|].
apply(Back _ _ F3).
pose proof(meter_cells_chain h u2 u3 ev G2 K3)as G3.
pose proof(Keep3 Buf2)as Buf3.
destruct(placed_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u3 l3 h root stack ev rec tail l a b _ _ _ r C3 Ms S3 B3 R3 Good)
as[(Done & Saved & K)|(u4 & l4 & v4 & S4 & M4 & B4 & C4 & K4 & Keep4 & L4 & R4 & F4)];[left;exact(conj Done(conj Saved(meter_cells_chain h u3 _ ev G3 K)))|].
apply(Back _ _ F4).
pose proof(meter_cells_chain h u3 u4 ev G3 K4)as G4.
pose proof(Keep4 Buf3)as Buf4.
destruct(placed_pop_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u4 l4 h root stack ev rec tail l a b _ _ _ r C4 Ms S4 B4 R4 Good)
as[(Done & Saved & K)|(u5 & l5 & v5 & S5 & M5 & B5 & C5 & K5 & Keep5 & L5 & R5 & F5)];[left;exact(conj Done(conj Saved(meter_cells_chain h u4 _ ev G4 K)))|].
apply(Back _ _ F5).
pose proof(meter_cells_chain h u4 u5 ev G4 K5)as G5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(placed_reader_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u5 l5 h root stack ev rec tail l a b _ _ (strlit "sat_word") _ _ r Ar6 C5 Ms S5 B5 R5 Good)
as[(Done & Saved & K)|(u6 & l6 & v6 & S6 & M6 & B6 & C6 & K6 & Keep6 & L6 & R6 & F6)];[left;exact(conj Done(conj Saved(meter_cells_chain h u5 _ ev G5 K)))|].
apply(Back _ _ F6).
pose proof(meter_cells_chain h u5 u6 ev G5 K6)as G6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(placed_reader_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u6 l6 h root stack ev rec tail l a b _ _ (strlit "words_of") _ _ r Ar7 C6 Ms S6 B6 R6 Good)
as[(Done & Saved & K)|(u7 & l7 & v7 & S7 & M7 & B7 & C7 & K7 & Keep7 & L7 & R7 & F7)];[left;exact(conj Done(conj Saved(meter_cells_chain h u6 _ ev G6 K)))|].
apply(Back _ _ F7).
pose proof(meter_cells_chain h u6 u7 ev G6 K7)as G7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(placed_reader_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u7 l7 h root stack ev rec tail l a b _ _ (strlit "extend_memory_cost1") _ _ r Ar8 C7 Ms S7 B7 R7 Good)
as[(Done & Saved & K)|(u8 & l8 & v8 & S8 & M8 & B8 & C8 & K8 & Keep8 & L8 & R8 & F8)];[left;exact(conj Done(conj Saved(meter_cells_chain h u7 _ ev G7 K)))|].
apply(Back _ _ F8).
pose proof(meter_cells_chain h u7 u8 ev G7 K8)as G8.
pose proof(Keep8 Buf7)as Buf8.
destruct(placed_access_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u8 l8 h root stack ev rec tail l a b _ _ _ _ r C8 Ms S8 B8 R8 Good)
as[(Done & Saved & K)|(u9 & l9 & v9 & S9 & M9 & B9 & C9 & K9 & Keep9 & L9 & R9 & F9)];[left;exact(conj Done(conj Saved(meter_cells_chain h u8 _ ev G8 K)))|].
apply(Back _ _ F9).
pose proof(meter_cells_chain h u8 u9 ev G8 K9)as G9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(placed_reader_step ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u9 l9 h root stack ev rec tail l a b _ _ (strlit "add_sat") _ _ r Ar10 C9 Ms S9 B9 R9 Good)
as[(Done & Saved & K)|(u10 & l10 & v10 & S10 & M10 & B10 & C10 & K10 & Keep10 & L10 & R10 & F10)];[left;exact(conj Done(conj Saved(meter_cells_chain h u9 _ ev G9 K)))|].
apply(Back _ _ F10).
pose proof(meter_cells_chain h u9 u10 ev G9 K10)as G10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact C10|];split;[exact G10|]]]]].
split.
- unfold has_word in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat (rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold has_word;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End Qcaz.

Module Qck7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QpU QazX Qcay QcQj QQY Q1j QkH QZA QJf QNL QaAm Qna Qas Qel QY QU Qav QkY Qcj Qct Qak Qmd Qa4 QbC QqJ QgV QQ QcZ QcW Qea Qab Qai QJ Qac Qag Qbx Qaa QN QG Qax.
Import QakR.
Import QbV9 QbyS QbWa QbyR Qcaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem placed_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
placed_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\placed_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Cache Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(placed_copy_bindings h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb Cache Ms Buf Bh Run0 Good)
as[(Done & Saved & K)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & Cache3 & K3 & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact Saved|intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K)]. }
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(placed_frame_eq l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3 (placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_charge u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf Cache3)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_charge u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I Cache3)as Cache4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(local_warm_placed u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") ws item kb
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) Cache4 A4 C4 E5)as Cache5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Cache5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.
End Qck7.

Module Qck8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU Qiq Q1j QkH Qah Qic Qct QEH QQ QcW Qrp QJ QN QeP QG Qax Qae.
Import QakR.
Import QbV9 QbyS QbWa QbyR Qcaz Qck7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qu2 Qas Qar.
Section Data.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma placed_prefix_data (s t:state 64 F):
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep (P & Cache);split.
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache P).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n heap_limit)with scratchStart in Max;lia.
- exact(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first s t Keys Ws D B Keep Cache).
Qed.
End Data.

Lemma placed_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ws item kb:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
refine(placed_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x t K _ Dom Be _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (expand_body,u) (proj1 M) eq_refl _ _ Body).
- intros addr Bound;apply Low;change(w2n heap_limit)with scratchStart;lia.
Qed.
End Qck8.

Module QcQo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU QcQk QcQl Qcyd QQY QkH QZA Qa6Y Qa4w Qa0F QJf QNL Qas QT QU QpB Qic Qap QkY QZ Qct Qak QEH Qa4 QQ Qa7 QcW Qab Qai QJ QaY Qde Qac Qag Qbx Qaa QN QbhG QG QgK Qao Qax Qae.
Import QakR.
Import QbV9 QbyS QbWa QbyR Qcaz Qck7 Qck8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem placed_copy_lookup input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
witness_cache_after_workspaces start ws ->placed_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\placed_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first /\(len_aligned h ev ->metered_stack h u ev rec) /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Work Cache Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(placed_copy_charge input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Root Buf Bh U P Cache Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & CacheX & Gx & Addr & Rx & F)].
{ left;exact Done. }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(placed_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb
C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(reached_return_time _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(ext_code_placed input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys CodeSite U P (N.le_trans _ _ _ Time Ct) Sponge Work
(placed_frame_eq y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY) RM CodeCache Idx Order Kaddr Hi Fit Body)as CacheZ.
destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys (reached_trans _ _ _ _ _ _ At In) U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en en z (ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_trans _ _ _ _ _ _ At In) (reached_root _ _) U P Time Sponge Ix Order Kaddr (or_introl(conj Hi Fit)) Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:len_aligned h ev ->metered_stack h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached QG.entry_call start expand_body dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start dx C Inside)as(amount & Arg & Small).
pose proof(metered_expansion start h ev rec Ms Fr Gap dx y amount rv Inside M (Gx Al)
(proj1(proj1(proj1(proj2 Bx)))) Bf Ba Arg Small Eval)as Gy.
pose proof(metered_data h y u5 ev rec (f_equal (@memory_globals _)Frame)Gy)as G5.
refine(metered_fields h u5 u ev rec G5 (proj1(proj1(proj1(proj2 Bz)))) _).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(placed_frame_eq z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QcQo.

Module Qdi6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QpU QazX QaCN Q1j QkH QZA Q1g Qpz Qamb Qel QT Qyx Qa6Z Qct Qa4 QbC Qt8 QQ QcW Qea Qab Qcu Qan QJ Qbt Qag QbE QN Qqc QgK Qao.
Import QakR.
Import QbV9 QbyS QbWa QbyR Qcaz Qck7 Qck8 QcQo.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(load_table(memory x)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).

Lemma placed_copy_buffer {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r ws item kb:
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\placed_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
refine(placed_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x z _ _ D B Low Cache).
- intros;rewrite G;reflexivity.
- rewrite G;reflexivity. }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma placed_copy_tail {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r ws item kb:
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\placed_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\placed_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);exact(conj(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(buffer_data_transfer s t ev E Fp)(placed_data_eq s t ws item kb bs pl rows n bo arr tx log builder msg fence first E D H G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(placed_copy_buffer u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o ws item kb K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Cache))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Cache))E Logic.I)as(I & _ & K).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(placed_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End Qdi6.

Module Qbr9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QpU QcQm QcQn QQY Qb2C QkH QaXW QaZp Q1g QOm QT Qah Qnp QL1 Qap QaU QaK Qct Qak Qmd Qa4 QqJ Qeg QgV QQ Qa7 QcW QbO QjJ Qab Qai Qcu Qan QJ QaY Qde Qac Qag Qaa Q0L QN QG QgK.
Import QakR.
Import QbV9 QbyS QbWa QbyR Qcaz Qck7 Qck8 QcQo Qdi6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem placed_extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
witness_cache_after_workspaces start ws ->placed_prefix h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\placed_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Work Cache Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(placed_copy_lookup input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Sys Site Time Order Bh Live Floor U V Work Cache Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(placed_copy_tail u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r ws item kb Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(startup_stack_data last y ev rec(f_equal (@memory_globals _)Frame)St)(placed_frame_eq last y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cl)).
Qed.

Theorem extcopy_dispatch_placed input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
witness_cache_after_workspaces start ws ->placed_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Work Input.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
refine(simple_placed_cache main sys s t 60 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 8) At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(placed_frame_eq s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
exact(placed_extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Work Ch0 Run Good).
Qed.
End Qbr9.

Module QcQp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QpU QazX QZA QbfB QJf QNL QVz QEV QbG9 QaAm Qna Qas Qel QY QU Qav QpG QkY Qcj Qct Qak Qmd QaE Qa4 QbC QqJ QgV QQ QcZ QcW Qea Qab Qai QJ Qac Qag Qbx Qaa QN QG Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem copy_charge_rows input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Before After Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact(operand_rows h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K)]. }
pose proof(operand_rows h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(rows_frame_step l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3 (rows_stack_step copy_charge u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Lf Before After Rows3)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(rows_stack_step copy_charge u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr (proj1 LF3) E Logic.I Before After Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(bal_warm_rows u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") floor kbuf address lo items
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 Before After Rows4)as Rows5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.
End QcQp.

Module QbHa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU QEV Qah Qic QIc QpG Qct QEH QaE QQ QcW Qrp QJ QaL0 QN QeP QG Qad Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Example expand_counter_frame:List.Forall expand_keeps_global rollback_counter_keys.
Proof. repeat (apply Forall_cons;[unfold expand_keeps_global;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma copy_expand_rows {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv floor kbuf address lo items:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Before After Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step x t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Rows _ _ Before After).
- constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+ unfold heap_ptr_at;rewrite(K (strlit "heap_ptr") ltac:(cbn;tauto));exact H.
+ intros addr End;apply Low;exact(N.le_trans _ _ _ End Max).
- intros key I;destruct(proj1(Forall_forall _ _)expand_counter_frame key I)as(Closed & Ok).
exact(run_keeps_key key expand_member Closed (expand_body,u) (proj1 M) Ok _ t Body).
Qed.
End QbHa.

Module QcQq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QpU QZA QcQp Qa6Y QbHa Qa4w Qcaw Qa0F QJf QNL QEV Qas QT QU QpB Qic Qap QpG QkY QZ Qct Qak QEH QaE Qa4 QQ Qa7 QcW Qab Qai QJ QaY Qac Qag Qbx Qaa QN QbhG QG QgK Qaz Qao Qax Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem copy_lookup_rows input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\(len_aligned h ev ->metered_stack h u ev rec) /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_rows input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Root Buf Bh U P Before After Rows Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & RowsX & Gx & Addr & Rx & F)].
{ left;exact Done. }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(copy_expand_rows start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(reached_return_time _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(ext_code_rows input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w
D Sys CodeSite U P (N.le_trans _ _ _ Time Ct) Sponge KeyGap After
(rows_frame_step y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY) RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys (reached_trans _ _ _ _ _ _ At In) U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en en z (ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_trans _ _ _ _ _ _ At In) (reached_root _ _) U P Time Sponge Ix Order Kaddr (or_introl(conj Hi Fit)) Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:len_aligned h ev ->metered_stack h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached QG.entry_call start expand_body dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start dx C Inside)as(amount & Arg & Small).
pose proof(metered_expansion start h ev rec Ms Fr Gap dx y amount rv Inside M (Gx Al)
(proj1(proj1(proj1(proj2 Bx)))) Bf Ba Arg Small Eval)as Gy.
pose proof(metered_data h y u5 ev rec (f_equal (@memory_globals _)Frame)Gy)as G5.
refine(metered_fields h u5 u ev rec G5 (proj1(proj1(proj1(proj2 Bz)))) _).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(rows_frame_step z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QcQq.

Module QbfH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QpU QazX QZA Q1g QVz QEV Qpz Qamb Qel QT Qyx Qa6Z QpG Qct QaE Qa4 QbC Qt8 QQ QcW Qea Qab Qcu Qan QJ Qbt Qag QbE QN Qqc QgK Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(load_table(memory x)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).

Lemma copy_buffer_rows {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r floor kbuf address lo items:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Before After Rows Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(operand_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After (conj G(conj D(conj B Low))) Rows). }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Lemma copy_tail_rows {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r floor kbuf address lo items:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Before After Rows M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\floored_rows u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);exact(conj(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(buffer_data_transfer s t ev E Fp)(operand_rows s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After (conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_rows u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o floor kbuf address lo items Before After K
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy Cells)). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I & _ & K).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(rows_stack_step copy_pc y z ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items CheckPC My Fr St R Lf Before After K).
Qed.
End QbfH.

Module QcaA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QpU QcQq QaXW QaZp Q1g QbfH Qazz QEV QT Qnp Qap QpG QaU QaK Qct Qak Qmd QaE Qa4 QqJ Qeg QgV QQ Qa7 QcW QbO QjJ Qab Qai Qcu Qan QJ QaY Qac Qag Qaa QN QG QgK Qaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem extcopy_body_rows input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\floored_rows y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Rows Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(copy_lookup_rows input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Rows Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(copy_tail_rows u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r floor kbuf address lo items Before After Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(startup_stack_data last y ev rec(f_equal (@memory_globals _)Frame)St)(rows_frame_step last y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame Cl)).
Qed.

Theorem extcopy_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready s ->placed_frame_buffer s ev ->
reached QG.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
refine(simple_rows_dispatch main sys s t root stack ev rec tail 60 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 8) At Fetch Ms N Lo Before After _ Call).
intros h y r Site Eq Run Good.
pose proof(indexed_stack_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq (conj St Ix))as(_ & Ih).
pose proof(linked_frame_transfer s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq (conj St L))as LF.
pose proof(rows_frame_step s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Ch0.
change(reached main sys (function_body guestFn_op_extcodecopy)h)in Site.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(rj_frame s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Bh.
assert(Rh:copy_ready h).
{ intros child A;change(copy_range_check(memory(state_frame h))child=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)child);rewrite <-Eq;exact A. }
destruct(extcopy_body_rows input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Rh Bh Sys Site U V Time Floor Order (conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih))) Before KeyGap After Ch0 Run Good)as(Stack & Ry);exact(conj Ry Stack).
Qed.
End QcaA.

Module QcQr.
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
Import Qck6 Qbpa QFS QawR Qt9 Qrq Qas QT Qap QaU QaK Qts QaE QpV QQ QaS QbO Qai QJ Qaa QN QG Qaz.
Import Qbr9 QcaA.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem extcopy_storage_layout_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 60)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n(block_key_address bs)+64<=w2n log ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time Funding Floor Fetch Call After Before Joint KeyGap
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
destruct(extcopy_dispatch_placed input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Copy Buf Root Site U P Time Floor Order N Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Fetch Call Work (conj Placed Prefix))as(Pt & Ct).
exists ws,item,L0;refine(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 _)))))).
exact(extcopy_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first (n2w 0) address lo L0
D Copy Buf Root Site U P Time Floor Order N Lo (conj X(conj C(fun addr _=>eq_refl))) Ix L Fetch Call Before KeyGap After Live).
Qed.
End QcQr.

Module Q0E.
Import QjM.
Import Qcb QcJ.
Import QawR QrB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG Qiq QcA QbG7 QFS QGN QOm QS7 Qas QT Qmt Qg1 Qah QC8 QU QL1 QaU Qbf QbM Qaq Qc5 Qmk Qb4 Qdi QbB QQ Qrk QaS QdL Qab QaB QeI Qcu Qaf QJ Qde Qac QSg QbdC Qaa Q0L QN Qam QG Qad Qdn.
Import Qcam QbCw QUD.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import BBCopy QFS Qbax Qt9 QpX QAg QbyN Qas QT Qap Qq6 QaU QaK QaE QpV QQ QaS Qai QeI QJ Qaa QN QG Qaz QdJ.
Import QbQl Qrq QoH Qja QGJ Q0L QL1 Qk6.
Import QbV8 QcQb QcQc Qu2 QQY QEV QiE.
Import HostMemory.

Lemma storage_layout_frame {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->state_frame y=state_frame x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Eq (ws & item & L & Work & PW & Placed & Loc & C & Sep & Rows).
exists ws,item,L;refine(conj Work(conj PW(conj (cache_placed_eq x y ws bs Eq Placed)(conj Loc(conj _(conj Sep _)))))).
- exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Eq C).
- exact(rows_frame_step x y bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo L Before After Eq Rows).
Qed.

Import QcQd Qgz QcQe QcQf Qbvz QtH QsK Qaeb QnJ Qkd.
Import Qau8 Qck3 QcQg QcQi QcQr QV4.
Definition storage_pending {F}(a:state 64 F)(op:word 8):Prop:=
~priced_stack_at a op /\List.In(w2n op)after_accounts.

Import ListNotations.
Lemma storage_after_accounts v:
~(v=49 \/v=63 \/v=59) ->v<>60 ->(v=93 \/List.In v beacon_writer_bytes) ->
List.In v after_accounts.
Proof.
intros Other Copy Cases.
assert(Check:forallb(fun n=>existsb(N.eqb n)(49::63::59::60::after_accounts))(93::beacon_writer_bytes)=true)by(vm_compute;reflexivity).
assert(I:List.In v (93::beacon_writer_bytes))by(destruct Cases as[->|I];[now left|now right]).
pose proof(proj1(forallb_forall _ _)Check v I)as H.
apply existsb_exists in H as(n & In & E);apply N.eqb_eq in E;subst n.
destruct In as[Eq|[Eq|[Eq|[Eq|In]]]];[exfalso;apply Other;left;auto|exfalso;apply Other;right;left;auto|exfalso;apply Other;right;right;auto|congruence|exact In].
Qed.

 
 
Inductive layout_trace {F}(head:state 64 F)(C:state 64 F->Prop):state 64 F ->Prop:=
| layout_initial:layout_trace head C (initial_frames head)
| layout_next x y:layout_trace head C x ->Qb4.driver_prefix head x ->
enters_loop frame_guard x=true ->C x ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
layout_trace head C y.

Definition layout_past {F}(head:state 64 F)(C:state 64 F->Prop)(a b:state 64 F):=
exists pre,layout_trace head C pre /\enters_loop frame_guard pre=true /\
state_frame a=state_frame(dec_clock pre) /\clock b<clock pre.







Import Qbvz Q8F.
End Q0E.

Module QaXY.
Import asm.
Import QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG Qiq QcA QbG7 QFS QGN QOm QS7 Qas QT Qmt Qg1 Qah QC8 QU QL1 QaU Qbf QbM Qaq Qc5 Qmk Qb4 Qdi QbB QQ Qrk QaS QdL Qab QaB QeI Qcu Qaf QJ Qde Qac QSg QbdC Qaa Q0L QN Qam QG Qad Qdn.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import QbyQ QwH Qu2 Qrq QkH QEV Qaeb QaE QiE QxP.

Import QN QU Qaq QQ QJ QZ QaK QaG QbH Qnz Qc6 QpV Qmd Qct QaW QqX QLb Qb5 Qbo QbVY QpX Qr0 Qlj Qby Qas.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qbk QeP QIf QiL Qae.
Section StorageSuffix.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Definition storage_keys:=strlit "ws"::(table_global_keys++rollback_counter_keys).
Lemma storage_high_frame (a b:state 64 F):
memaddrs b=memaddrs a ->be b=be a ->
(forall k,List.In k storage_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
(forall q,w2n q+8<=scratchStart ->memory b q=memory a q) ->Layout a ->Layout b.
Proof.
intros D B Keep Words (ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)
by(intros k I;apply Keep;right;apply in_or_app;now right).
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)
by(intros k I;apply Keep;right;apply in_or_app;now left).
pose proof C as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in P;rewrite H in P;injection P;auto).
subst h.
assert(W:forall q,w2n q+8<=w2n hp ->memory b q=memory a q)by(intros;apply Words;change(w2n heap_limit)with scratchStart in Max;lia).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab a b ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(rows_heap_step a b hp hp bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact W]. }
split.
+ exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(cache_regions_frame a b hp hp ws item R (N.le_refl _) _ D B _).
* apply Keep;now left.
* intros c len q Seg Fit;apply W.
pose proof(cache_regions_fit a hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame a b bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Lay Hb Al (conj(N.le_refl _)Max) _ _ D B _).
* apply Keys;cbn;tauto.
* apply Keys;cbn;tauto.
* intros q Cell;apply W;exact(lookup_layout_below a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Lay q Cell).
Qed.

Lemma storage_switch (a b:state 64 F) parent previous:
state_frame b=state_frame(switch_parent a parent previous) ->Layout a ->Layout b.
Proof.
intros Eq;apply storage_high_frame.
- exact(f_equal (@memaddrs _ _) Eq).
- exact(f_equal (@be _ _) Eq).
- intros k InK;rewrite(f_equal (@globals _ _) Eq : globals b=globals(switch_parent a parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold storage_keys,table_global_keys,rollback_counter_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity.
- intros q _;exact(f_equal(fun z:state 64 F=>memory z q)Eq).
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_copy)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)cleanup_release)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma storage_copy(s t:state 64 F) hi:
mapped s ->hi+32<dimword 64 ->selected_output_range s scratchStart hi ->
evaluate(cleanup_copy,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(selected_copy_frame s t scratchStart hi(proj1 M) End Range Run)as K.
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(full_globals_sound _ _ (preserves_key_sound _ 8) _ ((proj1(forallb_forall _ _))copy_registered _ Kk) s t _ (proj1 M) Run). }
eapply storage_high_frame;[exact Dom|exact Be|exact Keys|intros;apply K;now left|exact Gi].
Qed.
Local Example release_writes_checked:checked_writes cleanup_release=true.
Proof. vm_compute;reflexivity. Qed.
Lemma storage_release(s t:state 64 F) (ev:word 64) r:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(cleanup_release,s)=(r,t) ->Layout s ->Layout t.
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

eapply storage_high_frame;[exact Dom|exact Be|exact Keys|intros;apply HK;lia|exact Gi].
Qed.
End StorageSuffix.
Import QlY QEv Qnu Qcs QtP QsD Qug QbC Qah Qcn Ql7 QaK.
Import QbVX Qwf Qy8 Q1d QY.
Section Dispatch.
Context {F:Type}(initial:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let Good:=fun s=>storage_layout initial s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma storage_before_release root(start s t:state 64 F) kind r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
evaluate(dispatch_before_release,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold dispatch_before_release in Run;apply(if_zero_enter _ _ _ _ _ _ G)in Run.
pose proof(false_branch_reached _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->selected_output_range u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms failed_message_arm u o (or_introl eq_refl)Arm Pick OK)|apply(Arms returned_message_arm u o (or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u (Some q) Pick Flow)).

- destruct(Transfer u None Pick (or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(storage_copy initial bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t hi
(mapped_preserved _ _ _ _ Pick M) End (Imp eq_refl) Run Gu).
+ exfalso;exact(cleanup_helpers_avoid_evm cleanup_copy ltac:(unfold checked_cleanup_helpers;cbn[List.In];tauto) u t exn (eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M)) Run).
Qed.


Theorem storage_message_dispatch root(start s t:state 64 F) kind ev r hi:
mapped s ->has_word s(strlit "kind")kind ->kind<>n2w 2 ->reached root start finish_dispatch s ->
frame_record ev ->active_child s ev ->hi+32<dimword 64 ->
(forall p u o,(p=failed_message_arm \/ p=returned_message_arm) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->selected_output_range u scratchStart hi)) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>storage_before_release root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u ev).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(storage_release initial bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t ev _
Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.



Import Qafi QcY Qc2 Q0E.
Theorem storage_message_finish (s t:state 64 F) child rec parent previous kind message result:
mapped s ->Good s ->startup_stack s child rec ->frame_link s rec parent previous kind message ->kind<>n2w 2 ->
frame_record parent ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
(forall u,state_frame u=state_frame(switch_parent s parent previous) ->
reached finish_body s finish_dispatch u ->active_child u parent ->has_word u(strlit "kind")kind ->
has_word u(strlit "child")child ->has_word u(strlit "msg")message ->
has_word u(strlit "out_start")(load_table(memory s)rec 72) ->
has_word u(strlit "out_size")(load_table(memory s)rec 80) ->
mapped u ->Good u ->
forall p v o,(p=failed_message_arm \/ p=returned_message_arm) ->reached finish_body s p u ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good v /\(o=None ->selected_output_range v scratchStart (w2n parent))) ->Good t.
Proof.
intros M Gs Stack Link Kind Fr Flow Run Arms.
assert(OK:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(message_parent_saved_words s t child rec parent previous kind message result OK (proj1(proj2 Stack))(proj1 Stack) Link Kind Run)
as(u & last & At & Ev & Cur & Ch & Ki & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Gu:Good u)by exact(storage_switch initial bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Gs).
pose proof Fr as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
apply(storage_layout_frame initial last t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (eq_sym End)).
exact(storage_message_dispatch finish_body s u last kind parent result (w2n parent) Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia) (Arms u Frame At Ev Ki Ch Ms Off Size Mu Gu) Flow Dispatch).
Qed.
End Dispatch.
End QaXY.

Module QbhK.
Import QY.
Import asm.
Import QbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmG Qiq QcA QbG7 QFS QGN QOm QS7 Qas QT Qmt Qg1 Qah QC8 QU QL1 QaU Qbf QbM Qaq Qc5 Qmk Qb4 Qdi QbB QQ Qrk QaS QdL Qab QaB QeI Qcu Qaf QJ Qde Qac QSg QbdC Qaa Q0L QN Qam QG Qad Qdn.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import QbyQ QwH Qu2 Qrq QkH QEV Qaeb QaE QiE QxP.

Import QN QU Qaq QQ QJ QZ QaK QaG QbH Qnz Qc6 QpV Qmd Qct QaW QqX QLb Qb5 Qbo QbVY QpX Qr0 Qlj Qby Qas.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qbk QeP QIf QiL Qae.
Import QamV QpG QiZ QaXY Qar QaH.
Import QbK Qef QcA Qdn QyY Q8F QF6 Qhl.
Lemma switched_cache_identity {F}(ep en u:state 64 F)parent previous ws item w q:
state_frame en=state_frame ep ->state_frame u=state_frame(switch_parent en parent previous) ->
live_cache ep ws item ->live_cache u w q ->q=item.
Proof.
intros Same Frame (h & _ & _ & _ & _ & C) (stop & _ & _ & _ & _ & Key & (_ & Slot) & _ & _ & B & W & S & T).
assert(Mem:memory u=memory ep)by exact(eq_trans (f_equal (@memory _ _) Frame) (f_equal (@memory _ _) Same)).
assert(G:FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals ep)(strlit "ws")).
{ rewrite(f_equal (@globals _ _) Frame : globals u=globals(switch_parent en parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite <-(f_equal (@globals _ _) Same : globals en=globals ep);reflexivity. }
destruct(cache_regions_frame ep u h h ws item C (N.le_refl _) G
(eq_trans (f_equal (@memaddrs _ _) Frame) (f_equal (@memaddrs _ _) Same))
(eq_trans (f_equal (@be _ _) Frame) (f_equal (@be _ _) Same)) ltac:(intros;now rewrite Mem))
as(K & (_ & P) & _ & _ & B' & W' & S' & T').
rewrite K in Key;injection Key as <-.
refine(reusable_address_unique u stop h q item
(conj B(conj W(conj S(fresh_contents_reusable _ _ _ _ _ _ T))))
(conj B'(conj W'(conj S'(fresh_contents_reusable _ _ _ _ _ _ T')))) _).
congruence.
Qed.

Definition parked_cache_overlap {F}(s:state 64 F)parent (msg:word 64):Prop:=
exists ws item b len c k,live_cache s ws item /\packet_allocations s parent b len /\
instance_segments item c k /\w2n msg+176<=w2n b /\w2n msg+176<=w2n c /\~segment_apart b len c k.

Lemma overlap_before_switch {F}(x ep en u:state 64 F)parent previous bs tx msg fence first pl ws item:
state_frame en=state_frame ep ->state_frame u=state_frame(switch_parent en parent previous) ->
live_cache x ws item ->live_cache ep ws item ->cache_locations pl bs msg item ->w2n bs<=w2n msg ->
reserved_log en bs tx msg fence first parent ->reserved_chain u bs tx msg fence first [(parent,previous)] ->
(forall b len,packet_allocations en parent b len ->packet_allocations x parent b len) ->
forall w q,live_cache u w q ->~apart_from(packet_allocations u parent)q ->parked_cache_overlap x parent msg.
Proof.
intros Same Frame Old New Loc Low Log (owns & _ & Del) Back w q C Fail.
pose proof(switched_cache_identity ep en u parent previous ws item w q Same Frame New C)as E;subst q.
apply NNPP;intro No;apply Fail.
intros b len c k Alloc Seg;apply NNPP;intro Bad;apply No.
assert(Mem:memory u=memory en)by exact(f_equal (@memory _ _) Frame).
assert(A:packet_allocations en parent b len).
{ unfold packet_allocations,relocated_segment,gas_cell in Alloc|-*;now rewrite Mem in Alloc. }
assert(High:w2n msg+176<=w2n b).
{ destruct Alloc as[D|V];[exact(proj2(Del parent previous (or_introl eq_refl) b len D))|].
destruct V as(l & cap & Slot & Data & Size & Small & Heap & _).
unfold gas_cell in Slot,Data,Size;rewrite Mem in Slot,Data,Size.
exact(proj1(Log l b cap Slot Data Size Small Heap)). }
exists ws,item,b,len,c,k;refine(conj Old(conj (Back b len A)(conj Seg(conj High(conj _ Bad))))).
destruct(Loc c k Seg)as[(_ & End)|OK];[exfalso;apply Bad;right;lia|exact OK].
Qed.
End QbhK.

Module Qh6.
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
Import QN QbQg QbyF Qq6 QpG QoH Qar QbK QvM.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QbhK QbV3 QbCw Qrq QcA QkH QUD QF6 QY QaK QbK Qef Qam.

Lemma live_cache_unique {F}(s:state 64 F)ws item w q:
live_cache s ws item -> live_cache s w q -> w=ws /\q=item.
Proof.
intros(top & _ & _ & _ & _ & K & (_ & P) & _ & _ & B' & W' & S' & T')
(stop & _ & _ & _ & _ & Key & (_ & Slot) & _ & _ & B & W & S & T).
rewrite K in Key;injection Key as <-;split;[reflexivity|].
refine(reusable_address_unique s stop top q item
(conj B(conj W(conj S(fresh_contents_reusable _ _ _ _ _ _ T))))
(conj B'(conj W'(conj S'(fresh_contents_reusable _ _ _ _ _ _ T')))) _).
congruence.
Qed.

Definition storage_log_obstruction {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
beacon_log_residual s bs pl rows n bo arr tx log buf address msg fence first lo \/
exists ev,active_child s ev /\parked_cache_overlap s ev msg.

Lemma log_layout_obstruction {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~scratch_log s ->
~log_layout_ready s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_log_obstruction s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(ws & item & L & _ & _ & Placed & Loc & Prefix & _) Heap Bad.
destruct(classic(beacon_log_ready s bs pl rows n bo arr tx log buf address msg fence first lo))as[Ready|Missing].
2:{ left;exact(log_residual s bs pl rows n bo arr tx log buf address msg fence first lo Missing). }
right;apply NNPP;intro No;apply Bad;split;[|exact Ready].
destruct Ready as[Scratch|(Res & _)];[contradiction|].
split;[exact Res|].
intros ev Act l data cap Slot Data Size Small D w q C b len Seg.
destruct(live_cache_unique s ws item w q (proj1 Prefix) C)as(-> & ->).
destruct(Res ev Act l data cap Slot Data Size Small D)as(High & _).
pose proof Prefix as((h & _ & _ & _ & _ & _ & (_ & WordAt) & _ & Earlier & _) & _ & _ &
hp & os & fs & wm & (_ & _ & _ & BT & TF & FM & _) & _).
destruct Seg as[(-> & ->)|Seg].
- destruct Placed as(lo0 & hi & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in WordAt;rewrite Id in WordAt;injection WordAt as Eq;subst tab;left;lia.
- destruct(Loc b len Seg)as[(_ & Early)|Late];[left;lia|].
apply NNPP;intro Conflict;apply No;exists ev;split;[exact Act|].
exists ws,item,data,(8*cap),b,len;split;[exact(proj1 Prefix)|split].
+ right;exists l,cap;auto 8.
+ refine(conj Seg(conj High(conj Late _)));unfold segment_apart in *;tauto.
Qed.
End Qh6.

Module QbdQ.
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
Import QN QbQg QbyF Qq6 QpG QoH Qar QbK QvM.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import QbdN QbV3 QWr QSh QSs Qb2s QauH Qh6 QbhK QaK Qas Qdm QamV.

Section Logs.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Safe:=(fun ev=>packet_live s s ev bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo).

Lemma joint_log_from_packets ev parent:
Safe ev ->Safe parent ->
joint_log_rows s ev parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Active Parent.
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo Active)as(L & A & Left).
destruct(packet_live_rows s s parent bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo Parent)as(R & B & Right).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo L R A B)as(keep & Rows & Sub).
exists keep;split;[exact Rows|split].
- intros q I;exact(Left q(proj1(Sub q I))).
- intros q I;exact(Right q(proj2(Sub q I))).
Qed.

Definition active_log_packet:Prop:=
log_ready s bs tx msg fence first /\forall ev,active_child s ev ->Safe ev.

Lemma active_packet_log:
active_log_packet ->beacon_log_ready s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Res & Active);right;split;[exact Res|right].
intros ev E;exact(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf) msg fence first lo (Active ev E)).
Qed.

Lemma active_packet_prepared:
active_log_packet ->
(forall ev rec tail,current_chain s ev rec tail ->
log_tail_apart s ev tail /\tail_separated s tail bs pl rows n bo arr tx log buf address msg fence first lo) ->
prepared_log s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Res & Active) Tail;split;[exact Res|].
intros ev rec tail Chain;destruct(Tail ev rec tail Chain)as(Away & Parents).
split;[exact Away|intros parent prev I].
exact(joint_log_from_packets ev parent (Active ev(proj1 Chain))(Parents parent prev I)).
Qed.

Lemma active_packet_clear:
active_log_packet ->
(forall ev,active_child s ev ->~parked_cache_overlap s ev msg) ->
~storage_log_obstruction s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Active Clear [(Bad & _)|(ev & E & Hit)].
- exact(Bad(active_packet_log Active)).
- exact(Clear ev E Hit).
Qed.
End Logs.
End QbdQ.

Module QS1.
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
Import QN QbQg QbyF Qq6 QpG QoH Qar QbK QvM.
Import QaTQ.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Q19 QbdQ QUD QbhK QaK Qas Qhl QeI QamV QyY QY QF6.

Lemma beacon_seed_scratch_log {F}(s:state 64 F):
driver_stack_placed s ->beacon_packet_fields s ->scratch_log s.
Proof.
intros(_ & rec & _ & _ & _ & _ & Cur & _) Fields ev A l data Slot Data.
destruct(Fields ev rec A Cur)as(q & _ & _ & Name & _ & _ & High).
rewrite Slot in Name;injection Name as <-;exact(High data Data).
Qed.

Lemma beacon_seed_packet_empty {F}(s:state 64 F):
driver_stack_placed s ->beacon_packet_fields s ->
forall ev,active_child s ev ->forall b len,~packet_allocations s ev b len.
Proof.
intros Placed Fields ev A b len [Del|(l & cap & Slot & Data & _ & _ & Heap & _)].
- destruct Placed as(_ & rec & _ & _ & _ & _ & Cur & _).
destruct(Fields ev rec A Cur)as(q & _ & _ & Name & Scr & _).
exact(scratch_owned_no_relocation s ev b len Scr Del).
- pose proof(beacon_seed_scratch_log s Placed Fields ev A l b Slot Data);lia.
Qed.

Definition log_packet_head {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
active_log_packet s bs pl rows n bo arr tx log buf address msg fence first lo /\
(forall ev,active_child s ev ->~parked_cache_overlap s ev msg) /\log_capacity_ok s.

Lemma beacon_log_packet_head {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:
driver_stack_placed s ->beacon_packet_fields s ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Placed Fields (prior & R & Low).
pose proof(beacon_seed_packet_empty s Placed Fields)as Empty.
split;[split|split].
3: { intros ev A (ws & item & b & len & c & k & _ & Alloc & _);exact(Empty ev A b len Alloc). }
3: { intros ev A l data Slot Data Tiny.
destruct Placed as(_ & rec & _ & _ & _ & _ & Cur & _).
destruct(Fields ev rec A Cur)as(q & _ & _ & Name & _ & Four & _).
rewrite Slot in Name;injection Name as <-. rewrite Four in Tiny;discriminate. }
- intros ev A l data cap Slot Data Size Small Heap.
pose proof(beacon_seed_scratch_log s Placed Fields ev A l data Slot Data);lia.
- intros ev A;exists prior;split;[exact R|split;[exact Low|]].
intros hp q P Ready Reg b len c k Alloc;exfalso;exact(Empty ev A b len Alloc).
Qed.
End QS1.

Module QaBe.
Import Qac QU Qc5.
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
Import QN QbQg QbyF Qq6 QpG QoH Qar QbK QvM.
Import QaTQ.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Q19 QbdQ QUD QbhK QaK Qas Qhl QeI QamV QyY QY QF6.

Import QS1 QSs QauH QcA Qh6 QiZ Qag Qb4 QdL QbM Qbf QaS QGN QbB.

Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma log_head_frame (s t:state 64 F):state_frame t=state_frame s ->Good s ->Good t.
Proof.
intros Frame ((Logs & Packets) & Clear & Capacity).
assert(Mem:memory t=memory s)by exact(f_equal (@memory _ _) Frame).
assert(G:globals t=globals s)by exact(f_equal (@globals _ _) Frame).
assert(Active:forall ev,active_child t ev ->active_child s ev)by(unfold active_child;now rewrite G).
split;[split|split].
4:{ change(log_capacity_ok(state_frame t));rewrite Frame;exact Capacity. }
- intros ev E;exact(reserved_log_transfer s t bs tx msg fence first ev Frame (Logs ev(Active ev E))).
- intros ev E.
assert(Sep:tail_separated s [(ev,ev)] bs pl rows n bo arr tx log buf address msg fence first lo).
{ intros p r [Eq|[]];injection Eq as <- <-;exact(Packets ev(Active ev E)). }
exact(tail_separated_frame s t _ bs pl rows n bo arr tx log buf address msg fence first lo Frame Sep ev ev(or_introl eq_refl)).
- intros ev E (ws & item & b & len & c & k & Cache & Alloc & Rest).
apply(Clear ev(Active ev E));exists ws,item,b,len,c,k.
split;[|split;[|exact Rest]].
+ refine(live_cache_same t s ws item Cache _ (eq_sym(f_equal (@memaddrs _ _) Frame)) (eq_sym(f_equal (@be _ _) Frame))).
unfold memory_globals;now rewrite Mem,G.
+ unfold packet_allocations,relocated_segment,gas_cell in Alloc|-*;now rewrite Mem in Alloc.
Qed.

Definition log_packet_loss (head:state 64 F) cut (C:state 64 F->Prop):Prop:=
exists x y,Qb4.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\C x /\Good(dec_clock x) /\~Good y.

Import Q0E.


End Head.
End QaBe.

Module Qck9.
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
Import QaBe QbdQ Qh6 QS1 Q0E Qbf QbM Qb4 QbB QdL QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.



Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Inductive layout_path (C:S->Prop):S->S->Prop:=
| layout_here x:layout_path C x x
| layout_cons x y z:C x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->layout_path C y z ->layout_path C x z.

Lemma trace_path (head:S) C pre (T:layout_trace head C pre):
layout_path C (initial_frames head) pre.
Proof.
assert(Back:forall z,layout_path C pre z ->layout_path C (initial_frames head) z).
{ induction T as[|x y P IH _ On H Step];intros z Tail;[exact Tail|].
exact(IH z(layout_cons C x y z H On Step Tail)). }
exact(Back pre(layout_here C pre)).
Qed.



End Trace.

Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).



End Head.
End Qck9.

Module Qapu.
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
Import QaBe QbdQ Qh6 QS1 Qck9 QaNq Qrq Q0E Qas QY QyY Qbf QaK Qb4 QdL Qac QN.
Open Scope N_scope.
Local Opaque guest_table evaluate.



Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma trace_through head (C:S->Prop) pre x:
layout_trace head C pre ->Qb4.driver_prefix head x ->
C pre ->clock pre<=clock x -> C x.
Proof.
intros T P End.
assert(Tail:clock pre<=clock x ->layout_path C x pre).
{ pose proof(trace_path _ _ _ T)as Path.
induction P as[|u v Pr IH On Step];intro Bound;[exact Path|].
destruct(frame_loop_enter u On)as(w & G & Pos & Eq).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock v<=clock u-1)in Le.
specialize(IH ltac:(lia)).
inversion IH;subst;[lia|].
match goal with H:evaluate(frame_iteration,dec_clock u)=(None,?y) |- _ =>
first [exact H | congruence] end. }
intro Lt;specialize(Tail ltac:(lia));inversion Tail;subst;assumption.
Qed.
End Trace.

Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).




 
Definition packet_loss_shape (y:state 64 F):Prop:=
exists ev,active_child y ev /\
((exists b len,packet_allocations y ev b len) \/
exists l data,gas_cell y ev 88=panSem.Word l /\gas_cell y l 0=panSem.Word data /\
gas_cell y l 16=panSem.Word(n2w 1)).

Lemma loss_shape start y kb:
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~Good y ->packet_loss_shape y.
Proof.
intros (ws & item & L & _ & _ & _ & _ & _ & _ & Rows) Bad.
apply NNPP;intro None0.
assert(Empty:forall ev,active_child y ev ->forall b len,~packet_allocations y ev b len).
{ intros ev A b len Hit;apply None0;exists ev;split;[exact A|left;now exists b,len]. }
apply Bad;split;[split|split].
- intros ev A q data cap Slot Data Size Small Heap.
exfalso;apply(Empty ev A data (8*cap));right;exists q,cap;auto 8.
- intros ev A.
refine(packet_from_rows y ev bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L Rows _).
intros r I b len c k Alloc;exfalso;exact(Empty ev A b len Alloc).
- intros ev A (w & row & b & len & c & k & _ & Alloc & _);exact(Empty ev A b len Alloc).
- intros ev A q data Slot Data Tiny;apply None0;exists ev;split;[exact A|right;exists q,data;auto].
Qed.
End Head.
End Qapu.

Module QaKH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qapu QjT QY QT Qah QayI Qa8D Qcn Qo9 QZ Qaq QaK QQ Qo6 Qab Qaf QJ Qhl QN QG Qor.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Opaque evaluate guest_table.
Local Example ev_check:keeps_key(strlit "ev")leaves_active emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

Import lemmas.

Definition starter_log {F}(x:state 64 F) ev:Prop:=
exists l data,scratchStart<=w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n ev /\
gas_cell x ev 88=panSem.Word l /\gas_cell x l 0=panSem.Word data /\gas_cell x l 16=panSem.Word(n2w 4).

Lemma starter_no_loss {F}(x:state 64 F) ev:
active_child x ev ->starter_log x ev ->
(forall a,owned_packet_cell x ev a ->scratchStart<=w2n a) ->~packet_loss_shape x.
Proof.
intros E (l & data & Low & _ & _ & Slot & Data & Size) Scr (e & Act & Case).
unfold active_child in E,Act;rewrite E in Act;injection Act as <-.
destruct Case as[(b & len & [Del|(q & cap & Name & Read & _ & _ & Heap & _)])|(q & b & Name & _ & Tiny)].
- exact(scratch_owned_no_relocation x ev b len Scr Del).
- rewrite Slot in Name;injection Name as <-;rewrite Data in Read;injection Read as <-;lia.
- rewrite Slot in Name;injection Name as <-;rewrite Size in Tiny;discriminate.
Qed.

Lemma emitter_starter_log input ctxt s0 k en t ev rv (cut l data:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->frame_record ev ->active_child en ev ->
w2n cut<w2n data ->w2n data+32<=w2n l ->w2n l+24<=w2n ev ->
gas_cell en ev 88=panSem.Word l ->gas_cell en l 0=panSem.Word data ->
gas_cell en l 8=panSem.Word(n2w 0) ->gas_cell en l 16=panSem.Word(n2w 4) ->scratchStart<=w2n cut ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
gas_cell t ev 88=panSem.Word l /\gas_cell t l 0=panSem.Word data /\gas_cell t l 16=panSem.Word(n2w 4).
Proof.
intros D start M Enter Fr Ev Low Buf Header Slot Data Count Size High Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- unfold gas_cell;rewrite(f_equal fst Same:memory t=memory en);auto.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall u i,w2n u<=w2n ev ->i<=88 ->w2n(u+n2w i)%w=w2n u+i)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(K:forall a,scratchStart<=w2n a ->memory x a=memory en a).
{ intros a A;exact(emitter_prefix_scratch input ctxt s0 k en x log_site log_args a D(proj1 M)Enter A At(conj eq_refl eq_refl)). }
assert(W:forall a,w2n l<=w2n a ->w2n a<>w2n l+8 ->memory t a=memory en a).
{ intros a L N;rewrite(f_equal fst Same:memory t=memory z),<-(K a ltac:(lia)).
refine(append_with_spare_slot (set_locals ls(dec_clock x)) z ev entry l data(n2w 0)(n2w 4)v
Cx Name Log _ _ _ _ ltac:(change(0<4);lia) Ex a _ _).
1-4: unfold gas_cell;change(memory(set_locals ls(dec_clock x)))with(memory x);rewrite K by(rewrite Off by lia;lia);assumption.
- intro Eq;subst a;rewrite Off in N by lia;lia.
- change((n2w 0*n2w 8:word 64)%w)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0);intro Eq;subst a;lia. }
unfold gas_cell;rewrite !W by(rewrite Off by lia;lia);auto.
Qed.
End QaKH.

Module QbmD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QzT Qapu QaKH QY QT Qah QaW Qee QfH Qfd Qcn Qo9 QbL Qaq Qip Qaj QaK QaIG QbS Qa4 QbC QQ Qyc Qo6 Qab Qjx QaO0 Q1D Qev QTo QN3 QSU QqP Qaf QJ Qbt Qac Qag QeY Qaa QN QG Q97 QsT QsO Qjy Qad Qao.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem initialized_prologue_dispatch_observed_lh input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial) prologue_dispatch mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->precompile_observed_cell_lh ev a ->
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
assert(Enter:QJ.entry_call s(strlit "run_precompile")args precompile_dispatch ls rt)by(exists vs;auto).
split.
* pose proof(allowed_callee _ _ (proj1 active_writer_table) _ _ _ _ _ _ Cs Enter (eq_refl:leaves_active(strlit "run_precompile")=true))as B.
rewrite(run_keeps_key _ _ (proj1 active_writer_table) (_,set_locals ls(dec_clock s)) Cs B rr t Body);exact(proj1 H).
* rewrite(initialized_dispatch_keeps_observed_cell_lh input ctxt initial k p s args ls rt ev a rr t D
(reached_trans _ _ _ _ _ _ Site At) Here Enter (proj1 H) Record Floor Outside (modexp_division_frame a Floor) Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last (reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.

Theorem initialized_quiet_prologue_observed_lh input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial) prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
scratchStart<=w2n a ->precompile_observed_cell_lh ev a ->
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
assert(Actual:reached QG.entry_call(set_clock k initial)prologue_dispatch mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(initialized_prologue_dispatch_observed_lh input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow || contradiction.
Qed.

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
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.


Theorem quiet_start_no_loss input ctxt s0 k s t ev rec ret cut msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
(forall a,owned_packet_cell s ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
fresh_logs_above s ev cut ->scratchStart<=w2n cut ->~packet_loss_shape t.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run Fresh High.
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
assert(ActEn:active_child en ev)by(unfold active_child;rewrite Glo;exact Ev).
assert(Q:quiet_transfer en msg).
{ destruct Quiet as(flag & Read & Q);exists flag;split;[unfold gas_cell;rewrite Mem;exact Read|].
rewrite Mem,(f_equal memaddrs Entry:memaddrs en=memaddrs s),(f_equal structs Entry:structs en=structs s);exact Q. }
assert(PtrEn:gas_cell en ev 112=panSem.Word msg)by(unfold gas_cell;rewrite Mem;exact Ptr).
assert(Hpz:exists hp,heap_ptr_at s hp)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);destruct(ready_heap s _ _ _ _ _ _ _ R)as(hp & H & _);exists hp;exact H).
destruct Hpz as(hp & Hpz).
assert(Keep:forall a,owned_packet_cell s ev a ->memory t a=memory s a).
{ intros a A;rewrite(Kt a(cell_handler_outside s ev rec hp a(full_pair s ev rec Pk)Fr Hpz Rlow A)).
assert(Observed:precompile_observed_cell_lh ev a).
{ destruct(Out a A)as[->|[->|Side]];[right;exists 88;auto|right;exists 136;auto|left;left;exact Side]. }
rewrite(initialized_quiet_prologue_observed_lh input ctxt s0 k en ev msg a rr z D Ren ActEn Fr(Scr a A) Observed PtrEn Q B Flow),Mem;reflexivity. }
assert(ActT:active_child t ev).
{ unfold active_child;rewrite<-Ev;exact(run_keeps_key _ _ (proj1 active_writer_table)(function_body guestFn_frame_start,s)(proj1 Ms)ltac:(vm_compute;reflexivity) _ _ Run). }
apply(starter_no_loss t ev ActT).
- destruct Fresh as(l & data & Lo & Buf & Header & Slot & Data & _ & Cap).
exists l,data;split;[lia|split;[exact Buf|split;[exact Header|]]].
assert(Name:owned_packet_cell s ev(ev+n2w 88)%w)by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & P136 & _);left;exists tab;split;[exact P136|left;reflexivity]).
assert(Fields:forall i,List.In i [0;16] ->owned_packet_cell s ev(l+n2w i)%w)
by(intros i I;right;exists l;split;[exact Slot|exists i;cbn in I|-*;tauto]).
unfold gas_cell;rewrite(Keep _ Name),(Keep _(Fields 0 ltac:(cbn;auto))),(Keep _(Fields 16 ltac:(cbn;auto)));auto.
- intros a A;exact(Scr a(owned_cell_transfer s t ev rec a Pk Keep A)).
Qed.
End QbmD.

Module QcQs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaKH QY QT Qah Qdb Qo9 QZ Qaq Qip QaK QKu QaIG Qa4 QQ Qyc QeK Qo6 Qjx Qpm QaWE Qev QTo Qaf Qan QJ QSB Qaa QG Qrw.
Open Scope N_scope.
Local Opaque evaluate.

Local Example writer_bodies:bodyof(strlit "run_precompile")=precompile_dispatch /\
bodyof(strlit "emit_transfer_log")=function_body guestFn_emit_transfer_log /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.


Theorem prologue_starter input ctxt s0 k p z rr ev rec cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
active_child p ev ->frame_record ev ->full_packet p ev rec ->
(forall a,owned_packet_cell p ev a ->transfer_call_frame p a) ->
fresh_logs_above p ev cut ->scratchStart<=w2n cut ->
evaluate(prologue,p)=(rr,z) ->finish_or_error rr ->starter_log z ev.
Proof.
intros D start M Root Act Fr Pk Move (l & data & Low & Buf & Header & Slot & Data & Count & Size) High Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Pk as(tab & keys & nodes & ord & cap & size & stride & P136 & _).
assert(O88:owned_packet_cell p ev(ev+n2w 88)%w)by(left;exists tab;split;[exact P136|left;reflexivity]).
assert(Ol:forall i,List.In i[0;8;16] ->owned_packet_cell p ev(l+n2w i)%w)
by(intros i I;right;exists l;split;[exact Slot|exists i;split;[exact I|reflexivity]]).
exists l,data;split;[lia|split;[exact Buf|split;[exact Header|]]].
set(P:=fun x:state 64 HostMemory.HostMemory=>gas_cell x ev 88=panSem.Word l /\
gas_cell x l 0=panSem.Word data /\gas_cell x l 16=panSem.Word(n2w 4)).
apply(prologue_writer_inv p z P 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t Eq;unfold P,gas_cell;now rewrite(f_equal fst Eq:memory t=memory u).
- exact(conj Slot(conj Data Size)).
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ (Us & Ud & Uc).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Ru.
pose proof(path_code _ _ Cp _ _ At)as Cu.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 closed_active_frame) _ _ _ _ Cp (proj1 prologue_keeps_active) At))Act)as EvU.
destruct(mutates_names f Wr)as[->|[->| ->]].
+ assert(K:forall a,owned_packet_cell p ev a ->memory t a=memory u a)
by(intros a A;exact(Move a A site u args body ls rt At Here Enter r t Ex Fl)).
unfold P,gas_cell;rewrite(K _ O88),(K _(Ol 0 ltac:(cbn;auto))),(K _(Ol 16 ltac:(cbn;auto)));auto.
+ pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 writer_bodies)in Eb;subst body.
assert(K:forall i,i<=16 ->gas_cell t l i=gas_cell u l i).
{ intros i I.
assert(O:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(A:scratchStart<=w2n(l+n2w i)%w)by lia.
assert(Outside:w2n(l+n2w i)%w<w2n ev)by lia.
exact(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr A
(or_introl(or_introl Outside)) (@Qyc.modexp_division_frame HostMemory.HostMemory _ A) Ex Fl). }
unfold P;rewrite !K by lia;split;[|auto].
unfold gas_cell;rewrite(initialized_dispatch_keeps_handles input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl);exact Us.
+ pose proof(quiet_callee u _ args body ls rt Cu Enter(proj2(proj2 writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 writer_bodies))in Eb;subst body.
set(en:=set_locals ls(dec_clock u))in *.
assert(Child:child_run site u(function_body guestFn_emit_transfer_log)en).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(evm_free_sound(_,en)(path_code _ _ (proj1 M) _ _ Ren)Quiet _ _ Ex _ eq_refl). }
refine(emitter_starter_log input ctxt s0 k en t ev _ cut l data D M Ren Fr EvU Low Buf Header Us Ud _ Uc High Ex).
change(gas_cell u l 8=panSem.Word(n2w 0));unfold gas_cell.
refine(eq_trans (returning_prologue_prefix_cell input ctxt s0 k p u site (l+n2w 8)%w 0 D Root(N.le_0_l _) _ At(ex_intro _ args Here)) Count).
intros q w args' b' ls' rt' r' z' At' Here' Enter' E' F' _.
exact(Move _ (Ol 8 ltac:(cbn;auto)) q w args' b' ls' rt' At' Here' Enter' r' z' E' F').
Qed.
End QcQs.

Module QcaB.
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
Import QzT QaKH QcQs QY QT Qah QaW Qee QfH Qfd Qcn Qo9 QZ QbL Qaq Qip QaK QbS Qa4 QQ Qo6 Qab Qpm Qev QTo QSU QJ Qac Qag Qaa QN QG Q97 QsT QsO Qjy Qad.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.


Theorem frame_start_starter input ctxt s0 k s t ev rec ret cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
(forall a,owned_packet_cell s ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
forall a,owned_packet_cell s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame en a) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
fresh_logs_above s ev cut ->scratchStart<=w2n cut ->starter_log t ev.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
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
destruct(prologue_keeps_packet input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move en Site Entry a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R])) B Flow)as(Pz & Oz & K8 & K232 & K88).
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
assert(Fen:fresh_logs_above en ev cut).
{ unfold fresh_logs_above,gas_cell;rewrite Mem;exact Fresh. }
destruct(prologue_starter input ctxt s0 k en z rr ev rec cut D M Ren
ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Move en Site Entry a (or_introl(Oen a A))) Fen High B Flow)
as(l & data & Lo & Buf & Header & Slot & Data & Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i [0;16] ->gas_cell t l i=gas_cell z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold gas_cell;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End QcaB.

Module Qbb8.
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
Import Qvx QF2 QY QT QU Qhz QaI Qaj MessageFields Qe5 Qat Qhf QN QaT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.

Lemma message_transfer_fields {F} (s t:state 64 F) m parent gas bank sender recipient ret :
has_word s (strlit "m") m -> has_word s (strlit "pm") parent -> message_arguments s gas bank ->
has_word s (strlit "caller") sender -> has_word s (strlit "current_target") recipient ->
evaluate(message_program,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\ gas_cell t m 16=panSem.Word sender /\ gas_cell t m 32=panSem.Word recipient.
Proof.
intros M P (Sc & G & B & (a & b & c & d & Quad) & tr & st & dis & Tr & St & Dis) Caller Current.
rewrite checked_message_program;intro E.
destruct (Sc (strlit "target") ltac:(cbn;auto)) as (target & Target).
unfold first_fields in E;cbn [write_fields] in E.
destruct (return_after_store _ _ _ _ _ _ E) as (s0 & S0 & E0).
destruct (store_keeps_bindings _ _ _ _ S0) as (L0 & _).
destruct (return_after_store _ _ _ _ _ _ E0) as (s1 & S1 & E1).
destruct (store_keeps_bindings _ _ _ _ S1) as (L1 & _).
destruct (return_after_store _ _ _ _ _ _ E1) as (s2 & S2 & E2).
destruct (local_store_frame s1 s2 m (strlit "caller") sender 16)
as (L2 & Send & _);try solve [unfold has_word;rewrite L1,L0;assumption];try exact S2.
destruct (return_after_store _ _ _ _ _ _ E2) as (s3 & S3 & E3).
destruct (local_store_frame s2 s3 m (strlit "target") target 24)
as (L3 & _ & Keep3);try solve [unfold has_word;rewrite L2,L1,L0;assumption];try exact S3.
destruct (return_after_store _ _ _ _ _ _ E3) as (v & S4 & T).
destruct (local_store_frame s3 v m (strlit "current_target") recipient 32)
as (L4 & Recv & Keep4);try solve [unfold has_word;rewrite L3,L2,L1,L0;assumption];try exact S4.
assert (Lv:locals v=locals s) by congruence.
assert (Mv:has_word v (strlit "m") m) by (unfold has_word;rewrite Lv;exact M).
assert (Gv:has_word v (strlit "gas") gas) by (unfold has_word;rewrite Lv;exact G).
destruct (return_after_store _ _ _ _ _ _ T) as (w & Put & T1).
destruct (local_store_frame _ _ _ _ _ 40 Mv Gv Put) as (Lw & Gas & Fw).
assert (Mw:has_word w (strlit "m") m) by (unfold has_word;rewrite Lw;exact Mv).
assert (Bw:has_word w (strlit "reservoir") bank) by (unfold has_word;rewrite Lw,Lv;exact B).
destruct (return_after_store _ _ _ _ _ _ T1) as (x & Put1 & T2).
destruct (local_store_frame _ _ _ _ _ 48 Mw Bw Put1) as (Lx & Bank & Fx).
assert (Mx:has_word x (strlit "m") m) by (unfold has_word;rewrite Lx;exact Mw).
assert (Qx:FLOOKUP (locals x)(strlit "value")=Some(quad a b c d)) by (rewrite Lx,Lw,Lv;exact Quad).
destruct (return_after_store _ _ _ _ _ _ T2) as (y & Put2 & T3).
pose proof (message_quad_frame x y m a b c d Mx Qx Put2) as Fy.
destruct (store_keeps_bindings _ _ _ _ Put2) as (Ly & _).
assert (My:has_word y (strlit "m") m) by (unfold has_word;rewrite Ly;exact Mx).
assert (LS:locals y=locals s) by congruence.
assert (Sy:scalar_inputs y) by (unfold scalar_inputs,has_word;rewrite LS;exact Sc).
destruct (written_fields_return payload_fields _ _ _ _ _ My Sy payload_types T3) as (z & Lz & Fz & T4).
assert (L:locals z=locals s) by congruence.
destruct (depth_program_return z t m parent tr st dis ret) as (actual & Read & -> & Depth & Ft);
try solve [unfold has_word;rewrite L;assumption];try exact T4.
split;[reflexivity|split];unfold gas_cell;rewrite Ft,Fz,Fy,Fx,Fw;try frame_offsets.
1:rewrite Keep4,Keep3;[exact Send|frame_offsets|frame_offsets].
all:try exact Recv.
all:intros off In;cbn in In;repeat destruct In as [<-|In];try contradiction;frame_offsets.
Qed.

Lemma constructed_child_addresses {F}(s t:state 64 F) fp sp gas bank sender recipient ret:
code s=guest_table ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->message_arguments s gas bank ->
has_word s(strlit "caller")sender ->has_word s(strlit "current_target")recipient ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\ gas_cell t m 16=panSem.Word sender /\ gas_cell t m 32=panSem.Word recipient.
Proof.
intros C Sp Fp Ordered Args Caller Current E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
destruct(Qhf.read_one_scalar _ _ _ Read)as([parent] & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert (Fn:FLOOKUP guest_table (strlit "msg_new_scratch")=Some([],(function_body guestFn_msg_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [code set_var set_locals] in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set (alloc:=st) in New end.
destruct (new_message_block alloc u fp sp val C Sp Fp Ordered New) as (m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set (entry:=st) in Fields end.
assert (Ptrs:has_word entry (strlit "m") m /\ has_word entry (strlit "pm") parent)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as (M & P).
exists m;apply(message_transfer_fields entry z m parent gas bank sender recipient ret M P
(constructor_arguments s u parent m gas bank Args));try exact Fields.
all:unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End Qbb8.

Module QakS.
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
Import Qbb8 Qu7 QlU Qtn QY QT Qk1 QadV QU QZ Qbhg Qti Q9P QaL Qcv MessageFields Qat Qr2 QbA Qp7 QqP QJ Qac Qa5 QN Qlm Qbs Qez Qqe Qa6.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.


Definition transfer_arguments {F}(s t:state 64 F) m:Prop:=
forall sender recipient,has_word s(strlit "caller")sender ->has_word s(strlit "to")recipient ->
gas_cell t m 16=panSem.Word sender /\gas_cell t m 32=panSem.Word recipient.

Theorem generic_child_addresses {F}(s t:state 64 F) vs ls rt fp sp gas bank m:
code s=guest_table ->
extra.OPT_MMAP(eval s)binding_actuals=Some vs ->
lookup_code guest_table(strlit "child_message")vs=Some(function_body guestFn_child_message,(ls,rt)) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->message_arguments(set_locals ls(dec_clock s))gas bank ->
evaluate(function_body guestFn_child_message,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord m)),t) ->
transfer_arguments s t m.
Proof.
intros C Args Look Sp Fp Ord Inputs Body sender recipient Caller To.
assert(Keys:has_word(set_locals ls(dec_clock s))(strlit "caller")sender /\
has_word(set_locals ls(dec_clock s))(strlit "current_target")recipient).
{ cbn [binding_actuals List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
repeat split;reflexivity. }
destruct(constructed_child_addresses (set_locals ls(dec_clock s)) t fp sp gas bank sender recipient (ValWord m)
C Sp Fp Ord Inputs (proj1 Keys) (proj2 Keys) Body) as(msg & [= <-] & Fields);exact Fields.
Qed.

Definition transfer_keys:=strlit "caller"::strlit "to"::child_argument_keys.
Theorem transfer_binding {F}(s t:state 64 F) ev empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists v last,reached begin_generic s Qti.child_msg_site v /\
evaluate(Qti.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
state_frame t=state_frame last /\same_slots transfer_keys s v /\globals v=globals s /\
(forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply generic_binding_slots;[reflexivity|].
intros key [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat split;discriminate ||reflexivity.
Qed.

Theorem returning_transfer_launch {F}(s t:state 64 F) ev rec tail empty:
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
state_frame t=state_frame last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(quiet_generic_arguments s ->quiet_transfer site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(transfer_binding s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qti.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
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
{ intros off I;unfold gas_cell;apply Frame;intros i In Eq;apply Qa6.offset_equal in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(constructed_child_message_footprint (set_locals ls(dec_clock v)) endc fp sp gas bank (ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(reached_domain _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].
split;[exact(eq_trans A (Old 168 (or_introl eq_refl)))|split;[exact(eq_trans B (Old 176 (or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(generic_child_addresses v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);
unfold has_word;rewrite Slots by (unfold transfer_keys;cbn;auto);assumption. }
intro Q;change(quiet_transfer endc m);eapply constructed_generic_quiet;[exact Cv|exact(quiet_arguments_at_binding s v Q (fun k I=>Slots k (or_intror(or_intror I))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a [LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite frame_slot_offset in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End QakS.

Module Qbpb.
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
Import Qapu QbmD QcaB QaKH QY QT Qk1 Qah Qcn Qo9 QyY QdT QcY QZ QbL Qaq QacV QpK Qip QakS QaK Qak QK3 Qt1 QbS Qt3 QQ Q1J Qg8 Qqw Qo6 Qab QbA Qpm Qev QTo Qp7 QqP QJ Qac Qag QaN QiZ QnL Qjo Qkq Qaa QN QG QGU Qlm QI8 Qax.
Import Qr2 QU Qad QaW Qbk Qi7 Qbg QI7 Qd6.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma packet_loss_data {F}(x y:state 64 F):
memory_globals x=memory_globals y ->packet_loss_shape x ->packet_loss_shape y.
Proof.
intros Same;unfold packet_loss_shape,active_child,packet_allocations,relocated_segment,gas_cell.
now rewrite(f_equal fst Same:memory x=memory y),(f_equal snd Same:globals x=globals y).
Qed.

Definition busy_context (s en:state 64 HostMemory.HostMemory) (msg:word 64):Prop:=
exists entry child cr a final out,
reached begin_generic s (function_body guestFn_frame_start)entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
reached(function_body guestFn_frame_start)entry prologue en /\state_frame en=state_frame entry /\
active_child entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
full_packet entry child cr /\gas_cell entry child 112=panSem.Word msg /\~quiet_transfer entry msg /\
(owned_packet_cell entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w) /\
scratchStart<=w2n a /\scratch_order(w2n a)(globals en) /\~transfer_call_frame en a /\
(exists hp,table_heap_frame s en hp hp) /\
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") /\
(exists site,reached begin_generic s Qr2.launch_tail site /\has_word site(strlit "cm")msg /\
transfer_arguments s site msg /\ forall off,off<=168 ->gas_cell en msg off=gas_cell site msg off).

Definition busy_launch (s:state 64 HostMemory.HostMemory):Prop:=exists en msg,busy_context s en msg.

Theorem push_no_loss_without_transfer input ctxt s0 k s t ev rec tail:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
(quiet_generic_arguments s \/ ~busy_launch s) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->~packet_loss_shape t.
Proof.
intros D start Site Ev Ga Ar Geo MoveC Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Mtop:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mtop Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Site (or_introl eq_refl))as(empty & Empty).
destruct(returning_transfer_launch s t ev rec tail empty (proj1 Ms)Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S & Fp' & Low & High & G & Addr & Stor & Outer & Older & Qt & Args).
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S;injection S as <-.
destruct(launch_open_and_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site R)as Rsite.
pose proof(path_mapped _ _ _ _ Mtop Rsite)as Msite.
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
pose proof(path_mapped _ _ _ _ Mtop Reach)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D Reach (or_introl eq_refl))).
assert(Cont:continuation_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "cur_cont") D Reach ltac:(cbn;auto))).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f & top & _ & T & _ & Cl);rewrite Sp in T;injection T as <-;destruct Geo as(_ & Gap & _);lia. }
assert(SpRec:w2n sp<=w2n rec)by(destruct Ar as(f & top & _ & T & Cl);rewrite Sp in T;injection T as <-;lia).
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before (proj1 Geo) Open)as(child & -> & Fr & End & _).
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(resume_record_frame begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & _ & _ & Keep & Body & Fin).
pose proof(reached_trans _ _ _ _ _ _ Site LocalStart)as Re.
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
assert(EmO:empty_word opened)by(pose proof(global_word_after _ _ _ _ (strlit "evm_empty") Em Open)as(e & Ew);exists e;exact Ew).
destruct(installed_full_packet input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c1 & r1 & R1 & Cur1 & _ & Full1).
injection R1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(Full1 ltac:(destruct Fr as(_ & Rf & _);lia))as Po.
destruct(frame_open_where input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c2 & r2 & R2 & Cur2 & Wo).
injection R2 as <-;rewrite Cur in Cur2;injection Cur2 as <-.
destruct(opened_child_handle_layout en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(Ko:forall a,owned_packet_cell opened child a ->memory entry a=memory opened a).
{ intros a A;apply Above;destruct(Wo a A)as[->|[->|(Lo & _)]];[rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|exact Lo]. }
assert(Emp:empty_word entry)by(unfold empty_word;rewrite Gentry;exact EmO).
assert(Ev':FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child))by(rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[unfold memory_globals;rewrite(f_equal memory Outer:memory t=memory last),(f_equal globals Outer:globals t=globals last);reflexivity|rewrite Last;exact Fin].
}
assert(Pkc:full_packet entry child cr).
{ apply(full_packet_frame opened entry child cr Po(mapped_addrs opened entry Mo Men));[intros low Lw;unfold allocated_through in *;rewrite Gentry;exact Lw|exact Ko].
}
assert(Wc:forall a,owned_packet_cell entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n cr+104<=w2n a /\w2n a<w2n child)).
{ intros a A;exact(Wo a(owned_cell_transfer opened entry child cr a Po Ko A)).
}
assert(Frc:fresh_logs_above entry child(cr+n2w 103)%w).
{ apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
}
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n child)in Pf.
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(ScrE:forall a,owned_packet_cell entry child a ->scratchStart<=w2n a)
by(intros a A;destruct(Wc a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,owned_packet_cell entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)
by(intros a A;destruct(Wc a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite Off by lia;lia]. }
assert(QuietSound:quiet_transfer entry msg ->~packet_loss_shape t).
{ intros Q.
intro Bad;refine(quiet_start_no_loss input ctxt s0 k entry final child cr out (cr+n2w 103)%w msg
D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE Ptr Q Body Frc _ (packet_loss_data t final Final Bad)).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct MoveC as[Quiet|No].
{ apply QuietSound.
apply(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men));[|exact(Qt Quiet)].
intros a Hi;rewrite(Above a ltac:(lia)),(Preserve Em a Hi),(f_equal fst Data:memory en=memory site);reflexivity. }
intro Loss.
assert(Busy:~quiet_transfer entry msg)by(intro Q;exact(QuietSound Q Loss)).
destruct(frame_open_operand_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
assert(MoveC:forall p,reached(function_body guestFn_frame_start)entry prologue p ->state_frame p=state_frame entry ->
forall a,owned_packet_cell entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->transfer_call_frame p a).
{ intros p R0 SF a Own;apply NNPP;intro Miss;apply No.
assert(High2:w2n cr+104<=w2n a).
{ destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
assert(Order0:scratch_order(w2n a)(globals p)).
{ rewrite(f_equal globals SF:globals p=globals entry),Gentry;exists fp0,sp0;repeat split;try assumption;lia. }
exists p,msg,entry,child,cr,a,final,out.
assert(Scr:scratchStart<=w2n a)by lia.
assert(Gp:globals p=globals opened)by(rewrite(f_equal globals SF:globals p=globals entry);exact Gentry).
assert(Mp:mapped p)by exact(path_mapped _ _ _ _ Men R0).
assert(Saved:forall x,~resume_record_cells cr x ->memory p x=memory opened x).
{ intros x Hx;rewrite(f_equal memory SF:memory p=memory entry),(Keep x Hx);exact(f_equal(fun m=>m x)(f_equal memory AF:memory ready=memory opened)). }
assert(Keys:forall key,List.In key(map strlit ["bs";"ts";"journal"]) ->
FLOOKUP(globals p)key=FLOOKUP(globals s)key).
{ intros key In.
assert(Check:call_global_check key(preserves_key key 10)(function_body guestFn_frame_open)=true)
by(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity).
rewrite Gp,(full_globals_sound key _ (preserves_key_sound key 10) _ Check en opened _ (proj1 Me) Open),Gen.
destruct In as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Jr:FLOOKUP(globals p)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))by(apply Keys;cbn;auto).
repeat first[assumption|split].
- destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Ko0 & _).
exists hp;constructor.
+ exact Hp.
+ unfold heap_ptr_at;rewrite Gp;exact Ho.
+ exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
+ exact(conj(N.le_refl _)Limit).
+ apply Keys;cbn;auto.
+ apply Keys;cbn;auto.
+ now rewrite(proj2 Mp),(proj2 Ms).
+ exact(reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ LocalStart R0)).
+ intros x X;rewrite Saved.
* rewrite Ko0 by lia;rewrite(f_equal fst Data:memory en=memory site);apply Older;left;lia.
* intros(i & L & ->);rewrite frame_slot_offset in X by lia;lia.
- exists site;split;[exact R|split;[exact Cm|split;[exact Args|]]].
intros i I;unfold gas_cell;rewrite(f_equal memory SF:memory p=memory entry).
rewrite Above by(rewrite frame_slot_offset by lia;lia).
rewrite(Preserve Em)by(rewrite frame_slot_offset by lia;lia).
now rewrite(f_equal fst Data:memory en=memory site). }
assert(Starter:starter_log final child).
{ refine(frame_start_starter input ctxt s0 k entry final child cr out (cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body Frc _).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(frame_start_keeps_packet input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body)as(_ & Ocf & _).
assert(ActF:active_child final child).
{ unfold active_child;rewrite<-Ev';exact(run_keeps_key _ _ (proj1 active_writer_table)(function_body guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity) _ _ Body). }
exact(starter_no_loss final child ActF Starter (fun a A=>ScrE a(Ocf a A)) (packet_loss_data t final Final Loss)).
Qed.

Theorem push_no_packet_loss input ctxt s0 k s t ev rec tail:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
(quiet_generic_arguments s \/ (forall(entry en:state 64 HostMemory.HostMemory) child a,reached QG.entry_call start(function_body guestFn_frame_start)entry ->
reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
owned_packet_cell entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->transfer_call_frame en a)) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->~packet_loss_shape t.
Proof.
intros D start Site Ev Ga Ar Geo Move Run.
refine(push_no_loss_without_transfer input ctxt s0 k s t ev rec tail D Site Ev Ga Ar Geo _ Run).
destruct Move as[Q|Move];[now left|right].
intros(en & msg & entry & child & cr & a & final & out & Path & _ & R & SF & Act & _ & _ & _ & _ & _ & _ & _ & Own & _ & _ & Miss & _).
exact(Miss(Move entry en child a(reached_trans _ _ _ _ _ _ Site Path)R SF Act Own)).
Qed.
End Qbpb.

Module QaDq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaDo Qbpb QY QT Qd6 QaU Qaq Qip QaK QcZ QbO Qo6 Qai Qpm Qev QjI QqP QJ Qac Qaa QN QG Qlm.
Import QakS Qr2 QU Qrg Qhr Qbk QIo.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.


Definition launch_rows (s:S):Prop:=
exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,
indexed_transfer_tables s bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
has_word s(strlit "caller")sender /\has_word s(strlit "to")recipient /\
separated_block_account_key bs sender /\separated_block_account_key bs recipient.

Definition transfer_gap (s:S):Prop:=
exists en msg,busy_context s en msg /\
~nested_transfer_rows en msg /\~reached_prologue_transfer_table_frames en /\
~launch_rows s.

Lemma missing_launch_rows (s en site:S) msg hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->gas_cell en msg off=gas_cell site msg off) ->
transfer_arguments s site msg -> ~nested_transfer_rows en msg ->~launch_rows s.
Proof.
intros Frame J Cells Args Miss (bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & sender & recipient &
(R & Ix & Fld & Links) & Log & From & To & A & B).
apply Miss;exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(indexed_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
destruct(Args sender recipient From To)as(Send & Recv).
rewrite J,Cells,Cells by lia;auto.
Qed.

Theorem busy_missing_tables input ctxt s0 k lower d u s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
reached frame_dispatch_call d begin_generic s ->busy_launch s ->transfer_gap s.
Proof.
intros D start U P Site Run Time R
(en & msg & Context0).
pose proof Context0 as(entry & child & cr & a & final & out & Path & Ret & Local & Frame & Act & Cur & Fr & Lo & Gap & Full & At & Busy & Own & High & Order & Miss & (hp & Heap) & Jr & site & Here & Cm & Args & Cells).
pose proof(reached_trans _ _ _ _ _ _ R (reached_trans _ _ _ _ _ _ Path Local))as Nested.
pose proof(reached_trans _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
exists en,msg;split;[exact Context0|].
assert(N:~nested_transfer_rows en msg).
{ intro Rows;apply Miss.
assert(Ev:active_child en child)by(unfold active_child;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:gas_cell en child 112=Word msg)by(unfold gas_cell;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
exact(nested_transfer_frame input ctxt s0 k lower en res fin child msg D U P Pro Whole Cut Ev Fr Ptr
Rows a High Order). }
split;[exact N|split].
- intro Tables;apply Miss;apply(transfer_scopes_frame input ctxt s0 k en a D Pro High).
exact(prologue_transfer_scopes_from_table_frames input ctxt s0 k en res fin a lower D U P Pro Whole Cut High Order Tables).
- exact(missing_launch_rows s en site msg hp Heap Jr Cells Args N).
Qed.
End QaDq.

Module QbLB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaDq Qaru Qqa QY QU Qrg QbO QJ Qag QN Qhr Qlm Qbs.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



 
Definition handler_rows (pre u:S):Prop:=
exists bs pl rows n bo arr tx log builder anchor fence first,
indexed_transfer_tables pre bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
(forall to,has_word u(strlit "to")to ->separated_block_account_key bs to) /\
(exists pm,has_word u(strlit "msg")pm /\
forall sender,gas_cell pre pm 32=panSem.Word sender ->separated_block_account_key bs sender).

Lemma handler_launch_rows body target (h pre u en:S):
evaluate(body,h)=(None,pre) ->reached target h begin_generic en ->
memory_globals pre=memory_globals u ->memory_globals en=memory_globals pre ->
paid_addresses u en ->handler_rows pre u ->launch_rows en.
Proof.
intros Prefix Reach Data Same (sender & recipient & From & To & LocalTo & Case)
(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & Tables & Log & ToOk & pm & Pm & FromOk).
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D & _ & B & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split.
- refine(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+ rewrite D;exact(reached_domain _ _ _ _ Reach).
+ rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
refine(conj Log(conj From(conj To(conj _ (ToOk recipient LocalTo))))).
destruct Case as[->|Field];[exact(ToOk recipient LocalTo)|apply FromOk].
unfold gas_cell;rewrite(f_equal fst Data:memory pre=memory u);exact(Field pm Pm).
Qed.
End QbLB.

Module QbmE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbQf QbLB QazA QDk QY QT QU QZ Qaq QaK Qrg QaL QQ QbO QN Qhr Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.




Definition current_key (h pre:S) ev bs:Prop:=
exists pm addr,gas_cell h ev 112=panSem.Word pm /\
operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\gas_cell pre pm 32=panSem.Word addr /\
separated_block_account_key bs addr.

Definition funds_input (h pre:S) ev:Prop:=
exists bs pl rows n bo arr tx log builder anchor fence first,
indexed_transfer_tables pre bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\current_key h pre ev bs.

Lemma frame_buffer_separated ev bs:frame_record ev ->
separated_block_account_key bs(ev+n2w 240)%w.
Proof.
intros(L & H & _);right;change(w2n heap_limit)with scratchStart.
change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset;change(dimword 64)with 18446744073709551616;lia.
Qed.

Theorem funds_input_rows (h pre u:S)ev f tgt:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path funds_mark tgt u(function_body f)h ->funds_input h pre ev ->handler_rows pre u.
Proof.
intros Kind M Fr Ev Path (bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first &
Tables & J & pm & addr & Ptr & Safe & Old & New & Key).
assert(A:handler_addresses h u ev).
{ destruct Kind as[->| ->].
- exact(funds_addresses h u ev 241 tgt(or_introl eq_refl)M Fr Ev Path).
- exact(funds_addresses h u ev 242 tgt(or_intror eq_refl)M Fr Ev Path). }
destruct A as(p & to & P & Msg & To & Cases).
rewrite Ptr in P;injection P as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first.
refine(conj Tables(conj J(conj _ (ex_intro _ pm(conj Msg _))))).
- intros w W;unfold has_word in W,To;rewrite To in W;injection W as <-.
destruct Cases as[->|Field];[exact(frame_buffer_separated ev bs Fr)|].
specialize(Field Safe);rewrite Old in Field;now injection Field as <-.
- intros w W;rewrite New in W;now injection W as <-.
Qed.
End QbmE.

Module Q9W.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qaw QNd Qpz Qas QqU Qic Qaq Qct QEH Qa4 Qt8 QQ QjJ Qrp QRV Qan QJ QN QeP QG Qad Qgz Qao QaR Qax.
Import QmQ QY QZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.






Section PaidTables.
Context (bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Definition paid_tables {F}(x:state 64 F):Prop:=
lookup_handles x bs pl rows n bo arr tx log builder msg fence first /\
transaction_fields_after_record x tx /\remaining_links x tx.

Lemma paid_tables_heap {F}(x t:state 64 F):
paid_tables x ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
memaddrs t=memaddrs x ->be t=be x ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory x q) ->
paid_tables t.
Proof.
intros(Ix & Order & St & Cr) Keys Dom Byte Keep.
split;[exact(lookup_handles_heap_words x t _ _ _ _ _ _ _ _ _ _ _ _ Ix Keys Dom Byte Keep)|].
pose proof(proj1(proj1 Ix))as R.
pose proof R as(hp & _ & _ & _ & H & _ & Hi & BT & _).
assert(P:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
change(w2n hp<=scratchStart)in Hi.
destruct(old_owned_region_keeps_transaction_fields x t bs pl rows n bo arr tx log builder msg fence first
hp hp bs 80 R H P (N.le_refl _) Own BT Dom Byte (fun a Lo _=>Keep a ltac:(lia)))as(Cells & Transfer).
split.
- apply(transaction_field_floor_frame x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)].
all:cbn[tx_rows List.In];auto 10.
Qed.

Lemma paid_tables_expand (start x t:state 64 HostMemory.HostMemory) ev rec site args p ls rt r:
panSem.code start=guest_table ->reached QG.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_words x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
paid_tables x ->gas_cell t msg 32=gas_cell x msg 32 /\above_active_frame x t ev /\paid_tables t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl Tables.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
{ pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Msg & Fit & _).
unfold gas_cell;apply Low;refine(N.le_trans _ _ _ _ Hi);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
{ intros a A;apply Hz;[lia|apply above_field_disjoint|apply above_field_disjoint];lia. }
apply(paid_tables_heap x t Tables K Dom Be).
intros q End;exact(Low q End).
Qed.
End PaidTables.
End Q9W.

Module QlL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qk6 Qaw Qas QQm QU Qdo Qap QQ Qtp Qp6 Qai QJ Qaa QaH QaQ QN Qqc QG QsX QT.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition preserves_regions {F}(s t:state 64 F)bs tx msg fence first:Prop:=
forall owns,runtime_tables_owning s bs tx msg fence first owns ->
exists more,runtime_tables_owning t bs tx msg fence first more /\
forall b len,owns b len ->more b len.

Lemma regions_compose {F}(s u t:state 64 F)bs tx msg fence first:
preserves_regions s u bs tx msg fence first ->preserves_regions u t bs tx msg fence first ->
preserves_regions s t bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(mid & M & L);destruct(B mid M)as(more & T & H).
exists more;split;[exact T|intros b len I;exact(H b len(L b len I))].
Qed.

Theorem account_region_frame input ctxt initial k en z ret lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
executing_stack_state en ev rec ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true en tx key ->account_block_key en bs key ->has_word en(strlit "addr")key ->
preserves_regions en z bs tx msg fence first /\
forall a,w2n rec<=w2n a ->memory z a=memory en a.
Proof.
intros D start At U P Run Low Stack RM Sponge key Kp Kb Ka.
split.
2:{ destruct(executing_scratch_ptr en ev rec Stack)as(sp & Sp & Lo & Hi).
intros a A;exact(get_account_high_k input ctxt initial k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia) ltac:(lia) U P Run Low). }
intros owns Rt.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning en bs tx msg fence first O)by exact(combine_runtime_regions en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(function_body guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka
(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)
as(RMz & ROz & Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
End QlL.

Module QbHb.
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
Import Qpy Qaw QaA QpU QlL QaAm QaN5 Qas QY QT QQm QU QOE QdT QZ Qaq QaK QQ QcW QJn QbA Qac QbE Qbx QB1 QaQ QN Qar Qc0 QhG Qad Qb0 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Lemma warm_address_regions {F}(s t:state 64 F) ev r hp addr ret bs tx msg fence first (owns:word 64->N->Prop):
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
apply(owning_state_frame fin t bs tx msg fence first owns (eq_trans EndFrame Inner)).
exact(proj1(warm_set_owned en fin bs tx msg fence first r hp addr (n2w 1) rv owns BsR TxR MsgR Men
(owning_state_frame s en bs tx msg fence first owns eq_refl Init) (or_introl S152)
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row) Hp (or_intror(conj High Fit)) eq_refl eq_refl eq_refl SetCall)).
Qed.

Lemma warm_after_regions {F}(s t:state 64 F) ev r hp addr c ret bs tx msg fence first (owns:word 64->N->Prop):
frame_record ev ->mapped s ->active_child s ev ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
gas_cell s msg 152=Word(table_address r) ->w2n heap_limit<=w2n addr ->w2n addr+table_bytes r<=dimword 64 ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(owning_state_frame u t bs tx msg fence first owns EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(owning_state_frame fin u bs tx msg fence first owns Inner).
exact(warm_address_regions en fin ev r hp addr rv bs tx msg fence first owns Fr M Ev S168 (truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR (owning_state_frame s en bs tx msg fence first owns eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact Init.
Qed.

Lemma bal_warm_regions {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
preserves_regions s t bs tx msg fence first.
Proof.
intros M(N & Ix & LF & LH)Addr C E owns Rt.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning s bs tx msg fence first O)by exact(combine_runtime_regions s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
exists O;split;[|intros q len I;now left].
apply(owning_state_frame z t bs tx msg fence first O Ft).
exact(warm_after_regions en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
BsR TxR MsgR (owning_state_frame s en bs tx msg fence first O eq_refl RO)).
Qed.
End QbHb.

Module Qano.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qk6 QdV QpU QlL Q0a QazX QVz QaAm QbHb Qas Qel QT QU Qnp QpB Qav Qap QZ Qaq Qcj Qak Qmd Qja Qa4 QbC QqJ QgV QQ QcZ Qa7 QcW Qea Qye QJn Qab Qai Qcu QJ QhW Qac Qaa QN Qqc QG Qw3 Qad Qax Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.




Lemma regions_frame {F}(h x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->preserves_regions h x bs tx msg fence first ->
preserves_regions h y bs tx msg fence first.
Proof.
intros Eq H;refine(regions_compose h x y _ _ _ _ _ H _).
intros owns G;exists owns;split;[exact(owning_state_frame x y _ _ _ _ _ _ Eq G)|auto].
Qed.

Lemma regions_operand {F}(h x y:state 64 F)bs tx msg fence first:
operand_heap x y ->preserves_regions h x bs tx msg fence first ->
preserves_regions h y bs tx msg fence first.
Proof.
intros(G & D & B & W) H;refine(regions_compose h x y _ _ _ _ _ H _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp & _ & _ & _ & P & A & Max & _).
refine(owning_heap_frame x y bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold heap_ptr_at;rewrite G;exact P|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.

Lemma regions_stack {F} stmt(h s t:state 64 F)ev rec fuel r bs tx msg fence first:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
preserves_regions h s bs tx msg fence first ->preserves_regions h t bs tx msg fence first.
Proof.
intros Static M Fr St Run Flow H0;refine(regions_compose h s t _ _ _ _ _ H0 _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp & _ & _ & _ & H & A & Max & _).
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr St Run Flow)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(owning_heap_frame s t bs tx msg fence first owns hp hp R _).
constructor;[exact H|unfold heap_ptr_at;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.

Theorem account_tail_regions input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
let Rows:=fun x=>preserves_regions h x bs tx msg fence first in
(ext=true ->forall en z v aa ak,
reached main sys (account_lookup_body ext) en ->guest_arenas en ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Rows en ->startup_stack z ev rec /\Rows z) ->
Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Rows Code.
assert(Init:Rows h)by(intros owns R;exists owns;auto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(regions_operand h h t bs tx msg fence first Done Init)|apply(regions_frame h l1 t bs tx msg fence first F1)].
pose proof(regions_operand h h u1 bs tx msg fence first Keep1 Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(regions_frame h l2 l1 bs tx msg fence first F2).
pose proof(regions_operand h u1 u2 bs tx msg fence first Keep2 Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(regions_operand h u2 l2 bs tx msg fence first Done Rows2)|apply(regions_frame h l3 l2 bs tx msg fence first F3)].
pose proof(regions_operand h u2 u3 bs tx msg fence first Keep3 Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(regions_stack chg h u3 l3 ev rec 2 _ bs tx msg fence first Cc M3 Fr (proj1 LF3) E Lf Rows3). }
pose proof(regions_stack chg h u3 u4 ev rec 2 _ bs tx msg fence first Cc M3 Fr (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof(bal_warm_regions u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(regions_compose h u4 u5 _ _ _ _ _ Rows4 Warm)as Rows5.
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(regions_frame h last l3 bs tx msg fence first Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(regions_frame h u5 en bs tx msg fence first eq_refl Rows5).
assert(HZ:startup_stack z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(regions_compose h en z _ _ _ _ _ RowsE _).
exact(proj1(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben))))) Sponge _ Kp Kb Kaddr)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(regions_stack T h u6 last ev rec 3 r bs tx msg fence first Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf
(regions_frame h z u6 bs tx msg fence first eq_refl (proj2 HZ))).
Qed.
End Qano.

Module QK8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdV QpU QlL Qano QMy Qel QY Qic QZ Qaq Qct QEH QlI QbC QQ QcW Qea Qrp Qye QJ Qac Qag QN QeP QG Qqt Qad Qax.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Definition copy_watch {F}(h x:state 64 F)bs tx msg fence first ev rec addr:=
preserves_regions h x bs tx msg fence first /\cellP x ev rec addr(memory h addr).

Definition copy_clear (ev rec addr:word 64):=
kept_class ev rec addr /\operand_untouched ev addr /\w2n rec<=w2n addr /\
addr<>(ev+n2w 32)%w /\addr<>(ev+n2w 40)%w.

Lemma watch_frame {F}(h x y:state 64 F)bs tx msg fence first ev rec addr:
state_frame y=state_frame x ->copy_watch h x bs tx msg fence first ev rec addr ->
copy_watch h y bs tx msg fence first ev rec addr.
Proof.
intros E (R & C);exact(conj(regions_frame h x y _ _ _ _ _ E R)
(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) E) C)).
Qed.

Lemma watch_stack {F} stmt(h s t:state 64 F)ev rec fuel r bs tx msg fence first addr:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->copy_clear ev rec addr ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
copy_watch h s bs tx msg fence first ev rec addr ->copy_watch h t bs tx msg fence first ev rec addr.
Proof.
intros Static M Fr Gap (Cls & _) Run Flow (R & Cell).
exact(conj(regions_stack stmt h s t ev rec fuel r _ _ _ _ _ Static M Fr (proj1(proj1 Cell)) Run Flow R)
(phrase_cell stmt s t ev rec fuel r addr _ Static M Fr Gap Cls Cell Run Flow)).
Qed.

Lemma copy_expand_watch {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
copy_clear ev rec addr ->copy_watch o x bs tx msg fence first ev rec addr ->
copy_watch o t bs tx msg fence first ev rec addr.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
intros (_ & _ & Rx & N32 & N40) (R & _ & Bank & Cell).
split.
- refine(regions_compose o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp & _ & _ & _ & H & A & Max & _).
refine(owning_heap_frame x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+ unfold heap_ptr_at;rewrite(K (strlit "heap_ptr") ltac:(cbn;tauto));exact H.
+ intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/ i=232 ->gas_cell t ev i=gas_cell x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.
End QK8.

Module Q7m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qazz QdV Q1j QkH QVz QEV Qel QpG Qaq QaE QbC QQ Qea Qcu Qac QN.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table guestAst.


Import panLang.

Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Inductive refund_path:S->S->Prop:=
| refund_memory:forall x y,operand_heap x y ->refund_path x y
| refund_stack:forall stmt x y ev rec fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(stmt,x)=(r,y) ->launch_flow r ->refund_path x y
| refund_scratch:forall stmt x y r,evaluate(stmt,x)=(r,y) ->
(forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->refund_path x y
| refund_trans:forall x y z,refund_path x y ->refund_path y z ->refund_path x z.

Lemma refund_same (s t:S):state_frame t=state_frame s ->refund_path s t.
Proof.
intros E;apply refund_memory;split;[exact(f_equal globals E)|split;[exact(f_equal memaddrs E)|split;[exact(f_equal be E)|]]].
intros;rewrite(f_equal memory E:memory t=memory s);reflexivity.
Qed.

Lemma refund_rows (s t:S) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->refund_path s t ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After Path;induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(operand_rows x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Op).
- exact(rows_stack_step stmt x y ev rec fuel r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check M Fr St Run Flow Before After).
- intro R;refine(rows_dispatch_words bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After x y stmt r R Run _ _ Low);
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
- intro R;exact(J(IH R)).
Qed.

Lemma refund_cache (s t:S) ws item kb bs pl rows n bo arr tx log builder msg fence first:
refund_path s t ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intro Path;induction Path as[x y (G & D & B & W)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- apply(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption;intros;now rewrite G.
- exact(cache_stack_phrase ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel r Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ (Keys (strlit "ws") ltac:(discriminate)) D B Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
- intro R;exact(J(IH R)).
Qed.
End Transport.
End Q7m.

Module Qap3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiG Qano QK8 QVz Q7m QY QT QfH QZ Qaq QaI QaC Qb5 QbC Qtl QQ QN.
Import QmQ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Import ListNotations.


Definition setup_plain {F}(x z:state 64 F) ev :=
operand_heap x z /\ (forall i,i=168 \/ i=176 -> gas_cell z ev i=gas_cell x ev i) /\ above_active_frame x z ev.

Section Setup.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>copy_watch o x bs tx msg fence first ev rec a).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Clear:copy_clear ev rec a)
(Hand:handler_outside ev rec a).

Lemma setup_local (s t:state 64 F):
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(w2n x<w2n ev \/w2n ev+280<=w2n x \/exists j,List.In j[8;16;24;32;40;88;136;168;176;232] /\x=(ev+n2w j)%w) ->memory t x=memory s x) ->
memory t a=memory s a ->Watch s ->Watch t /\setup_plain s t ev.
Proof.
intros G D B K Word (Reg & Stack & Bank & Old).
assert(L:operand_heap s t).
{ refine(conj G(conj D(conj B _)));intros x Low;apply K;left;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia. }
split.
2:{ split;[exact L|split].
- intros i I;apply K;right;right;exists i;split;[cbn;intuition congruence|reflexivity].
- intros addr Hi;apply K;right;now left. }
split;[exact(regions_operand o s t _ _ _ _ _ L Reg)|split].
- exact(proj1(light_frame_keep s t s ev rec Fr Gap G ltac:(intros q [A|[A|(j & In & ->)]];apply K;[now left|right;now left|right;right;exists j;split;[cbn in In|-*;tauto|reflexivity]]) (conj Stack(fun _ _=>eq_refl)))).
- split;[|exact(eq_trans Word Old)].
intros b c L8 L232;unfold gas_cell in L8,L232.
rewrite K in L8 by(right;right;exists 8;cbn;auto).
rewrite K in L232 by(right;right;exists 232;split;[cbn;tauto|reflexivity]).
exact(Bank b c L8 L232).
Qed.

Lemma setup_store (x z:state 64 F) dst val r:
slot_write[72;184]dst val=true ->Watch x ->
evaluate(panLang.Store dst val,x)=(r,z) ->launch_flow r ->Watch z /\setup_plain x z ev.
Proof.
intros Sq Ix Run Flow.
pose proof(proj1(proj1(proj1(proj2 Ix))))as Ev.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev ptr v Sq Ev A V)as(i & wv & In & -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(setup_local x z(proj2(store_keeps_bindings _ _ _ _ Run))D B _ _ Ix).
2:{ apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));apply(proj1 Hand);cbn in In|-*;tauto. }
intros addr Aw;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

Lemma setup_mask (x z:state 64 F) v:
mapped x ->Watch x ->
evaluate(function_body guestFn_to_address_masked,x)=(Some(panSem.Return v),z) ->Watch z /\setup_plain x z ev.
Proof.
intros M Ix Run.
pose proof(proj1(proj1(proj1(proj2 Ix))))as Ev.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes x z ev v(proj1 M)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(G & Mem).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(setup_local x z G D B _ _ Ix).
- intros q[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
- apply Mem;left;exact(proj2(proj1(proj2 Clear))).
Qed.
End Setup.
End Qap3.

Module Q8Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmQ QbmE Q9W Qap3 QY QZ Qaq Qrg QbO Qac QN.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.






Definition target_cells (s t:S) ev msg:Prop:=
gas_cell t msg 32=gas_cell s msg 32 /\above_active_frame s t ev.

Lemma target_trans (s x t:S) ev msg:
target_cells s x ev msg ->target_cells x t ev msg ->target_cells s t ev msg.
Proof.
intros(A & B)(C & D);split;[exact(eq_trans C A)|].
intros a High;exact(eq_trans(D a High)(B a High)).
Qed.

Lemma target_plain (x t:S) ev bs pl rows n bo arr tx log buf msg fence first:
paid_tables bs pl rows n bo arr tx log buf msg fence first x ->
setup_plain x t ev ->target_cells x t ev msg.
Proof.
intros Tables ((_ & _ & _ & Low) & _ & Upper);split;[|exact Upper].
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Msg & Fit & _).
unfold gas_cell;apply Low;refine(N.le_trans _ _ _ _ Hi).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Definition target_location (s:S) ev msg bs:Prop:=
exists pm addr,gas_cell s ev 112=panSem.Word pm /\gas_cell s pm 32=panSem.Word addr /\
separated_block_account_key bs addr /\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).

Lemma located_current_key (s h pre:S) ev bs pl rows n bo arr tx log buf msg fence first:
frame_record ev ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->
target_location s ev msg bs ->target_cells s pre ev msg ->
current_key h pre ev bs.
Proof.
intros(Lo & Hi & _) E Tables (pm & addr & Ptr & Field & Key & Loc)(Low & High).
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:gas_cell pre pm 32=gas_cell s pm 32).
{ destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold gas_cell in *;rewrite(f_equal memory E:memory h=memory s),Cell.
refine(conj Ptr(conj _ (conj Field(conj Field Key)))).
destruct Loc as[->|Top].
- pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & _ & _ & Hp & _ & _ & _ & Msg & Fit & _).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite Slot,frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply above_field_disjoint;lia|right;lia].
Qed.
End Q8Y.

Module QcQt.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qaq QY Qa7 Qap Qcu QjJ QbD.
Open Scope N_scope.

Definition beacon_initial_operands {F}(s:state 64 F)(bs:word 64):=
exists ev rec current target pl rows n bo arr tx log builder fence tab,
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
w2n current+40<=scratchStart /\gas_cell s ev 112=Word current /\gas_cell s current 32=Word target /\
88<=w2n target /\w2n target+20<=w2n bs /\storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
(startup_stack s ev rec /\ lookup_handles s bs pl rows n bo arr tx log builder current fence tab) /\cell_nat s ev 16=0.
End QcQt.

Module QcQu.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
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
Import Qav QY QU Qat Qaj QdZ Qdc.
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
Import Qet Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO QaX.
Import QzE QbT Qbe.
Import Qxc Qbl QbJ.
Import Qef.
Import QbE Qlw Qb0 Qvj Qa2 Qaw QaH Qad QZ Q1w.
Import Qam Q4V Qbk Qbi Qd1.
Lemma linked_access_frame {F}(s t:state 64 F)hp stop msg other:
linked_access_group s hp msg other ->w2n msg+176<=w2n hp ->
table_heap_frame s t hp stop ->linked_access_group t stop msg other.
Proof.
intros(a & b & Rows & A & B & owns & G & Unique) Room [H E Al Span BG TG Dom Byte Keep].
assert(Same:forall r base len addr,List.In r(other++[a;b]) ->instance_segments r base len ->
contained_word base len addr ->memory t addr=memory s addr).
{ intros r base len addr I Seg [Lo End].
destruct(proj1(proj1 G r I))as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Limit);apply Keep;lia. }
assert(L:forall r,List.In r(other++[a;b]) ->linked_or_empty s r ->linked_or_empty t r).
{ intros r I Link;apply(proj2(truncate_row_segments s t hp r (conj(proj1(proj1 G r I)) Link) Dom Byte (fun base len addr=>Same r base len addr I))). }
exists a,b;split.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [Lo End];apply Keep;lia]|exact Rows].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- split;[apply L;[apply in_or_app;right;cbn;auto|exact A]|split;[apply L;[apply in_or_app;right;cbn;auto|exact B]|]].
exists owns;split;[exact(runtime_group_data_frame s t hp stop _ _ G (proj1 Span) Dom Byte Same)|exact Unique].
Qed.
End QcQu.

Module Qdi7.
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
Import Qfx Qbn QHn Ql6 QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx QqO QLt QGs QJV QKY Qvy Qcd QcU QcI.
Import Qa7.
Import Qbjv QadW QaPL Qc4 Qhk.
Import Qcwt Qcwu Qb1P Qb9O QjJ Q2i QaH QbE QdT.
Import QcOp.
Theorem returning_indexed_wrapper input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper target=memory sys target /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first /\lookup_handles wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(returning_wrapper_lookup_facts input ctxt s0 k sys fin lower bs pl rows n bo arr ret). Qed.
End Qdi7.

Module Qdi8.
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
Import Qfx Qbn QHn Ql6 QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx QqO QLt QGs QJV QKY Qvy Qcd QcU QcI.
Import Qa7.
Import Qbjv QadW QaPL Qc4 Qhk.
Import Qa4i Q4V QaH Qcf QbE QagH.
Import Qdi7 QjJ.
Theorem indexed_system_linked_access input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper target=memory sys target /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first /\lookup_handles wrapper bs pl rows n bo arr tx log builder msg fence first /\exists hp other,heap_ptr_at wrapper hp /\linked_access_group wrapper hp msg other.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(returning_indexed_wrapper input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)
as(wrapper & last & msg & tx & log & builder & target & Target & Word & To & W & Wrap & Exit & Time & Name & Ord & Gr & fence & first & Tables & Ix).
pose proof(reached_return_time _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(a & b & hp & P1 & P2 & _ & _ & _ & Cold & Storage).
pose proof(proj1 Storage)as Heap.
assert(R:exists other,linked_access_group wrapper hp msg other).
{ apply(empty_message_access_group wrapper bs pl rows n bo arr tx log builder msg fence first hp (seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ Tables) Heap).
- destruct P1 as(_ & A);unfold gas_cell in A;unfold load_table;rewrite A.
destruct Cold as(keys & nodes & order & half & Layout & Head & Root & Rest);exact Root.
- destruct P2 as(_ & A);unfold gas_cell in A;unfold load_table;rewrite A.
destruct Storage as(_ & _ & _ & keys & nodes & order & half & Layout & Head & Root & Rest);exact Root. }
destruct R as(other & R);exists wrapper,last,msg,tx,log,builder,target;repeat first[assumption|split|exists fence,first|exists hp,other].
Qed.
End Qdi8.

Module QcQv.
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
Import Qfx Qbn QHn Ql6 QmV QmX QC0 Qbx.
Import QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx QqO QLt QGs QJV QKY Qvy Qcd QcU QcI.
Import Qa7.
Import Qbjv QadW QaPL Qc4 Qhk.
Import Qcwt Qcwu Qb1P QjJ Q2i QaH QbE QdT.
Import Qxk Qb9O Qja.
Lemma lookup_handles_heap_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
table_heap_frame s t hp stop ->lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros G M ((_ & Cache & Idx) & Order) Frame.
pose proof(frame_message_tables s t bs pl rows n bo arr tx log builder msg fence first hp stop M Frame)as Mt.
pose proof(message_before_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop M Frame)as Room.
destruct Frame as[H P Al Span Bg Tg D B Old].
split;[split;[exact(seed_runtime_message t bs pl rows n bo arr tx log builder msg fence first Mt)|exact(premessage_indexes_words s t bs pl rows n bo arr tx log builder hp stop G H P (proj1 Span) Cache Idx D B (fun a _=>Old a))]|].
assert(Slots:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Low;unfold load_table;rewrite Old;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Order.
Qed.
End QcQv.

Module Qdi9.
Import Qxk.
Import Qaw Qbk.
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
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qa7.
Import QagH Qxk.
Import Q4V QcQu QcMa.
Import QkA.
Import Qdi8 QcQv QjJ Qja.
Theorem indexed_process_ordered_access input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists en mid frame msg te before returned out tx log builder target,has_word sys(strlit "target")target /\memory en target=memory sys target /\gas_cell en msg 104=Word target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\has_word en(strlit "msg")msg /\empty_message en msg te /\
(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables en bs pl rows n bo arr tx log builder /\(exists fence first,active_message_tables en bs pl rows n bo arr tx log builder msg fence first /\lookup_handles en bs pl rows n bo arr tx log builder msg fence first /\exists hp other,heap_ptr_at en hp /\linked_access_group en hp msg other /\message_warm_order en msg) /\system_recipient_inputs en msg bs /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\
has_word before(strlit "out")out /\state_frame before=state_frame returned /\
exists entry,reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
reached message_wrapper entry process_body en /\evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned).
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(indexed_system_linked_access input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)
as(wrapper & last & msg & tx & log & builder & target & Target & OperandEq & To & Site & Wrap & Exit & Time & Msg & Order & G & fence & first & Warm & Ix & heap0 & other & Heap0 & Access).
pose proof(path_clock_bound _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(system_message_target start wrapper msg lower M (declaration_base _ _ _ D) Root U P ltac:(lia) Msg)as(ptr & Low & Region & Cell).
destruct(system_message_authorization input ctxt s0 k wrapper msg lower D Root U P ltac:(lia) Msg)as(te & _ & Gap & Sized & Link & Zero).
assert(Empty:empty_message wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0 & o0 & f0 & _ & _ & _ & _ & _ & B0 & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia) Msg B0)as Inputs.
destruct Inputs as(actual & Lower & UpperT & Cell24 & Cell32 & Cell104 & Cell136 & ZeroTail).
rewrite To in Cell24;injection Cell24 as <-.
assert(Inputs:system_recipient_inputs wrapper msg bs)by(exists target;auto 8).
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Wrap)
as(vs & pc & ls & rt & val & returned & post & Args & Look & In & R & Post & Tail & EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(shaped_one val(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity) L R))as(out & ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in * end.
assert(G0:active_block_transaction_tables entry bs pl rows n bo arr tx log builder)by exact G.
destruct(active_wrapper_process entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en & mid & frame & E & Body & Name & InitMsg & Good & h & stop & Prefix).
assert(Ientry:lookup_handles entry bs pl rows n bo arr tx log builder msg fence first)by(destruct Ix as(Iw & Hw);split;[exact(lookup_indexes_data wrapper entry bs pl rows n bo arr tx log builder msg fence first Iw eq_refl eq_refl eq_refl)|exact Hw]).
pose proof(lookup_handles_heap_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop G0 Warm Ientry Prefix)as Ien.
assert(WarmE:active_message_tables en bs pl rows n bo arr tx log builder msg fence first)by(exact(frame_message_tables entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:system_recipient_inputs en msg bs)by(exact(system_recipient_inputs_frame entry en msg bs h stop Inputs Prefix (message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Room:w2n msg+176<=w2n h)by(exact(message_before_frame entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(H0s:heap_ptr_at entry h)by(destruct Prefix as[H0 _ _ _ _ _ _ _ _];exact H0).
assert(Gentry:linked_access_group entry h msg other).
{ unfold heap_ptr_at in Heap0,H0s;change(FLOOKUP(globals wrapper)(strlit "heap_ptr")=Some(ValWord h))in H0s;rewrite H0s in Heap0;injection Heap0 as <-.
exact(linked_access_state_frame wrapper entry _ _ _ eq_refl Access). }
pose proof(linked_access_frame entry en h stop msg other Gentry Room Prefix)as AccessEn.
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
pose proof G0 as(heap & o & f & Heap & _ & _ & BFit & TFit & _);unfold heap_ptr_at in H0,Heap;rewrite H0 in Heap;injection Heap as <-.
pose proof(initialized_message_warm_order input ctxt s0 k wrapper msg lower D Root U P ltac:(lia) Msg)as Order0.
assert(OrderEn:message_warm_order en msg)by(apply(message_warm_order_frame entry en msg ltac:(pose proof(w2n_lt h);lia));[intros addr [Lw Hw];apply Keep;lia|exact Order0]).
assert(We:memory en target=memory sys target)by(rewrite(Keep target ltac:(lia));exact OperandEq).
assert(Ce:gas_cell en msg 104=Word target).
{ unfold gas_cell;rewrite Keep;[exact Cell104|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder,target;split;[exact Target|split;[exact We|split;[exact Ce|split;[exact Lower|split;[exact UpperT|]]]]];split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|split;[exact Good|split;[exists fence,first;split;[exact WarmE|split;[exact Ien|];exists stop,other;exact(conj H1(conj AccessEn OrderEn))]|split;[exact ArgsEn|split;[exact I|split;[apply bind_same|split;[reflexivity|exists entry;auto]]]]]]]]]]].
Qed.
End Qdi9.

Module Qdja.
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
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qaak Q0A QeC Qeq QoP QH7.
Import Qa7.
Import QiI.
Import QajV.
Import Q4V QcQu.
Import Qv1 Q8i Qf8 QbE Qft.
Import QkA Qc6.
Import Qdi9 QcQv QjJ.
Theorem indexed_ordered_child_rows input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists after last frame msg te before returned out tx log builder target,has_word sys(strlit "target")target /\memory after target=memory sys target /\gas_cell after msg 104=panSem.Word target /\
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\(exists fence first,active_message_tables after bs pl rows n bo arr tx log builder msg fence first /\lookup_handles after bs pl rows n bo arr tx log builder msg fence first /\exists hp other,heap_ptr_at after hp /\linked_access_group after hp msg other /\child_message_links after frame msg /\(exists a b,child_access_rows after hp frame a b /\w2n bs<=w2n(table_address a) /\w2n bs<=w2n(table_address b)) /\saved_table after frame 168 264 /\saved_table after frame 176 272) /\(system_recipient_inputs after msg bs /\message_warm_handle after frame msg) /\
reached (function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark before /\has_word before(strlit "out")out /\state_frame before=state_frame returned.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(indexed_process_ordered_access input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)
as(en & mid & frame & msg & te & before & returned & out & tx & log & builder & target & Target & Operand & Code & Low & High & Site & Body & Name & Empty & Order & G & (fence & first & Warm & Ix & h0 & other & H0 & Access & OrderEn) & Inputs & I & Out & Frame & _).
assert(Un:unpaired_releases_from QG.entry_call start (lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:saved_pair_words QG.entry_call start (lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Site)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(active_process_access_open input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D Un Pn (reached_trans _ _ _ _ _ _ At Site) Name Empty G Body ltac:(lia))
as(after & last & Tail & Exec & Ch & Layout & Packet & Link & Env & Active & h & Prefix & Handle).
pose proof(lookup_handles_heap_frame en after bs pl rows n bo arr tx log builder msg fence first h h G Warm Ix Prefix)as Ia.
pose proof(frame_message_tables en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)as WarmA.
pose proof(system_recipient_inputs_frame en after msg bs h h Inputs Prefix (message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix))as ArgsA.
assert(Room:w2n msg+176<=w2n h)by(exact(message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)).
assert(Eh:h0=h)by(destruct Prefix as[H _ _ _ _ _ _ _ _];unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as E;exact(eq_sym E)).
subst h0;pose proof(linked_access_frame en after h h msg other Access Room Prefix)as Aafter.
destruct Prefix as[Hp Hp1 Al Span B T Dom Byte Keep].
pose proof G as(heap & o & f & Heap & _ & _ & BsFit & TxFit & _);unfold heap_ptr_at in Hp,Heap;rewrite Hp in Heap;injection Heap as <-.
destruct(Handle fence first Warm)as(WarmHandle & Storage & SavedA & SavedB).
assert(Account:load_table(memory after)frame 168=load_table(memory after)msg 152).
{ destruct WarmHandle as(tab & Ev & ChA & MsA);unfold gas_cell in ChA,MsA;unfold load_table;rewrite ChA,MsA;reflexivity. }
pose proof(scratch_child_access_rows after h msg frame other Aafter (proj1 Layout)(proj2 Span)Account Storage)as (acc & stor & RowsPair).
assert(OrdA:message_warm_order after msg)by(apply(message_warm_order_frame en after msg ltac:(pose proof(w2n_lt h);lia));[intros addr [Lw Hw];apply Keep;lia|exact OrderEn]).
assert(Both:exists a b,child_access_rows after h frame a b /\w2n bs<=w2n(table_address a) /\w2n bs<=w2n(table_address b)).
{ exists acc,stor;split;[exact RowsPair|];pose proof RowsPair as(Pa & Pb & _);rewrite Pa,Pb,Account,Storage;destruct WarmA as(_ & _ & _ & _ & _ & _ & _ & BF & TF & MF & _);unfold message_warm_order in OrdA;lia. }
exists after,last,frame,msg,te,before,returned,out,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));exact Operand|split;[unfold gas_cell;rewrite Keep;[exact Code|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]|]]];exact(conj(reached_trans _ _ _ _ _ _ Site Tail)(conj Exec(conj Ch(conj Layout(conj Packet(conj Link(conj Env(conj Order(conj Active(conj (ex_intro _ fence (ex_intro _ first(conj WarmA(conj Ia(ex_intro _ h(ex_intro _ other(conj Hp1(conj Aafter(conj(conj Account Storage)(conj Both(conj SavedA SavedB)))))))))))(conj (conj ArgsA WarmHandle)(conj I(conj Out Frame))))))))))))).
Qed.
End Qdja.

Module Qcye.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qft QbJ Qaw Qc4 Qb1 Qxk Qf8 Qc6 QY QT QiI QU QcV Q2g Qb2 Q1b Qet Qap QaP Qdja Qcd Q4V QaS Qa7 Qeq Qk3 QjJ Qai Qbd Qaf QJ Qac QaN QciT QeC Qaa QN Qar QG QhV Qaz Qbz Qc7 Qad Qkv QOl QdY QoU.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import QeH QeO.
Theorem beacon_rows_at_entry input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->lower<=clock first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs /\journal_output_state first bo arr(n2w 0) /\forall fin ret,
evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists after last frame msg te before returned out tx log builder target,gas_cell after frame 64=panSem.Word(n2w 30000000) /\(exists rc fee,(fee=0 \/fee=100 \/fee=3000) /\forall post,reached (function_body guestFn_process_unchecked_system_transaction)first prepared post -> singleton_root post frame rc /\spendable post frame+fee=30000000) /\has_word first(strlit "target")target /\gas_cell after msg 104=panSem.Word target /\
(forall q probe,reached QG.entry_call start q probe ->memory probe target=memory after target ->installed_index_miss probe target) /\
reached (function_body guestFn_process_unchecked_system_transaction)first process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\(exists fence first_tab,active_message_tables after bs pl rows n bo arr tx log builder msg fence first_tab /\lookup_handles after bs pl rows n bo arr tx log builder msg fence first_tab /\exists hp other,heap_ptr_at after hp /\linked_access_group after hp msg other /\child_message_links after frame msg /\(exists a b,child_access_rows after hp frame a b /\w2n bs<=w2n(table_address a) /\w2n bs<=w2n(table_address b)) /\saved_table after frame 168 264 /\saved_table after frame 176 272) /\(system_recipient_inputs after msg bs /\message_warm_handle after frame msg) /\
reached (function_body guestFn_process_unchecked_system_transaction)first system_incorporate_then_mark before /\has_word before(strlit "out")out /\state_frame before=state_frame returned.
Proof.
intros D start At First Frame Cut U P.
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
destruct(first_beacon_table_groups input ctxt s0 k first lower D Root Cut U P)
as(b0 & f0 & hdr & bo & arr & pl & rows & n & bs & At0 & _ & Frame0 & _ & J0 & Input & KeyEnd & Head & I0 & B0).
assert(b0=b)by exact(unique_beacon_call_state start b0 b (evaluate_decls_functions _ guestAst s0 D) At0 At);subst b0.
assert(F:state_frame first=state_frame f0)by congruence.
assert(Journal:journal_output_state first bo arr(n2w 0)).
{ change(journal_output_state(state_frame first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:initial_block_tables first bs).
{ change(initial_block_tables(state_frame first)bs);rewrite F;exact I0. }
assert(Builder:installed_builder_regions first(w2n arr+128)).
{ change(installed_builder_regions(state_frame first)(w2n arr+128));rewrite F;exact B0. }
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
assert(HeapFloor:allocated_through(w2n(block_key_address bs)+64)(globals first)).
{ destruct Journal as(hp & key & log & b0 & tab & _ & _ & _ & _ & _ & _ & _ & Gap & (_ & _ & (h & Ptr & Fit) & _) & _);exists h;split;[exact Ptr|lia]. }
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret Run Time.
pose proof Input as(_ & Bs & Lo & Fit & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
destruct(indexed_ordered_child_rows input ctxt s0 k first fin lower bs pl rows n bo arr ret D (reached_trans _ _ _ _ _ _ At First) U P ltac:(lia) Run ltac:(lia) B Group Initial HeapFloor Floor KeyLo)as(after & last & frame & msg & te & before & returned & out & tx & log & builder & target & Target & Word & Code & Rest).
pose proof Rest as(Child & Exec & _ & Layout & _).
assert(Prep:reached(function_body guestFn_process_unchecked_system_transaction)first preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(returning_system_prepared_meter input ctxt s0 k first fin lower bs pl rows n bo arr ret D (reached_trans _ _ _ _ _ _ At First) U P ltac:(lia) Run ltac:(lia) B Group Floor KeyLo)
as(a & z & c & m & rc & g & A & E & _ & RootAt & _ & Paid & _ & _ & _ & finish & fee & value & _ & Fee & _ & _ & _ & _ & All & _).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(a=after)by(exact(unique_system_preparation first a after (path_code _ _ Cs _ _ (reached_trans _ _ _ _ _ _ At First)) A Prep));subst a.
rewrite Exec in E;injection E as <- _.
exists after,last,frame,msg,te,before,returned,out,tx,log,builder,target;split;[exact Paid|];split;[exists rc,fee;exact(conj Fee All)|];split;[exact Target|];split;[exact Code|split;[|exact Rest]].
intros q probe Reach Eq;apply(first_beacon_operand_frame input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) U P q probe Reach);now rewrite Eq,Word.
Qed.
End Qcye.

Module Qdjb.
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
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QYv QzI Qd3 QGr Qe2 Qc7 QbA.
Import QPJ.
Import Q9M QiI QtC QrP Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW Qab QaK.
Import QER Qh0 Qf8 Qc6 Qzx Qqf QbE.
Import QtR Qcn Qara QNP Qdc.
Import QaE2 QdT.
Import Qaav Qabu QdN QN5 Qd6 Qah ProtectedGlobal.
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
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QYv QzI Qh0 Qd3 QGr Qe2 Qc7 QbA.
Import QPJ.
Import Q9M QiI QtC QrP Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW Qab QaK.
Import Q6f.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Q7z.
Import Qaav Qabu QdN QN5 Qd6 Qah ProtectedGlobal.

Import QaiZ.
End Qdjb.

Module Qdjc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaq QZ QY QhE Qc7 QaK Qavy Qao Qaj QaI QaC QaG QaA Qau QoP QJ Qaf QeT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qazg Qazw Qcm Qae Qad Qab QGs QaW QfH.
Lemma heap_away_child child a:frame_record child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L & Bound & _) Low i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma refill_call_free_word {F}(s t:state 64 F)child a:
mapped s ->frame_record child ->active_child s child ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->evaluate(refill_call,s)=(None,t) ->
locals t=locals s /\active_child t child /\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & _ & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "refill_frame_state_gas")=Some([],(function_body guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in *.
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L0).
destruct(active_frame_read en child 192 M Fr Ev ltac:(lia) eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(function_body guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(active_child mid child);unfold active_child;rewrite(full_globals_sound _ _ (preserves_key_sound _ 0) _ Check en mid _ (proj1 M) Body);exact Ev|].
apply(refill_frame_writes en mid child left spill v Ev L0 S Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma halt_call_free_word {F}(s t:state 64 F)child err a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "perr")err ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->
evaluate(halt_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & v & mid & A & L & Body & _ & ->).
assert(D:FLOOKUP guest_table(strlit "frame_halt")=Some([(strlit "err",One)],(function_body guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold has_word in Err;rewrite Err in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(active_frame_read en child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L0).
destruct(active_frame_read en child 184 M Fr Ev ltac:(lia) eq_refl)as(spent & S).
apply(halt_frame_writes en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma cleanup_free_word {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->a<>(msg+n2w 48)%w ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(gas_addr(strlit "ev")200)(Const(n2w 0)))(Seq refill_call(Seq halt_call restore_parent))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & Gu),(store_keeps_bindings _ _ _ _ Second)as(Ly & Gy).
assert(Eu:active_child u child)by(unfold active_child;rewrite Gu;exact Ev).
assert(Ey:active_child y child)by(unfold active_child;rewrite Gy;exact Eu).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & _ & Wu).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_free_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_free_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply Low;lia].
Qed.
End Qdjc.

Module Qdjd.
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
Import Qx6 Qou Qhw.
Import Qcm.
Import QES Qyy Qe3 Qff Q4b QhD Qe2.
Import QI1 Qaq QbE Qg6 Qqf Qa39 QTF.
Import Qa7 QfB Qa8 QaH Qam QbKy Qf8 Qb0 Qd1 Qc6.
Import Qbi QaX QqE.
Lemma cleanup_output_child_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->heap_ptr_at s hp ->
child_access_rows s floor child a b ->child_message_links s child msg ->
memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off [48] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->gas_cell t child off=gas_cell s child off) ->
child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first child floor a b G R (proj1 L)(proj2 L))as(h & H & Al & Lim & R').
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(runtime_warm_regions s bs pl rows n bo arr tx log builder msg fence first child floor a b G R (proj1 L)(proj2 L))as(A & B).
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & Fence & Top & First & _).
assert(h=hp)by(change(heap_ptr_at s h)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i [48] ->i<=168)by(intros i [<-|[]];lia).
assert(P:forall r,truncate_row s hp r ->apart_from owns r ->truncate_row t hp r).
{ intros r Row Sep;apply(truncate_row_segments s t hp r Row Dom Byte);intros base len addr Seg (Start & End).
pose proof Row as((Base & Width & Wide & Rep) & _).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence (w2n first-w2n fence) base len Reg Seg);unfold segment_apart in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->load_table(memory t)child i=load_table(memory s)child i)by(intros i I;unfold load_table;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[]];lia]. }
destruct R' as(Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
split;[unfold child_access_rows;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold child_message_links in *;rewrite !C,!M by auto;exact L.
Qed.
End Qdjd.

Module Qdje.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaq QZ QY QhE Qc7 QaK Qavy Qao Qaj QaI QaC QaG QaA Qau QoP QJ Qaf QeT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qazg Qazw Qcm Qae Qad Qab QGs QaW QfH.
Import Qazh Qac Qd3 Qavy QaB9 Qad6 QuV Qai Qih Qul.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QWB Qaw Qbl Qaqd Qdjc Qdjd Qf8 Qc6 Qqf QaH Qav.
Theorem cleanup_child_rows {F}(s t:state 64 F) child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->child_access_rows s floor child a b ->child_message_links s child msg ->
exists hp,child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run Rt R L.
pose proof G as(hp & _ & _ & _ & H & _ & Hi & _ & _ & _ & Top & First & _).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists hp;apply(cleanup_output_child_rows s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt H R L Dom Byte).
- intros addr Bound Away;exact(cleanup_heap_word s t child msg bank err rv addr M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48 (or_introl eq_refl)) Run).
- intros j J;unfold gas_cell;apply(cleanup_free_word s t child msg bank err rv _ M Fr Ev Msg Bank Err);try exact Run.
+ intros off Small X Y Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(w2n hp<=scratchStart)in Hi;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;unfold scratchStart in *;lia);pose proof(proj1 Fr);lia.
Qed.
Theorem matched_handler_child_rows {F}(start h t:state 64 F) lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
owns fence(w2n first-w2n fence) ->message_tables_owning h bs tx msg fence first owns ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->(forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->child_access_rows h floor child a b ->child_message_links h child msg ->
exists hp,child_access_rows t hp child a b /\child_message_links t child msg.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run Cover R L.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(handler_message_region start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
assert(Gu:message_tables_owning u bs tx msg fence first owns)by(change(message_tables_owning(state_frame u)bs tx msg fence first owns);now rewrite Frame).
apply(cleanup_child_rows u t child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b (mapped_preserved _ _ _ _ Call Mh) Fr);try assumption.
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;rewrite Names;exact Msg.
- unfold has_word;rewrite Names;exact Bank.
- unfold has_word;rewrite Names;exact Err.
- apply seed_runtime_message;exact(narrow_message_tables u bs tx msg fence first owns _ Cover Gu).
- exact(child_access_rows_frame h u _ _ _ _ Frame R).
- exact(child_message_links_frame h u _ _ (f_equal (@memory _ _)Frame)L).
Qed.
End Qdje.

Module Qdjf.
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
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QYv QzI Qd3 QGr Qe2 Qc7 QbA.
Import QPJ.
Import Q9M QiI QtC QrP Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW Qab QaK.
Import QER Qh0 Qf8 Qc6 Qzx Qqf QbE.
Import QtR Qcn Qara QNP Qdc.
Import QaE2 QdT.
Import Qaav Qabu QdN QN5 Qd6 Qah ProtectedGlobal.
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
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QYv QzI Qh0 Qd3 QGr Qe2 Qc7 QbA.
Import QPJ.
Import Q9M QiI QtC QrP Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW Qab QaK.
Import Q6f.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Q7z.
Import Qaav Qabu QdN QN5 Qd6 Qah ProtectedGlobal.

Import QaiZ.
Import QciP QciQ QGJ QjJ.
Import QajE QgK Qct.
End Qdjf.

Module Qdjg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaq QZ QY QhE Qc7 QaK Qavy Qao Qaj QaI QaC QaG QaA Qau QoP QJ Qaf QeT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma scalar_store_frames_marks {F}(s t:state 64 F) child addr value dst w:
frame_record child ->captured_frame_packet s child ->eval s addr=Some(ValWord dst) ->
eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->
evaluate(Store addr value,s)=(None,t) ->captured_frame_packet t child.
Proof.
intros Fr (sp & fp & X & Y & Bound & Al & Safe) A V Sep Run.
destruct(stored_word _ _ _ _ _ _ A V Run)as(_ & _ & Keep).
exists sp,fp;unfold gas_cell in *;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qazg Qazw Qcm Qae Qad Qab QGs QaW QfH.
Import Qazh Qac Qd3 Qavy QaB9 Qad6 QuV Qai Qih Qul.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qag QaRG QjJ QGJ Qaw QaH QcMH Qaim Qja Q2i QbE.
Theorem cleanup_lookup_handles {F}(s t:state 64 F) child bs pl rows n bo arr tx log builder msg fence first bank err rv:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Msg Bank Err ((Rt & Code & Idx) & Ord) G Run;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Keys:forall k,List.In k(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(full_globals_sound k _ (preserves_key_sound k 4) cleanup_stores Checks s t _ (proj1 M) Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(cleanup_message_tables s t child bs tx msg fence first _ bank err rv M Fr Ev Msg Bank Err (or_intror(conj eq_refl eq_refl)) G Run)as Gt.
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a L Away;exact(cleanup_heap_word s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) Away Run)).
split;[split;[exact(seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ Gt)|eapply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros a Fit Away;apply Keep;[exact Fit|apply Away;lia]]]|].
pose proof G as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & Top & End & _);unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Slots:forall j,j=152 \/j=160 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j J;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|intros E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite (Slots 152 (or_introl eq_refl)),(Slots 160(or_intror eq_refl));exact Ord.
Qed.
Theorem matched_handler_lookup_handles {F}(start h t:state 64 F) lower child bs pl rows n bo arr tx log builder msg fence first rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start prep_handler h ->lower<=clock h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
lookup_handles h bs pl rows n bo arr tx log builder msg fence first ->active_message_tables h bs pl rows n bo arr tx log builder msg fence first ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M B U P At Time Fr Ev Msg Snap Ix G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(handler_message_region start h lower M B U P At Time)as(other & bank & _ & _ & Bank).
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in Site,End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
assert(Gu:active_message_tables u bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame u)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
pose proof(lookup_handles_data h u bs pl rows n bo arr tx log builder msg fence first Ix (f_equal (@memory_globals _) Frame)(f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame))as Iu.
apply(cleanup_lookup_handles u t child bs pl rows n bo arr tx log builder msg fence first bank err rv (mapped_preserved _ _ _ _ Call Mh) Fr);try assumption.
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;rewrite Names;exact Msg.
- unfold has_word;rewrite Names;exact Bank.
- unfold has_word;rewrite Names;exact Err.
Qed.
End Qdjg.

Module Qdjh.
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
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QYv QzI Qd3 QGr Qe2 Qc7 QbA.
Import QPJ.
Import Q9M QiI QtC QrP Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW Qab QaK.
Import QER Qh0 Qf8 Qc6 Qzx Qqf QbE.
Import QtR Qcn Qara QNP Qdc.
Import QaE2 QdT.
Import Qaav Qabu QdN QN5 Qd6 Qah ProtectedGlobal.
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
Import Qk3 QFk Q86 Q2h Qr6 Qbz QmE QuB Qbh Qd9.
Import Qaak Q0A QeC Qeq QoP QH7.
Import QYv QzI Qh0 Qd3 QGr Qe2 Qc7 QbA.
Import QPJ.
Import Q9M QiI QtC QrP Qca QhD Qa7.
Import QAi Qpj QgC Qbg QaW Qab QaK.
Import Q6f.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Q7z.
Import Qaav Qabu QdN QN5 Qd6 Qah ProtectedGlobal.

Import QaiZ.
Import QciP QciQ QGJ QjJ.
Import QaQN Qb1l.
Import QbPr.
Import QciR QbD.
Theorem metered_child_startup_height input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand hp0 account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
child_access_rows s hp0 child account storage ->child_message_links s child msg ->w2n bs<=w2n(table_address account) ->w2n bs<=w2n(table_address storage) ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
has_word sys(strlit "target")operand ->gas_cell s msg 104=Word operand ->placed_stack s child ->
exists raised finish hp acc,(raised=true ->cell_nat s child 64<3000) /\lookup_handles finish bs pl rows n bo arr tx log builder msg fence first /\child_access_rows finish hp child acc storage /\child_message_links finish child msg /\active_message_tables finish bs pl rows n bo arr tx log builder msg fence first /\journal_child_exit raised s finish t (ValWord child) /\FLOOKUP(globals finish)journal_key=FLOOKUP(globals s)journal_key /\active_child finish child /\memaddrs finish=memaddrs s /\be finish=be s /\(raised=false ->(placed_stack finish child /\gas_cell finish child 16=gas_cell s child 16 /\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell finish rec 16=gas_cell s rec 16)) /\gas_cell finish msg 32=gas_cell s msg 32 /\dispatch_startup_fields s finish child msg /\(gas_cell finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run BoundTarget Operand Stack.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(journal_child_preparation_path s t (ValWord child)(proj1 M) Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit)].
{ exists false,s,hp0,account;split;[discriminate|];split;[exact Ix|];split;[exact Rows|split;[exact Links|]];split;[exact Group|split;[exact Skip|split;[reflexivity|split;[exact(proj1(proj2 Layout))|split;[reflexivity|split;[reflexivity|]]]]]].
intros _;split;[exact(conj Stack(conj eq_refl(fun _ C _ _=>conj C eq_refl)))|split;[reflexivity|split;[|right;reflexivity]]];destruct Inputs as(ptr & _ & _ & To & _ & Code & Flag & _);exact(conj Link(conj Flag(or_intror(eq_trans Code(eq_sym To))))). }

pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w).
{ intros f Choice;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Rd:child_access_rows depth hp0 child account storage)by(exact(child_rows_data s depth hp0 child account storage Mem ltac:(now rewrite(proj2 Md),(proj2 M))(Qbg.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit)) Rows)).
pose proof(child_message_links_frame s depth _ _ Mem Links)as Ld.
pose proof(lookup_handles_data s depth bs pl rows n bo arr tx log builder msg fence first Ix Eq ltac:(now rewrite(proj2 Md),(proj2 M))(Qbg.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit)))as Id.
pose proof(lookup_handles_data depth dispatch bs pl rows n bo arr tx log builder msg fence first Id (f_equal (@memory_globals _) Frame)(f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame))as Ie.
destruct(indexed_dispatch_guard_rows input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ie Ge Order Floor Ord hp0 account storage (child_access_rows_frame depth dispatch _ _ _ _ Frame Rd)(child_message_links_frame depth dispatch _ _ (f_equal (@memory _ _)Frame)Ld) LA LB Eval)as(gate & z & hp1 & Gate & Body & Same & G & Ig & Pair & WarmLinks).
assert(Edispatch:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(state_frame dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(Egate:FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child))by(rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ dispatch _ _ (proj1 Me) dispatch_keeps_ev Gate));exact Edispatch).
pose proof(reached_trans _ _ _ _ _ _ Child From)as Active.
destruct(indexed_delegation_guard_exit input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first hp1 account storage D Sys Active Gate U P Time Edispatch Cells (proj2 LinkE) Egate Rec G Ig Order Floor Pair WarmLinks LA LB Ord Body)as(Iz & top & acc & Rz & Lz).
assert(HandleG:message_warm_handle gate child msg).
{ exists(load_table(memory gate)child 168);split;[exact Egate|split;[apply load_cell_word|rewrite(proj1 WarmLinks);apply load_cell_word]]. }
pose proof(delegation_guard_tables input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Active Gate U P Time Edispatch Cells Rec (proj2 LinkE) G Order Floor (fun _=>HandleG) Body)as Gz.
assert(Fz:state_frame finish=state_frame z)by(now rewrite End,Same).
assert(J:FLOOKUP(globals finish)journal_key=FLOOKUP(globals depth)journal_key).
{ apply(empty_depth_keeps_journal depth finish child msg te _ Md Ev Rec Cells K Sized Te Zero PrepRun);destruct raised;reflexivity. }
pose proof(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun)as GEv.
assert(Fields:raised=false ->(placed_stack finish child /\gas_cell finish child 16=gas_cell s child 16 /\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell finish rec 16=gas_cell s rec 16)) /\gas_cell finish msg 32=gas_cell s msg 32 /\dispatch_startup_fields s finish child msg /\(gas_cell finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
{ intros ->;split.
2:{ assert(O:dispatch_order dispatch(child+n2w 112)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
split.
{ pose proof(system_dispatch_recipient input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval)as R32.
change(gas_cell(state_frame finish)msg 32=gas_cell s msg 32);rewrite End;change(gas_cell ended msg 32=gas_cell s msg 32);rewrite R32.
change(gas_cell(state_frame dispatch)msg 32=gas_cell s msg 32);rewrite Frame;unfold gas_cell;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem). }
destruct(system_dispatch_startup_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval)as(Lk & Transfer & Code).
assert(Oe:gas_cell dispatch msg 104=Word operand).
{ change(gas_cell(state_frame dispatch)msg 104=Word operand);rewrite Frame;change(gas_cell depth msg 104=Word operand);unfold gas_cell;rewrite Mem;exact Operand. }
pose proof(system_dispatch_startup_operand input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval BoundTarget Oe)as WordOr.
split.
2:{ change(gas_cell(state_frame finish)msg 168=Word(n2w 1) \/memory(state_frame finish)operand=memory s operand);rewrite End;destruct WordOr as[Flag|Held];[now left|right];change(memory ended operand=memory s operand);rewrite Held;change(memory(state_frame dispatch)operand=memory s operand);rewrite Frame;change(memory depth operand=memory s operand);now rewrite Mem. }
destruct InputsE as(ptr & _ & _ & To & _ & CodeAddr & Flag & _).
assert(Target:gas_cell dispatch msg 24=gas_cell s msg 24)by(change(gas_cell(state_frame dispatch)msg 24=gas_cell s msg 24);rewrite Frame;change(gas_cell depth msg 24=gas_cell s msg 24);unfold gas_cell;now rewrite Mem).
change(dispatch_startup_fields s (state_frame finish)child msg);rewrite End;change(dispatch_startup_fields s ended child msg).
split;[exact Lk|split;[exact(eq_trans Transfer Flag)|destruct Code as[Disabled|NoChange];[now left|right;congruence]]]. }
assert(Words:forall j,List.In j [8;16;232] ->gas_cell finish child j=gas_cell s child j).
{ intros j Member;assert(O:dispatch_order dispatch(child+n2w j)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_stack_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) Member O Eval)as Held.
change(gas_cell(state_frame finish)child j=gas_cell s child j);rewrite End;change(gas_cell ended child j=gas_cell s child j);rewrite Held.
change(gas_cell(state_frame dispatch)child j=gas_cell s child j);rewrite Frame;change(gas_cell depth child j=gas_cell s child j);unfold gas_cell;now rewrite Mem. }
split.
2:{ split;[exact(Words 16 ltac:(cbn;auto))|].
intros rec Cur Low Gap;split.
{ pose proof(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj2 depth_frame_keys) depth finish _ (proj1 Md) PrepRun)as GC;rewrite GC,Gl;exact Cur. }
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;apply frame_slot_offset;pose proof(w2n_lt child);lia).
assert(O:dispatch_order dispatch y)by(exact(opened_record_order_at_dispatch start s depth dispatch lower child rec y M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At Cur ltac:(lia))).
pose proof(system_dispatch_record_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) ltac:(lia) O Eval)as Held.
change(memory(state_frame finish)y=memory s y);rewrite End;change(memory ended y=memory s y);rewrite Held.
change(memory(state_frame dispatch)y=memory s y);rewrite Frame;exact(f_equal(fun m=>m y)Mem). }
destruct Stack as(base & h & cap & fp & sp & Ptr & Ht & Cap & Size & Limit & Low & Fits & Sp & Fp & Floor0 & Ordered & Upper).
assert(O:scratch_order(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(normal_depth_scratch_order depth finish rv _ (proj1 Md) O PrepRun)as(f & p & FpEnd & Sz & Both).
pose proof(full_globals_sound _ _ (@checked_keys_sound _ _) _ depth_keeps_frame_floor depth finish _ (proj1 Md) PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in FpEnd;injection FpEnd as <-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia]. }
exists raised,finish,top,acc;split.
{ intros Raised;subst raised.
assert(Orders:forall j,List.In j [64;192] ->dispatch_order dispatch(child+n2w j)%w).
{ intros j slot;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
destruct slot as[<-|[<-|[]]];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_gas_result input ctxt s0 k sys dispatch ended true val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord 168(or_introl eq_refl)) Orders Eval)
as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans (f_equal (@memory _ _) Frame)Mem)).
change(cell_nat dispatch child 64<3000)in Result;unfold cell_nat,gas_cell;rewrite <-In;exact Result. }
split;[exact(lookup_handles_data z finish bs pl rows n bo arr tx log builder msg fence first Iz (f_equal (@memory_globals _) Fz)(f_equal (@memaddrs _ _) Fz)(f_equal (@be _ _) Fz))|];split;[exact(child_access_rows_frame z finish _ _ _ _ Fz Rz)|split;[exact(child_message_links_frame z finish _ _ (f_equal (@memory _ _)Fz)Lz)|]];split;[change(active_message_tables(state_frame finish)bs pl rows n bo arr tx log builder msg fence first);now rewrite Fz|split;[exact Exit|split;[now rewrite J,Gl|split;[unfold active_child;now rewrite GEv|]]]].
pose proof(evaluate_invariants _ _ _ _ PrepRun)as(DomF & _ & ByteF & _);split;[now rewrite DomF,(proj2 Md),(proj2 M)|split;[rewrite ByteF;exact(Qbg.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit))|exact Fields]].
Qed.
End Qdjh.

Module Qdji.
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
Import Qqz QvA Qb5 QeQ QrM.
Open Scope N_scope.
Import Qfg Qpo QsZ Qaj QY QN QT QU Qc5 QbO QaF QaB.
Import QB3 Qqz Qbf Qec QeQ.
Import QcY QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL QZ.
Import QDN Qvd QsO Qev Qee QaU Qag Qac QbS.
Import QpP QoB.
Local Opaque evaluate.
Import Qck Qof QaS Qco Qau QeX Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcn Qbo QbH Qbt Qan Qa4.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU Qbm QgH QEs QcY Qab.
Import QFs.
Import QOB QcD Q1y Qjx Q3l QeY Quk Qbp Qcc Q8e QbC Qaq QaC QaI QkX Qd3 Qca.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QZ QnT Q4H.
Import asm.
Import panLang.
Import Qe2 QPi QKS.
Import Parameters.
Import Qly.
Import QtR Qnh Qo8 Qaa.
Import QBN QBO.
Import QIz Qbv Qqv QsR QbS QhN Qak Qav.
Import SourceSemantics Parameters.




Import QaaW.

Import QhP QhD QavT.
Import Qayd QMp Qh1.


Import Qqz QvA Qb5 QeQ QrM.
Import QpO Qc0.
Import Qa6 QbD QvV.
Import QvW.
Import QbM QzN QBl Qoc Qtz QJ QiW.
Import QaW ProtectedGlobal Qe6 QBe QAE QhV.
Import Qfd QfH Qku QjF.
Import Qdm QbA QQ QBM Qkc QbL.
Import QpP QoB.
Import Qak Qao.
Import QeS QrK Qof QbS Qck Qx8 QmT.
Import QoU QgH QEs QcY Qab.
Import QFs.
Import QhG QGR Q2e Qh8 Qay Qbc QaM Qbq.
Import QnT Q4H.
Import Qe2 QPi QKS.
Import Qly.
Import QtR Qnh Qo8.
Import QBN QBO.
Import Q6K.
Import Qpg.
Import QCH QmH.
Import Qvn QF4 QGk Qn4.
Import QPj QaFs Q4T Qanf QagD.
Import QG6 Q3S Qj8 QN5 QaHK Qax.
Import QabQ Qjw Qp8 Qm2.
Import Qai QbN Q9F Qd6 QcX Qcc.
Import Qa8b Qca QaG Qs6 QH7.
Import QaP Qco QaA Qem QaL QRH Qv5 QKw QasT Qam3 QgC Qb7 Qaa.
Import Qad Qbs Qae Qul Qaw Qbg Qu0 Qbm QaK.
Import QeC QaI QRT Qaq Qyr Qeq QZ Qg8 QgN.
Import Qqw Qcu QdT Qjo Qkq.
Theorem initialized_empty_preparation_stack input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\startup_stack s child rec /\gas_cell s child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:frame_arena op)by(exists fp,sp;auto 7).
destruct(open_returns_record op z ret (path_code _ _ (proj1 M) _ _ Open) A Run)as(c & Ret & Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "evm_empty") D Open ltac:(cbn;auto))as Em.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(returned_frame_open_length op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Run)as Len.
pose proof(open_preserves_arenas op z _ Mo Arena Run Logic.I)as Az.
destruct(opened_placed_stack op z parent (n2w 0) msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Len Run Az)
as(ch & rec & Ret' & Ac & C & Low & Gap & Stack & Height);rewrite Ret in Ret';injection Ret' as <-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|change(gas_cell(state_frame s)c 16=panSem.Word(n2w 0));now rewrite End].
change(startup_stack(state_frame s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(empty_word z);unfold empty_word in *;rewrite <-(f_equal (@globals _ _) End:globals s=globals z);exact Es.
Qed.
End Qdji.

Module Qdjj.
Import QRH.
Import Qxk.
Import Qaw.
Import Qc7 QaS Qbz.
Import Qvy Qcd.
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
Import QqO QqB Qr4 Qb6 Qdh.
Import QY3 QYK Qfy QsV.
Import QZx Qad5 Qb2 QdY QcV Qc4 Qb1.
Import QeC Qeq QoP Qk3.

Import QPJ QGr Qh0 Qa7 QER Q2K.
Import QiI.
Import QaS.
Import Q9N Qmz QaiK QRT Qco Qjn Q2g QfC QUw QaD.
Import QbA Qfd Qaq Qlu QfH Qca QbL Qe6 Qbk Qah QaK.
Import QdN Qa6.
Lemma exception_stack_height {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
gas_cell t ev 16=gas_cell s ev 16.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i [8;16;232] ->active_cell t ev rec (ev+n2w i)%w (gas_cell s ev i)).
{ intros i In;apply(mapped_handler_cell s t ev rec err rv _ _ M Empty (conj Ev(conj Cur eq_refl)) Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep 16 ltac:(cbn;auto)))).
Qed.
End Qdjj.
