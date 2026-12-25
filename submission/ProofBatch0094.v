From Candidate Require Import ProofBatch0083 ProofBatch0093 ProofBatch0089 ProofBatch0000 ProofBatch0034 ProofBatch0075 ProofBatch0001 ProofBatch0053 ProofBatch0021 ProofBatch0038 ProofBatch0004 ProofBatch0007 ProofBatch0056 ProofBatch0064 ProofBatch0088 ProofBatch0006 ProofBatch0065 ProofBatch0035 ProofBatch0081 ProofBatch0057 ProofBatch0054 ProofBatch0044 ProofBatch0084 ProofBatch0002 ProofBatch0013 ProofBatch0092 ProofBatch0080 ProofBatch0014 ProofBatch0069 ProofBatch0066 ProofBatch0063 ProofBatch0027 ProofBatch0039 ProofBatch0051 ProofBatch0040 ProofBatch0036 ProofBatch0010 ProofBatch0011 ProofBatch0055 ProofBatch0052 ProofBatch0029 ProofBatch0003 ProofBatch0085 ProofBatch0012 ProofBatch0030 ProofBatch0078 ProofBatch0041 ProofBatch0059 ProofBatch0058 ProofBatch0062 ProofBatch0082 ProofBatch0071 ProofBatch0024 ProofBatch0023 ProofBatch0091 ProofBatch0073 ProofBatch0045 ProofBatch0070 ProofBatch0072 ProofBatch0067 ProofBatch0076 ProofBatch0022 ProofBatch0031 ProofBatch0025 ProofBatch0077 ProofBatch0043 ProofBatch0060 ProofBatch0048 ProofBatch0049 ProofBatch0028 ProofBatch0042 ProofBatch0050 ProofBatch0037 ProofBatch0068 ProofBatch0087.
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
From Galette.HOL.src.coretypes Require option.

Module Qz2180.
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
Import Qz1c5b Qz217f Qz2124 Qz1f10 Qz3 Qz1 Qz44f Qz184e Qz23 Qzd52 Qz1c50 Qz18 Qz186f Qz185f Qz185e Qz1c4f Qz2ac Qz5d5 Qz81 Qze3 Qze99 Qze97 Qz12ad Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem account_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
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
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2180.

Module Qz2181.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1efd Qz2180 Qz1c32 Qzd4 Qz3 Qz1c1f Qz44f Qz184e Qz23 Qz1305 Qzd52 Qz12bc Qz473 Qz1b51 Qzf21 Qzf26 Qz1300 Qz18 Qzdf7 Qz1374 Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qze3 Qz5 Qz1cf9 Qz1cf8 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_rows input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo rows0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys body h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2181.

Module Qz2182.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz1f0e Qz2181 Qz1c32 Qzd4 Qz3 Qz44f Qz184e Qz1a9 Qz23 Qzd52 Qz12bc Qz1b51 Qzf21 Qz18 Qzdf7 Qz1374 Qz12fe Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Theorem selfbalance_dispatch_rows input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let body:=function_body guestFn_op_selfbalance in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2182.

Module Qz2183.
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
Import Qz20b0 Qz20fa Qz20c4 Qz20f8 Qz217d Qz2182 Qz1f39 Qz8b7 Qz3 Qz44f Qz1a9 Qz8b1 Qz1aac Qzd52 Qz133e Qz18 Qz1da Qz2c Qz5d5 Qz81 Qze3 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem self_storage_layout_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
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
End Qz2183.

Module Qz2184.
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
Import Qz8c3 Qzd65 Qz184c Qz185b Qz184f Qz2b5 Qz1 Qz1569 Qz1386 Qz184e Qzd52 Qz1ba Qz127e Qz18 Qz1c4d Qz36e Qz1829 Qz5 Qz670 Qzc08 Qz6a5 Qz8c5.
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
End Qz2184.

Module Qz2185.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qz4f5 Qz1c6 Qz2184 Qz1cfe Qz1c32 Qz1c46 Qz3 Qz1 Qz150 Qz16a Qz184e Qze50 Qzcdf Qzd52 Qz127e Qz18 Qz3b5 Qz67 Qz2ac Qzef Qz55 Qzdee Qzcde Qz5 Qz8f2 Qz173 Qz4f.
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
End Qz2185.

Module Qz2186.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz2185 Qz2180 Qz1c32 Qz8b7 Qz3 Qz1 Qz1d00 Qz1d01 Qz44f Qz184e Qz23 Qzd52 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_rows input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Visit)as At.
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
(Qze3.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) Sponge Before After target Kp Kb Kaddr
(rows_frame_step ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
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
End Qz2186.

Module Qz2187.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz2186 Qz1f01 Qz3 Qz1 Qz44f Qz184e Qz4a Qzd52 Qzdf7 Qz1374 Qz5d5 Qze93 Qz81 Qz8b8 Qz5 Qz1e Qz8f2 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.
Theorem size_read_rows input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2187.

Module Qz2188.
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
Import Qz18d Qz1c6 Qz1cfc Qz1c32 Qz1f00 Qz1f17 Qz8b7 Qzd4 Qz3 Qz1 Qzf11 Qz184e Qzd7b Qz4a Qzde Qz8b1 Qzd52 Qz18 Qz1374 Qz2c Qz3d2 Qz54 Qz6f5 Qz679 Qz1cfb Qz5 Qzc08 Qz149 Qzd3 Qz159 Qzebc Qz4f.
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

Lemma bal_warm_rows {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c ck floor kbuf address lo items:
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
End Qz2188.

Module Qz2189.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz1eff Qz1f02 Qz2180 Qz1cfe Qz1c32 Qz2188 Qz1f00 Qz8b7 Qze68 Qz3 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz184e Qz4a Qzc14 Qz23 Qz1305 Qzd52 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qzdf7 Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz81 Qz129a Qze3 Qz5 Qz1cf9 Qz1e Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_rows input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(WarmSite:reached Qz1e.entry_call start bal_warm u4).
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
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(get_account_rows input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qze3.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) Sponge Before After _ Kp Kb Kaddr RowsE). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(rows_stack_step T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf Before After
(rows_frame_step z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl (proj2 HZ))).
Qed.
End Qz2189.

Module Qz218a.
Import Qz2187 Qz1d05 Qz8f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz2189 Qz1f02 Qz1f0e Qz20ba Qz1c32 Qz3 Qz44f Qz184e Qz1a9 Qz23 Qzd52 Qz1b51 Qzf21 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qze3 Qz5 Qz1c5c Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.

Theorem account_dispatch_rows input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz218a.

Module Qz218b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz4f5 Qz1a8 Qz1cfc Qz1f1a Qz1f0d Qz1f0c Qz1c13 Qz1efe Qz1cfd Qz8b7 Qz1af7 Qzd4 Qz3 Qz1 Qz1c1f Qz4a Qzde Qz8b1 Qz127b Qz473 Qz1b51 Qzf6c Qz1b27 Qz1984 Qz18 Qzf72 Qz1374 Qz1c67 Qz701 Qz12fe Qz2ac Qz18e Qz4c6 Qz185 Qz1011 Qz81 Qz54 Qz55 Qz491 Qz5 Qzc08 Qz12c1 Qz4b5 Qz173.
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
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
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
End Qz218b.

Module Qz218c.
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
Import Qze6b Qz1f1a Qz218b Qz1f0a Qz1f0d Qz1f0c Qz1c13 Qz1f38 Qz1cfd Qz20f7 Qz8b7 Qze68 Qzd4 Qz3 Qz1 Qz4a Qzde Qz8b1 Qz473 Qz477 Qz18 Qzdf2 Qze6a Qz701 Qz1c4d Qze93 Qz81 Qz54 Qz55 Qz5 Qz670 Qzc08 Qz1577 Qz6a5 Qzf83 Qz159 Qzc06 Qzebc Qz4f.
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
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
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
End Qz218c.

Module Qz218d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz18d Qz1c6 Qz1cfc Qz1f0a Qz1f0d Qz1c13 Qz1f00 Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qzde Qz18 Qzdf2 Qz1374 Qz3d2 Qz54 Qz6f5 Qz679 Qz1cfb Qz5 Qzc08 Qz6a5 Qz149 Qzd3 Qz159 Qzebc Qze0c Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.
Theorem warm_address_prefix {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first ws item kb hp r addr ret:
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

(* warm_after_charge keeps the linked code cache. *)
Theorem warm_charge_prefix {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first ws item kb hp r addr c ret:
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

(* The BALANCE-family warm call keeps the linked code cache. *)
Lemma local_warm_prefix {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c ck ws item kb:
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
End Qz218d.

Module Qz218e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz4f5 Qz1a8 Qz1cfc Qz1f1a Qz1f0d Qz1f0c Qz1c13 Qz1efe Qz1cfd Qz8b7 Qz1af7 Qzd4 Qz3 Qz1 Qz1c1f Qz4a Qzde Qz8b1 Qz127b Qz473 Qz1b51 Qzf6c Qz1b27 Qz1984 Qz18 Qzf72 Qz1374 Qz1c67 Qz701 Qz12fe Qz2ac Qz18e Qz4c6 Qz185 Qz1011 Qz81 Qz54 Qz55 Qz491 Qz5 Qzc08 Qz12c1 Qz4b5 Qz173.
Import Qz218c.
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
End Qz218e.

Module Qz218f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz18d Qz1c6 Qz1cfc Qz1f0a Qz1f0d Qz1c13 Qz1f00 Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qz4a Qzde Qz18 Qzdf2 Qz1374 Qz3d2 Qz54 Qz6f5 Qz679 Qz1cfb Qz5 Qzc08 Qz6a5 Qz149 Qzd3 Qz159 Qzebc Qze0c Qz4f.
Import Qz218c.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import alignment.
Theorem warm_address_placed {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first ws item kb hp r addr ret:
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

(* warm_after_charge keeps the linked code cache. *)
Theorem warm_charge_placed {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first ws item kb hp r addr c ret:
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

(* The BALANCE-family warm call keeps the linked code cache. *)
Lemma local_warm_placed {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c ck ws item kb:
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
End Qz218f.

Module Qz2190.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz1efd Qz1f02 Qz1f0b Qz218d Qz218b Qz1f0d Qz1f0c Qz1c13 Qz1f01 Qz1f00 Qz8b7 Qze68 Qz3 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz4a Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qzdf7 Qz1374 Qze6a Qz2ac Qz5d5 Qze93 Qz81 Qz11c8 Qz129a Qz54 Qz55 Qze3 Qz5 Qz1cf9 Qz1e Qz63 Qz4f.
Import Qz218c.
Import Qz218e Qz218f Qz217b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_placed input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(WarmSite:reached Qz1e.entry_call start bal_warm u4).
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
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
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
End Qz2190.

Module Qz2191.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz8c3 Qzd65 Qz4f5 Qz1c6 Qz1f0a Qz1c09 Qz1f0d Qz1f0c Qz1c13 Qzd4 Qz3 Qz1 Qz150 Qz16a Qze50 Qzcdf Qz127e Qz1321 Qz18 Qz3b5 Qzdf7 Qzdf2 Qz9d Qz67 Qz2ac Qzef Qz54 Qz55 Qzdee Qzcde Qz5 Qz670 Qzc08 Qz8f2 Qz6a5 Qz159 Qz173 Qz8c5 Qzebc Qz4f.
Import Qz218c.
Import Qz20f7 Qz1f1a.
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
- exact(Qz1f1a.cache_code_key_frame x y ws item kb bs pl rows n bo arr tx log builder msg fence first C Order G D B W).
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
End Qz2191.

Module Qz2192.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz1f0b Qz1f1a Qz1f0d Qz1c13 Qz8b7 Qz3 Qz1 Qz1d00 Qz1d01 Qz44f Qz23 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz129a Qzf19 Qz54 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Import Qz218c.
Import Qz2191 Qz217b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_placed input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->placed_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
placed_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr High Fit Run.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Visit)as At.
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
{ eapply Qze3.reached_trans;[exact Visit|rewrite Sh;exact In]. }
assert(CacheZ:placed_prefix z ws row kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(placed_frame_eq ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Cen.
split.
- exact(get_account_placement input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia) Work Sponge target Kp Kb Kaddr (proj2 Cen)(proj1 Cen)).
- exact(get_account_cache input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia) Work Sponge target Kp Kb Kaddr (proj2 Cen)). }
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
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
End Qz2192.

Module Qz2193.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz218c Qz2190 Qz2192 Qz217d Qz20ba Qz3 Qz1c1f Qz1d05 Qz44f Qz1a9 Qz4a Qz23 Qz1305 Qz1b51 Qzf21 Qzf26 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qze3 Qz5 Qz1c5c Qz1e Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem balance_dispatch_placed input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz2193.

Module Qz2194.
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
Import Qz218a Qz2193 Qz20b0 Qz20fa Qz20f8 Qz1f39 Qz8b7 Qz3 Qz44f Qz1a9 Qz8b1 Qz1aac Qzd52 Qz133e Qz18 Qz1da Qz2c Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem account_storage_layout_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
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
End Qz2194.

Module Qz2195.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz4f5 Qz1cfc Qz218b Qz1f0d Qz1c13 Qz1f03 Qz1efe Qz8b7 Qzd4 Qz1 Qz127b Qz473 Qz18 Qz81 Qz54 Qz5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem cache_copy_bindings {F}(h t:state 64 F) q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b ws item kb:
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
End Qz2195.

Module Qz2196.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f02 Qz218d Qz2195 Qz1f0d Qz1f0c Qz1c13 Qz1f04 Qz1bf8 Qz1bf7 Qz1f00 Qz12d2 Qz8b7 Qze68 Qzd4 Qz1 Qz450 Qzfb0 Qzc14 Qz127b Qz23 Qz1305 Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz679 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem cache_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(WarmSite:reached Qz1e.entry_call start copy_warm u4).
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
End Qz2196.

Module Qz2197.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz1ef9 Qz1f0c Qz1c13 Qz17c Qzf98 Qz127b Qz1abc Qz18 Qz1374 Qz1b1e Qz81 Qz5 Qzdde Qz1e Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Lemma cache_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ws item kb:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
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
End Qz2197.

Module Qz2198.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz1f0b Qz1f1a Qz1f0d Qz1c13 Qz8b7 Qz3 Qz1 Qz1d00 Qz1d01 Qz44f Qz23 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz129a Qzf19 Qz54 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_cache input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->cache_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
cache_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr High Fit Run.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Visit)as At.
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
{ eapply Qze3.reached_trans;[exact Visit|rewrite Sh;exact In]. }
pose proof(get_account_cache input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia) Work Sponge target Kp Kb Kaddr
(cache_frame_eq ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix))as CacheZ.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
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
End Qz2198.

Module Qz2199.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz2196 Qz2197 Qz2198 Qz1f0d Qz1c13 Qz1f04 Qz1f05 Qz20bb Qz1f01 Qz1bf8 Qz1bf7 Qz8b7 Qz3 Qz1 Qze05 Qzf98 Qz44f Qzfb0 Qz4a Qz127b Qz23 Qz1abc Qz473 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qz679 Qze3 Qz5 Qz1cc1 Qz1e Qz12c1 Qz173 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem cache_copy_lookup input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(Hit:reached Qz1e.entry_call start copy_extend x).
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
assert(Inside:reached Qz1e.entry_call start expand_body dx).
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
End Qz2199.

Module Qz219a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f02 Qz1f1a Qz1f0c Qz1c13 Qz1f04 Qz1f07 Qz165e Qz1b20 Qze68 Qz3 Qz1b25 Qz1f06 Qz127b Qz473 Qz477 Qz1303 Qz18 Qz1374 Qze6a Qz2ac Qze93 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz5 Qz1cf9 Qz12c1 Qz173.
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
Qz81.entry_call x(strlit "buffer_read")args p ls rt ->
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
End Qz219a.

Module Qz219b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1ef9 Qz1f0d Qz1f0c Qz1c13 Qz20c8 Qzd4 Qz3 Qz17c Qz1 Qz1c1f Qz138d Qz2ee Qz44f Qz1a9 Qzde Qz23 Qz1305 Qz12bc Qz473 Qz1b51 Qzf21 Qzf26 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qz10 Qze93 Qz81 Qz54 Qz55 Qz1576 Qz165f Qze3 Qz138e Qz5 Qz1c5c Qz1e Qzc Qz4f.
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
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz219b.

Module Qz219c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz4f5 Qz1cfc Qz218b Qz1f0d Qz1c13 Qz1f03 Qz1efe Qz8b7 Qzd4 Qz1 Qz127b Qz473 Qz18 Qz81 Qz54 Qz5.
Import Qz218c.
Import Qz218e Qz218f Qz2192 Qz217d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem placed_copy_bindings {F}(h t:state 64 F) q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b ws item kb:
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
End Qz219c.

Module Qz219d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f02 Qz218d Qz2195 Qz1f0d Qz1f0c Qz1c13 Qz1f04 Qz1bf8 Qz1bf7 Qz1f00 Qz12d2 Qz8b7 Qze68 Qzd4 Qz1 Qz450 Qzfb0 Qzc14 Qz127b Qz23 Qz1305 Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz679 Qze3 Qz5 Qz1e Qz63.
Import Qz218c.
Import Qz218e Qz218f Qz2192 Qz217d Qz219c.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem placed_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(WarmSite:reached Qz1e.entry_call start copy_warm u4).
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
End Qz219d.

Module Qz219e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz1ef9 Qz1f0c Qz1c13 Qz17c Qzf98 Qz127b Qz1abc Qz18 Qz1374 Qz1b1e Qz81 Qz5 Qzdde Qz1e Qz63 Qz4f.
Import Qz218c.
Import Qz218e Qz218f Qz2192 Qz217d Qz219c Qz219d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Import Qz20f7 Qz8b7 Qzc08.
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
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
placed_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->placed_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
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
End Qz219e.

Module Qz219f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz2196 Qz2197 Qz2198 Qz1f0d Qz1c13 Qz1f04 Qz1f05 Qz20bb Qz1f01 Qz1bf8 Qz1bf7 Qz8b7 Qz3 Qz1 Qze05 Qzf98 Qz44f Qzfb0 Qz4a Qz127b Qz23 Qz1abc Qz473 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qz679 Qze3 Qz5 Qz1cc1 Qz1e Qz12c1 Qz173 Qz63 Qz4f.
Import Qz218c.
Import Qz218e Qz218f Qz2192 Qz217d Qz219c Qz219d Qz219e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem placed_copy_lookup input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(Hit:reached Qz1e.entry_call start copy_extend x).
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
assert(Inside:reached Qz1e.entry_call start expand_body dx).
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
End Qz219f.

Module Qz21a0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f02 Qz1f1a Qz1f0c Qz1c13 Qz1f04 Qz1f07 Qz165e Qz1b20 Qze68 Qz3 Qz1b25 Qz1f06 Qz127b Qz473 Qz477 Qz1303 Qz18 Qz1374 Qze6a Qz2ac Qze93 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz5 Qz1cf9 Qz12c1 Qz173.
Import Qz218c.
Import Qz218e Qz218f Qz2192 Qz217d Qz219c Qz219d Qz219e Qz219f.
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
Qz81.entry_call x(strlit "buffer_read")args p ls rt ->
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
End Qz21a0.

Module Qz21a1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cfc Qz2199 Qz219a Qz1f0d Qz219b Qz1c13 Qz20c0 Qz20c1 Qz1f07 Qz20c8 Qz3 Qz17c Qz1c1f Qz138d Qz44f Qz1a9 Qz8b1 Qz127b Qz23 Qz1305 Qz473 Qz1b51 Qzf21 Qzf26 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qze93 Qz31e Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz138e Qz5 Qz1e Qz12c1.
Import Qz218c.
Import Qz218e Qz218f Qz2192 Qz217d Qz219c Qz219d Qz219e Qz219f Qz21a0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem placed_extcopy_body input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz21a1.

Module Qz21a2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f02 Qz1f04 Qz1f03 Qz1bf8 Qz1bf7 Qz1cfe Qz1c32 Qz2188 Qz1f00 Qz12d2 Qz8b7 Qze68 Qzd4 Qz1 Qz450 Qz184e Qzfb0 Qzc14 Qz127b Qz23 Qz1305 Qzd52 Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qz1374 Qze6a Qz2ac Qz5d5 Qz81 Qz54 Qz55 Qz679 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem copy_charge_rows input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(WarmSite:reached Qz1e.entry_call start copy_warm u4).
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
End Qz21a2.

Module Qz21a3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz1c32 Qz17c Qzf98 Qzf9a Qz184e Qz127b Qz1abc Qzd52 Qz18 Qz1374 Qz1b1e Qz81 Qz1701 Qz5 Qzdde Qz1e Qz159 Qz63.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Example expand_counter_frame:List.Forall expand_keeps_global rollback_counter_keys.
Proof. repeat (apply Forall_cons;[unfold expand_keeps_global;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma copy_expand_rows {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv floor kbuf address lo items:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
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
End Qz21a3.

Module Qz21a4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cfc Qz1f04 Qz21a2 Qz1f05 Qz21a3 Qz20bb Qz2186 Qz1f01 Qz1bf8 Qz1bf7 Qz1c32 Qz8b7 Qz3 Qz1 Qze05 Qzf98 Qz44f Qz184e Qzfb0 Qz4a Qz127b Qz23 Qz1abc Qzd52 Qz473 Qz18 Qzdf7 Qz1374 Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qz679 Qze3 Qz5 Qz1cc1 Qz1e Qz12c1 Qz8f2 Qz173 Qz63 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem copy_lookup_rows input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(Hit:reached Qz1e.entry_call start copy_extend x).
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
assert(Inside:reached Qz1e.entry_call start expand_body dx).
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
End Qz21a4.

Module Qz21a5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz1f02 Qz1f04 Qz1f07 Qz1cfe Qz1c32 Qz165e Qz1b20 Qze68 Qz3 Qz1b25 Qz1f06 Qz184e Qz127b Qzd52 Qz473 Qz477 Qz1303 Qz18 Qz1374 Qze6a Qz2ac Qze93 Qz31e Qz81 Qz479 Qz55 Qz6f5 Qz5 Qz1cf9 Qz12c1 Qz173.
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
Qz81.entry_call x(strlit "buffer_read")args p ls rt ->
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
End Qz21a5.

Module Qz21a6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cfc Qz21a4 Qz20c0 Qz20c1 Qz1f07 Qz21a5 Qz1f0e Qz1c32 Qz3 Qz1c1f Qz44f Qz184e Qz1a9 Qz8b1 Qz127b Qz23 Qz1305 Qzd52 Qz473 Qz1b51 Qzf21 Qzf26 Qz18 Qzdf7 Qz1374 Qz2c Qz12fe Qz2ac Qz5d5 Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz1e Qz12c1 Qz8f2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.


Theorem extcopy_body_rows input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached Qz1e.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz21a6.

Module Qz21a7.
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
Import Qz218a Qz2193 Qz20b0 Qz20fa Qz20f8 Qz1f39 Qz8b7 Qz3 Qz44f Qz1a9 Qz8b1 Qz1aac Qzd52 Qz133e Qz18 Qz1da Qz2c Qz5d5 Qz81 Qze3 Qz5 Qz1e Qz8f2.
Import Qz21a1 Qz21a6.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem extcopy_storage_layout_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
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
End Qz21a7.

Module Qz21a8.
Import Qze2e.
Import Qz8e9 Qz927.
Import Qz20fa Qz2092.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz1ef9 Qz1c09 Qz20c9 Qz20b0 Qz2064 Qz20c8 Qz20d5 Qz8b7 Qz3 Qzf3d Qz46d Qz17c Qz46e Qz1 Qz138d Qz1a9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz472 Qzf46 Qz1321 Qzf Qz18 Qzf42 Qz1da Qz2e5 Qz2ac Qz40 Qz15af Qze93 Qze1 Qz81 Qz11c8 Qz54 Qz1742 Qz173a Qze3 Qz138e Qz5 Qz670 Qz1e Qz159 Qzc0d.
Import Qz20fd Qz20fc Qz20af.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import BBCopy Qz20b0 Qz20fe Qz20f8 Qz182c Qz1822 Qz1f2e Qz8b7 Qz3 Qz44f Qz1684 Qz1a9 Qz8b1 Qzd52 Qz133e Qz18 Qz1da Qz5d5 Qz15af Qz81 Qze3 Qz5 Qz1e Qz8f2 Qz1631.
Import Qz2104 Qz1f39 Qz1466 Qz12bc Qz1300 Qz138e Qz138d Qz1c5b.
Import Qz2167 Qz2168 Qz2169 Qz20f7 Qz1f0d Qz1c32 Qz189e.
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

Import Qz216f Qz129f Qz2173 Qz2179 Qz20f9 Qz2090 Qz20c4 Qz1682 Qz208f Qzd2a.
Import Qz1739 Qz217a Qz2183 Qz2194 Qz21a7 Qz20d0.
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

(* The companion advances from the same pre-state as the layout. Neither
   preservation proof requires the other one's post-state. *)
(* Retain the layout at earlier continuing iterations. A writer can then
   reason about the first loss of a separate invariant without assuming
   that the layout survives that writer. *)
Inductive layout_trace {F}(head:state 64 F)(C:state 64 F->Prop):state 64 F ->Prop:=
| layout_initial:layout_trace head C (initial_frames head)
| layout_next x y:layout_trace head C x ->Qzf46.driver_prefix head x ->
enters_loop frame_guard x=true ->C x ->evaluate(frame_iteration,dec_clock x)=(None,y) ->
layout_trace head C y.

Definition layout_past {F}(head:state 64 F)(C:state 64 F->Prop)(a b:state 64 F):=
exists pre,layout_trace head C pre /\enters_loop frame_guard pre=true /\
state_frame a=state_frame(dec_clock pre) /\clock b<clock pre.







Import Qz20f9 Qz1f31.
End Qz21a8.

Module Qz21a9.
Import asm.
Import Qz6f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz1ef9 Qz1c09 Qz20c9 Qz20b0 Qz2064 Qz20c8 Qz20d5 Qz8b7 Qz3 Qzf3d Qz46d Qz17c Qz46e Qz1 Qz138d Qz1a9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz472 Qzf46 Qz1321 Qzf Qz18 Qzf42 Qz1da Qz2e5 Qz2ac Qz40 Qz15af Qze93 Qze1 Qz81 Qz11c8 Qz54 Qz1742 Qz173a Qze3 Qz138e Qz5 Qz670 Qz1e Qz159 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz205e Qz1afe Qz20f7 Qz1f39 Qz1c13 Qz1c32 Qz1682 Qzd52 Qz189e Qz1594.

Import Qz5 Qz1 Qzde Qz18 Qz81 Qz4a Qz8b1 Qz378 Qz17a Qz48c Qzf0c Qz133e Qz1305 Qz127b Qz2b5 Qz2b4 Qz1314 Qz2c8 Qz17b Qz1f43 Qz182c Qz1596 Qz1576 Qz107e Qz8b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qzddd Qzdde Qz487 Qz1ba Qz4f.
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
Import Qz148 Qz48a Qz2b2 Qzf0 Qz492 Qz494 Qz489 Qz477 Qz17c Qz3e4 Qz2dd Qz8b1.
Import Qz1f42 Qz131b Qz1b6b Qz134d Qzd4.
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



Import Qz204f Qzf2 Qz325 Qz21a8.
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
End Qz21a9.

Module Qz21aa.
Import Qzd4.
Import asm.
Import Qz6f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz1ef9 Qz1c09 Qz20c9 Qz20b0 Qz2064 Qz20c8 Qz20d5 Qz8b7 Qz3 Qzf3d Qz46d Qz17c Qz46e Qz1 Qz138d Qz1a9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz472 Qzf46 Qz1321 Qzf Qz18 Qzf42 Qz1da Qz2e5 Qz2ac Qz40 Qz15af Qze93 Qze1 Qz81 Qz11c8 Qz54 Qz1742 Qz173a Qze3 Qz138e Qz5 Qz670 Qz1e Qz159 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz205e Qz1afe Qz20f7 Qz1f39 Qz1c13 Qz1c32 Qz1682 Qzd52 Qz189e Qz1594.

Import Qz5 Qz1 Qzde Qz18 Qz81 Qz4a Qz8b1 Qz378 Qz17a Qz48c Qzf0c Qz133e Qz1305 Qz127b Qz2b5 Qz2b4 Qz1314 Qz2c8 Qz17b Qz1f43 Qz182c Qz1596 Qz1576 Qz107e Qz8b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qzddd Qzdde Qz487 Qz1ba Qz4f.
Import Qz200f Qz184e Qz1377 Qz21a9 Qzc08 Qze97.
Import Qzed2 Qze96 Qz1c09 Qzc0d Qz1f4a Qz1f31 Qz1f47 Qz1981.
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
End Qz21aa.

Module Qz21ab.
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
Import Qz5 Qz1f41 Qz1efa Qz1684 Qz184e Qz1466 Qzc08 Qzed2 Qz156b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz21aa Qz20b8 Qz20fc Qz1f39 Qz1c09 Qz1c13 Qz20af Qz1f47 Qzd4 Qz8b1 Qzed2 Qze96 Qz670.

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
End Qz21ab.

Module Qz21ac.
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
Import Qz5 Qz1f41 Qz1efa Qz1684 Qz184e Qz1466 Qzc08 Qzed2 Qz156b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1f50 Qz20b8 Qz20b7 Qz20b2 Qz20b3 Qz20b5 Qz205d Qz21ab Qz21aa Qz8b1 Qz8b7 Qz3d1 Qz200f.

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
End Qz21ac.

Module Qz21ad.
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
Import Qz5 Qz1f41 Qz1efa Qz1684 Qz184e Qz1466 Qzc08 Qzed2 Qz156b.
Import Qz1f4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1f4f Qz21ac Qz20af Qz21aa Qz8b1 Qz8b7 Qz1981 Qz15af Qz200f Qz1f4a Qzd4 Qz1f47.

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
End Qz21ad.

Module Qz21ae.
Import Qz54 Qz1 Qz1b0.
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
Import Qz5 Qz1f41 Qz1efa Qz1684 Qz184e Qz1466 Qzc08 Qzed2 Qz156b.
Import Qz1f4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1f4f Qz21ac Qz20af Qz21aa Qz8b1 Qz8b7 Qz1981 Qz15af Qz200f Qz1f4a Qzd4 Qz1f47.

Import Qz21ad Qz20b3 Qz205d Qz1c09 Qz21ab Qz1377 Qz55 Qzf46 Qz2e5 Qz1b4 Qz1b3 Qz1da Qz2064 Qzf.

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
exists x y,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\C x /\Good(dec_clock x) /\~Good y.

Import Qz21a8.


End Head.
End Qz21ae.

Module Qz21af.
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
Import Qz21ae Qz21ac Qz21ab Qz21ad Qz21a8 Qz1b3 Qz1b4 Qzf46 Qzf Qz2e5 Qz5.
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
End Qz21af.

Module Qz21b0.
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
Import Qz21ae Qz21ac Qz21ab Qz21ad Qz21af Qz2084 Qz1f39 Qz21a8 Qz8b7 Qzd4 Qz1f4a Qz1b3 Qz8b1 Qzf46 Qz2e5 Qz54 Qz5.
Open Scope N_scope.
Local Opaque guest_table evaluate.



Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma trace_through head (C:S->Prop) pre x:
layout_trace head C pre ->Qzf46.driver_prefix head x ->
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




(* If no packet segment was moved into the heap, separation holds
   vacuously. Only a one-slot log vector can then violate the invariant. *)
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
End Qz21b0.

Module Qz21b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21b0 Qz123d Qzd4 Qz3 Qz17c Qz1955 Qz1954 Qz3e4 Qz172e Qz4a Qzde Qz8b1 Qz18 Qz136c Qz2ac Qze1 Qz81 Qz1981 Qz5 Qz1e Qz710.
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
mapped start ->reached Qz1e.entry_call start emitter en ->frame_record ev ->active_child en ev ->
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
End Qz21b1.

Module Qz21b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1372 Qz21b0 Qz21b1 Qzd4 Qz3 Qz17c Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz172e Qz2c2 Qzde Qz1376 Qz8c Qz8b1 Qz197b Qz3de Qz473 Qz477 Qz18 Qz197a Qz136c Qz2ac Qz616 Qz1973 Qz1be9 Qz3dc Qz197f Qz4ac Qz1894 Qze5f Qze1 Qz81 Qz479 Qz54 Qz55 Qz60c Qze3 Qz5 Qz1e Qz18a1 Qz18ac Qz3db Qze63 Qz159 Qz173.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem initialized_prologue_dispatch_observed_lh input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached Qz1e.entry_call (set_clock k initial) prologue_dispatch mid ->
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
assert(Enter:Qz81.entry_call s(strlit "run_precompile")args precompile_dispatch ls rt)by(exists vs;auto).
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
reached Qz1e.entry_call (set_clock k initial) prologue en ->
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
assert(Actual:reached Qz1e.entry_call(set_clock k initial)prologue_dispatch mid).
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
mapped start ->reached Qz1e.entry_call start(function_body guestFn_frame_start)s ->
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
End Qz21b2.

Module Qz21b3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qz21b1 Qzd4 Qz3 Qz17c Qz1218 Qz172e Qz4a Qzde Qz1376 Qz8b1 Qz1971 Qz197b Qz473 Qz18 Qz197a Qze89 Qz136c Qz616 Qz18bd Qz195e Qz3dc Qz197f Qze1 Qz31e Qz81 Qz1b5b Qze3 Qz1e Qz8b3.
Open Scope N_scope.
Local Opaque evaluate.

Local Example writer_bodies:bodyof(strlit "run_precompile")=precompile_dispatch /\
bodyof(strlit "emit_transfer_log")=function_body guestFn_emit_transfer_log /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.


Theorem prologue_starter input ctxt s0 k p z rr ev rec cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start prologue p ->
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
(or_introl(or_introl Outside)) (@Qz197a.modexp_division_frame HostMemory.HostMemory _ A) Ex Fl). }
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
End Qz21b3.

Module Qz21b4.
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
Import Qz1372 Qz21b1 Qz21b3 Qzd4 Qz3 Qz17c Qz2b5 Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz172e Qz4a Qz2c2 Qzde Qz1376 Qz8b1 Qz3de Qz473 Qz18 Qz136c Qz2ac Qz18bd Qz3dc Qz197f Qz1894 Qz81 Qz54 Qz55 Qze3 Qz5 Qz1e Qz18a1 Qz18ac Qz3db Qze63 Qz159.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate guest_table guestAst.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.


Theorem frame_start_starter input ctxt s0 k s t ev rec ret cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start(function_body guestFn_frame_start)s ->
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
End Qz21b4.

Module Qz21b5.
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
Import Qzf6 Qz1cf Qzd4 Qz3 Qz1 Qzd1 Qz51 Qz8c MessageFields Qzdb Qz67 Qz16d Qz5 Qz4d.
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
destruct(Qz16d.read_one_scalar _ _ _ Read)as([parent] & ->).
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
End Qz21b5.

Module Qz21b6.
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
Import Qz21b5 Qze4d Qze4b Qze49 Qzd4 Qz3 Qz2c0 Qzf5c Qz1 Qz4a Qzf58 Qze4c Qzf59 Qze0 Qz3b5 MessageFields Qz67 Qz1d1 Qz3d2 Qzf57 Qze5f Qz81 Qz54 Qzf7 Qz5 Qz86c Qz1c7 Qz175 Qze4a Qz68.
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
exists v last,reached begin_generic s Qze4c.child_msg_site v /\
evaluate(Qze4c.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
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
unfold Qze4c.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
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
{ intros off I;unfold gas_cell;apply Frame;intros i In Eq;apply Qz68.offset_equal in Eq;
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
End Qz21b6.

Module Qz21b7.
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
Import Qz21b0 Qz21b2 Qz21b4 Qz21b1 Qzd4 Qz3 Qz2c0 Qz17c Qz3e4 Qz172e Qz1f4a Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz1b63 Qz172f Qz1376 Qz21b6 Qz8b1 Qz23 Qz18a0 Qz4e7 Qz3de Qzf61 Qz18 Qz1b5d Qz2c4 Qze91 Qz136c Qz2ac Qz3d2 Qz18bd Qz3dc Qz197f Qzf57 Qze5f Qz81 Qz54 Qz55 Qz3ab Qz1377 Qze86 Qz49e Qze43 Qze3 Qz5 Qz1e Qz1b62 Qz86c Qzf56 Qz63.
Import Qz1d1 Qz1 Qz159 Qz2b5 Qzddd Qzdbc Qze50 Qz4eb Qz60f.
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
(exists site,reached begin_generic s Qz1d1.launch_tail site /\has_word site(strlit "cm")msg /\
transfer_arguments s site msg /\ forall off,off<=168 ->gas_cell en msg off=gas_cell site msg off).

Definition busy_launch (s:state 64 HostMemory.HostMemory):Prop:=exists en msg,busy_context s en msg.

Theorem push_no_loss_without_transfer input ctxt s0 k s t ev rec tail:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start begin_generic s ->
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
let start:=set_clock k s0 in reached Qz1e.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
(quiet_generic_arguments s \/ (forall(entry en:state 64 HostMemory.HostMemory) child a,reached Qz1e.entry_call start(function_body guestFn_frame_start)entry ->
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
End Qz21b7.

Module Qz21b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f3f Qz21b7 Qzd4 Qz3 Qz60f Qz1a9 Qzde Qz1376 Qz8b1 Qz186f Qz2c Qz136c Qz5d5 Qz18bd Qz3dc Qz1ecd Qze5f Qz81 Qz54 Qze3 Qz5 Qz1e Qz86c.
Import Qz21b6 Qz1d1 Qz1 Qz1ebf Qz12ab Qzddd Qz12a0.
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
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call d ->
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
End Qz21b8.

Module Qz21b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz21b8 Qz1f3c Qz10ff Qzd4 Qz1 Qz1ebf Qz2c Qz81 Qz55 Qz5 Qz12ab Qz86c Qz1c7.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).



Import ListNotations.



(* The cut returns from lexical bindings, so use its memory but read the
   handler arguments in the actual state of the funds test. *)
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
End Qz21b9.

Module Qz21ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1f3d Qz21b9 Qz1f3b Qz1b56 Qzd4 Qz3 Qz1 Qz4a Qzde Qz8b1 Qz1ebf Qze0 Qz18 Qz2c Qz5 Qz12ab Qz4f.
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
End Qz21ba.

Module Qz21bb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd65 Qz1f3a Qz165e Qz8b7 Qz1889 Qzf98 Qzde Qz127b Qz1abc Qz473 Qz1303 Qz18 Qz12fe Qz1b1e Qz129e Qz31e Qz81 Qz5 Qzdde Qz1e Qz159 Qz129f Qz173 Qz8c5 Qz63.
Import Qzf64 Qzd4 Qz4a.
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
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_words x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
paid_tables x ->gas_cell t msg 32=gas_cell x msg 32 /\above_active_frame x t ev /\paid_tables t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl Tables.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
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
End Qz21bb.

Module Qz21bc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz1c5b Qzd65 Qz8b7 Qz1b0b Qz1 Qz188a Qz44f Qz18 Qz185f Qz185e Qz5d5 Qz81 Qze3 Qze97 Qzf0d Qz5 Qz1cf9 Qz1e Qz1c58 Qz3.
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

Theorem account_region_frame input ctxt initial k en z ret lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
End Qz21bc.

Module Qz21bd.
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
Import Qz18d Qzd65 Qz1c6 Qz1cfc Qz21bc Qz1f00 Qz1d0a Qz8b7 Qzd4 Qz3 Qz1b0b Qz1 Qzf11 Qzd7b Qz4a Qzde Qz8b1 Qz18 Qz1374 Qz1c4d Qz3d2 Qz54 Qz6f5 Qz679 Qz1cfb Qzf0d Qz5 Qzc08 Qz149 Qzd3 Qz159 Qzebc Qz4f.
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

Lemma bal_warm_regions {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c ck:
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
End Qz21bd.

Module Qz21be.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qze6b Qz1cfc Qz21bc Qz1eff Qz1f02 Qz1cfe Qz1f00 Qz21bd Qz8b7 Qze68 Qz3 Qz1 Qz1c1f Qze05 Qz450 Qz44f Qz4a Qzde Qzc14 Qz23 Qz1305 Qz12bc Qz473 Qz477 Qz1b51 Qzf26 Qz18 Qz186f Qzdf7 Qz1374 Qze6a Qz1c51 Qz1c4d Qz2ac Qz5d5 Qze93 Qz81 Qz129a Qz54 Qze3 Qz5 Qz1cf9 Qz1e Qz1577 Qz159 Qz63 Qz4f.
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

Theorem account_tail_regions input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached Qz1e.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(WarmSite:reached Qz1e.entry_call start bal_warm u4).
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
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(regions_compose h en z _ _ _ _ _ RowsE _).
exact(proj1(account_region_frame input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben))))) Sponge _ Kp Kb Kaddr)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(regions_stack T h u6 last ev rec 3 r bs tx msg fence first Ct (path_mapped _ _ _ _ Ms Next) Fr
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf
(regions_frame h z u6 bs tx msg fence first eq_refl (proj2 HZ))).
Qed.
End Qz21be.

Module Qz21bf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz1cfc Qz21bc Qz21be Qz1cfd Qze68 Qzd4 Qzf98 Qz4a Qzde Qz127b Qz1abc Qz1aff Qz477 Qz18 Qz1374 Qze6a Qz1b1e Qz1c51 Qz81 Qz54 Qz55 Qz5 Qzdde Qz1e Qz1895 Qz159 Qz63.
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
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
copy_clear ev rec addr ->copy_watch o x bs tx msg fence first ev rec addr ->
copy_watch o t bs tx msg fence first ev rec addr.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1e.entry_call start expand_body u).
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
End Qz21bf.

Module Qz21c0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1f0e Qze6b Qz1f0c Qz1c13 Qz1cfe Qz1c32 Qze68 Qz184e Qzde Qzd52 Qz477 Qz18 Qze6a Qze93 Qz54 Qz5.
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
End Qz21c0.

Module Qz21c1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1a8 Qz21be Qz21bf Qz1cfe Qz21c0 Qzd4 Qz3 Qz3c9 Qz4a Qzde Qz51 Qz50 Qz2c8 Qz477 Qz1bee Qz18 Qz5.
Import Qzf64.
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
End Qz21c1.

Module Qz21c2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzf64 Qz21ba Qz21bb Qz21c1 Qzd4 Qz4a Qzde Qz1ebf Qz2c Qz54 Qz5.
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
End Qz21c2.

Module Qz21c3.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qzde Qzd4 Qzdf7 Qz44f Qze93 Qz12fe Qz3b9.
Open Scope N_scope.

Definition beacon_initial_operands {F}(s:state 64 F)(bs:word 64):=
exists ev rec current target pl rows n bo arr tx log builder fence tab,
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
w2n current+40<=scratchStart /\gas_cell s ev 112=Word current /\gas_cell s current 32=Word target /\
88<=w2n target /\w2n target+20<=w2n bs /\storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
(startup_stack s ev rec /\ lookup_handles s bs pl rows n bo arr tx log builder current fence tab) /\cell_nat s ev 16=0.
End Qz21c3.

Module Qz21c4.
Import Qz6a8 Qz6aa.
Import alignment.
Import Qz6a4 Qz8f2.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzd64.
Import Qze96.
Import Qz6f5 Qzeb3 Qzebc Qzeb2 Qzc0c Qzd65 Qze97 Qz159 Qz4a Qz508.
Import Qz670 Qzed3 Qzddd Qze99 Qzeed.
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
End Qz21c4.

Module Qz21c5.
Import Qzd65 Qzd61 Qzddd.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdf7.
Import Qz1762 Qz13ae Qz13af Qzcc1 Qz8cc.
Import Qz1d3e Qz1d43 Qz1d3c Qz1d3a Qz12fe Qz12cd Qze97 Qz6f5 Qzd7b.
Import Qz1d44.
Theorem returning_indexed_wrapper input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->initial_block_tables sys bs ->allocated_through(w2n(block_key_address bs)+64)(globals sys) ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper last msg tx log builder target,has_word sys(strlit "target")target /\memory wrapper target=memory sys target /\gas_cell wrapper msg 24=Word target /\reached (function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\clock fin=clock last /\
has_word wrapper(strlit "m")msg /\(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\active_block_transaction_tables wrapper bs pl rows n bo arr tx log builder /\exists fence first,active_message_tables wrapper bs pl rows n bo arr tx log builder msg fence first /\lookup_handles wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(returning_wrapper_lookup_facts input ctxt s0 k sys fin lower bs pl rows n bo arr ret). Qed.
End Qz21c5.

Module Qz21c6.
Import Qzd65 Qzd61 Qzddd.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdf7.
Import Qz1762 Qz13ae Qz13af Qzcc1 Qz8cc.
Import Qz1763 Qzed3 Qze97 Qz158 Qz6f5 Qz1764.
Import Qz21c5 Qz12fe.
Theorem indexed_system_linked_access input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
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
End Qz21c6.

Module Qz21c7.
Import Qzd65 Qzd61 Qzddd.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdf7.
Import Qz1762 Qz13ae Qz13af Qzcc1 Qz8cc.
Import Qz1d3e Qz1d43 Qz1d3c Qz12fe Qz12cd Qze97 Qz6f5 Qzd7b.
Import Qzdfe Qz1d3a Qz12bc.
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
End Qz21c7.

Module Qz21c8.
Import Qzdfe.
Import Qzd65 Qzddd.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qzdf7.
Import Qz1764 Qzdfe.
Import Qzed3 Qz21c4 Qzf10.
Import Qz1765.
Import Qz21c6 Qz21c7 Qz12fe Qz12bc.
Theorem indexed_process_ordered_access input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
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
End Qz21c8.

Module Qz21c9.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qzdf7.
Import Qze11.
Import Qz19ad.
Import Qzed3 Qz21c4.
Import Qzf55 Qz1344 Qzef6 Qz6f5 Qz14a.
Import Qz1765 Qzf0c.
Import Qz21c8 Qz21c7 Qz12fe.
Theorem indexed_ordered_child_rows input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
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
assert(Un:unpaired_releases_from Qz1e.entry_call start (lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:saved_pair_words Qz1e.entry_call start (lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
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
End Qz21c9.

Module Qz21ca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz14a Qzd64 Qzd65 Qzcc1 Qzcb8 Qzdfe Qzef6 Qzf0c Qzd4 Qz3 Qze11 Qz1 Qzcc3 Qzabc Qzd57 Qz1426 Qzd59 Qz44f Qz31b Qz21c9 Qzcca Qzed3 Qz1da Qzdf7 Qz8af Qzdbd Qz12fe Qz5d5 Qzd5d Qze1 Qz81 Qz54 Qz3ab Qz1b96 Qz3b4 Qze3 Qz5 Qzc08 Qz1e Qz3c3 Qz8f2 Qz5ff Qz899 Qz159 Qz1400 Qz13d3 Qzd41 Qz60e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import Qzc0b Qzd46.
Theorem beacon_rows_at_entry input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->lower<=clock first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs /\journal_output_state first bo arr(n2w 0) /\forall fin ret,
evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists after last frame msg te before returned out tx log builder target,gas_cell after frame 64=panSem.Word(n2w 30000000) /\(exists rc fee,(fee=0 \/fee=100 \/fee=3000) /\forall post,reached (function_body guestFn_process_unchecked_system_transaction)first prepared post -> singleton_root post frame rc /\spendable post frame+fee=30000000) /\has_word first(strlit "target")target /\gas_cell after msg 104=panSem.Word target /\
(forall q probe,reached Qz1e.entry_call start q probe ->memory probe target=memory after target ->installed_index_miss probe target) /\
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
End Qz21ca.

Module Qz21cb.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze18 Qzdc6 Qz36d Qzdc8 Qz621 Qz899 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qze17 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz2ac Qz8b1.
Import Qzdc9 Qze01 Qzef6 Qzf0c Qzf20 Qzf18 Qz6f5.
Import Qz870 Qz3e4 Qze23 Qze0b Qz8eb.
Import Qze2b Qzd7b.
Import Qz1987 Qz18a3 Qze6f Qzd0b Qz60f Qz17c ProtectedGlobal.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz899 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qze17 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz2ac Qz8b1.
Import Qze59.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Qz13c1.
Import Qz1987 Qz18a3 Qze6f Qzd0b Qz60f Qz17c ProtectedGlobal.

Import Qz1988.
End Qz21cb.

Module Qz21cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz1 Qzde Qz4a Qzd4 Qz8b0 Qz899 Qz8b1 Qzf3e Qz173 Qz8c Qz51 Qz50 Qz378 Qz1c6 Qz8f Qz8b2 Qz81 Qze1 Qz64e.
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
Import Qzf40 Qze26 Qzd66 Qz4f Qz159 Qz2ac Qzde9 Qz2b5 Qz3c9.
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
End Qz21cc.

Module Qz21cd.
Import Qzdf5 Qze19 Qzd65.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qzd66.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621.
Import Qze31 Qzde Qz6f5 Qzf19 Qzf18 Qzf1a Qzf1c.
Import Qzdf7 Qzdef Qz9d Qze97 Qz670 Qzf1d Qzef6 Qzebc Qzeed Qzf0c.
Import Qze99 Qzc06 Qzf01.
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
End Qz21cd.

Module Qz21ce.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz1 Qzde Qz4a Qzd4 Qz8b0 Qz899 Qz8b1 Qzf3e Qz173 Qz8c Qz51 Qz50 Qz378 Qz1c6 Qz8f Qz8b2 Qz81 Qze1 Qz64e.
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
Import Qzf40 Qze26 Qzd66 Qz4f Qz159 Qz2ac Qzde9 Qz2b5 Qz3c9.
Import Qz13cc Qz54 Qz36d Qzf3e Qzf3f Qzf41 Qze45 Qz5d5 Qz2e0 Qzddc.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qze25 Qzd65 Qzd62 Qze27 Qz21cc Qz21cd Qzef6 Qzf0c Qzf18 Qze97 Qz450.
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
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
End Qz21ce.

Module Qz21cf.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze18 Qzdc6 Qz36d Qzdc8 Qz621 Qz899 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qze17 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz2ac Qz8b1.
Import Qzdc9 Qze01 Qzef6 Qzf0c Qzf20 Qzf18 Qz6f5.
Import Qz870 Qz3e4 Qze23 Qze0b Qz8eb.
Import Qze2b Qzd7b.
Import Qz1987 Qz18a3 Qze6f Qzd0b Qz60f Qz17c ProtectedGlobal.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz899 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qze17 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz2ac Qz8b1.
Import Qze59.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Qz13c1.
Import Qz1987 Qz18a3 Qze6f Qzd0b Qz60f Qz17c ProtectedGlobal.

Import Qz1988.
Import Qz1b89 Qz1b8a Qz1300 Qz12fe.
Import Qz198b Qz12c1 Qz127b.
End Qz21cf.

Module Qz21d0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz1 Qzde Qz4a Qzd4 Qz8b0 Qz899 Qz8b1 Qzf3e Qz173 Qz8c Qz51 Qz50 Qz378 Qz1c6 Qz8f Qz8b2 Qz81 Qze1 Qz64e.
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
Import Qzf40 Qze26 Qzd66 Qz4f Qz159 Qz2ac Qzde9 Qz2b5 Qz3c9.
Import Qz13cc Qz54 Qz36d Qzf3e Qzf3f Qzf41 Qze45 Qz5d5 Qz2e0 Qzddc.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)(map strlit ["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz55 Qz1302 Qz12fe Qz1300 Qzd65 Qze97 Qz1b80 Qz13cd Qz12bc Qz12cd Qz6f5.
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
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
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
End Qz21d0.

Module Qz21d1.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze18 Qzdc6 Qz36d Qzdc8 Qz621 Qz899 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qze17 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz2ac Qz8b1.
Import Qzdc9 Qze01 Qzef6 Qzf0c Qzf20 Qzf18 Qz6f5.
Import Qz870 Qz3e4 Qze23 Qze0b Qz8eb.
Import Qze2b Qzd7b.
Import Qz1987 Qz18a3 Qze6f Qzd0b Qz60f Qz17c ProtectedGlobal.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz899 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qze17 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qze50 Qz2b5 Qz2ac Qz8b1.
Import Qze59.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Qz13c1.
Import Qz1987 Qz18a3 Qze6f Qzd0b Qz60f Qz17c ProtectedGlobal.

Import Qz1988.
Import Qz1b89 Qz1b8a Qz1300 Qz12fe.
Import Qz18b2 Qz1b8d.
Import Qz1b8f.
Import Qz1b94 Qz3b9.
Theorem metered_child_startup_height input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand hp0 account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
assert(U':unpaired_releases_from Qz1e.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz1e.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w).
{ intros f Choice;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Rd:child_access_rows depth hp0 child account storage)by(exact(child_rows_data s depth hp0 child account storage Mem ltac:(now rewrite(proj2 Md),(proj2 M))(Qze50.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit)) Rows)).
pose proof(child_message_links_frame s depth _ _ Mem Links)as Ld.
pose proof(lookup_handles_data s depth bs pl rows n bo arr tx log builder msg fence first Ix Eq ltac:(now rewrite(proj2 Md),(proj2 M))(Qze50.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit)))as Id.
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
pose proof(evaluate_invariants _ _ _ _ PrepRun)as(DomF & _ & ByteF & _);split;[now rewrite DomF,(proj2 Md),(proj2 M)|split;[rewrite ByteF;exact(Qze50.reached_byte_order _ _ _ _ (reached_trans _ _ _ _ _ _ Prep Visit))|exact Fields]].
Qed.
End Qz21d1.

Module Qz21d2.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qz3df Qz3e1.
Local Opaque evaluate.
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz32b Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qz47a Qz74 Qz614 Qz616 Qz617 Qz60c Qz615 Qz4f5 Qz56 Qz612 Qz477 Qzde Qz50 Qz51 Qz618 Qz36d Qz4e8.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz4a Qz610 Qz61d.
Import asm.
Import panLang.
Import Qz621 Qz86f Qz620.
Import Parameters.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3 Qze3.
Import Qzaa4 Qzaa5.
Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625 Qz23 Qz450.
Import SourceSemantics Parameters.




Import Qzab3.

Import Qz8b5 Qzd0e Qze07.
Import Qze08 Qzac9 Qz4a2.


Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Import Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2.
Import Qz3df Qz3e1.
Import Qz23 Qz173.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz329 Qz49f Qzf2 Qz2ac.
Import Qz611.
Import Qzd3 Qz61a Qz61b Qz61c Qz318 Qz44a Qz42 Qz4f9.
Import Qz610 Qz61d.
Import Qz621 Qz86f Qz620.
Import Qz170.
Import Qz870 Qzaa2 Qzaa3.
Import Qzaa4 Qzaa5.
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzab4 Qzd08 Qz6b4 Qzd0b Qzd0d Qz63.
Import Qz4cb Qz491 Qz48f Qz48e.
Import Qz5d5 Qz330 Qz2bc Qz60f Qz197 Qz56.
Import Qze33 Qz4e8 Qz378 Qzdc0 Qzdbe.
Import Qz31b Qz321 Qz1c6 Qz320 Qze0 Qz301 Qz897 Qze34 Qzd0f Qze35 Qz36e Qz2e9 Qze3.
Import Qz159 Qz1c7 Qz4f Qzddc Qzd65 Qze50 Qz771 Qz32b Qz8b1.
Import Qz3b4 Qz51 Qze5b Qzde Qz896 Qz8af Qz4a Qz2c4 Qz328.
Import Qze91 Qze93 Qzd7b Qz49e Qze43.
Theorem initialized_empty_preparation_stack input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\startup_stack s child rec /\gas_cell s child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1e.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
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
End Qz21d2.

Module Qz21d3.
Import Qz301.
Import Qzdfe.
Import Qzd65.
Import Qz899 Qz1da Qz5ff.
Import Qzdf1 Qzcca.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzdff Qzd57 Qzd41 Qzcc3 Qzcc1 Qzcb8.
Import Qz3b4 Qz8af Qz8b2 Qzdbd.

Import Qze04 Qzdc8 Qze01 Qzdf7 Qzdc9 Qze06.
Import Qze11.
Import Qz1da.
Import Qze5a Qze5c Qze5d Qze5b Qz321 Qzd7f Qzabc Qzd78 Qze64 Qz184.
Import Qz3d2 Qz3c8 Qzde Qz8b4 Qz3c9 Qz4e8 Qz2c2 Qz1af Qzddd Qz17c Qz8b1.
Import Qze6f Qz68.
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
End Qz21d3.

Module Qz21d4.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qzde Qz50.
Local Opaque guestAst guest_table evaluate.
Import Qz703 Qzd78 Qzabc ProtectedGlobal Qz17c Qze5f Qze62 Qz1 Qz2ac Qz4f Qz159 Qzddc Qzd65 Qz8c Qz18.
Import Parameters.

Import Qze6f Qze63 Qze92 Qz8b1.
Import Qze93 Qz21d3.
Lemma height_same_data {F}(s t:state 64 F) ev:memory_globals t=memory_globals s ->gas_cell t ev 16=gas_cell s ev 16.
Proof. intro E;unfold gas_cell;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem quiet_start_height {F}(s t:state 64 F) ev rec ret:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->quiet_system_message s ev ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->gas_cell t ev 16=gas_cell s ev 16.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev & Cur & Empty & St).
destruct(frame_start_path _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Pre:gas_cell before ev 16=gas_cell s ev 16 /\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq (quiet_prologue_data s en z ev (Some(panSem.Return v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
split;[exact(height_same_data s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal (@memory_globals F) Hst)(quiet_prologue_data s en z ev (Some(panSem.Exception(strlit "EvmErr")v)) M Ev Q Entry ltac:(discriminate) Body))as Same.
destruct(startup_stack_data s st ev rec Same Live)as(V & R & B & P).
pose proof(exception_stack_height st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(exception_stack_placement st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_ & Cu & _).
split;[rewrite(height_same_data u before ev(f_equal (@memory_globals F) Res)),Height;exact(height_same_data s st ev Same)|change(FLOOKUP(globals(state_frame before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H & CurB);rewrite(height_same_data last t ev End),<-H.
destruct(startup_tail_writes _ _ _ _ CurB Tail)as(_ & [Same|(_ & Safe)]);unfold gas_cell;[now rewrite Same|apply Safe].
intro E;apply(f_equal w2n)in E;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz21d4.

Module Qz21d5.
Import Qzdfe.
Import Qzddd Qzd65.
Import Qz899.
Import Qz150.
Import Qz1da Qz3b5.
Import Qz8f2.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzde0 Qzde8 Qzde9 Qzdeb Qzdec Qzdf1 Qzcca Qz3b7 Qz4a6.
Import Qzdbd Qzdbf Qzdf8 Qzdfb Qzdfc Qz5ff Qzd75 Qz3b1 Qz382 Qz5c0.
Import Qze12 Qze16 Qz3b4 Qz8af Qz8b2 Qzdbe.
Import Qze18 Qzdc6 Qze01 Qz36d Qzdc8 Qz621 Qz899 Qz3d2.
Import Qze04.
Import Qze42 Qze11 Qze44 Qze17 Qz4e8 Qzd0e Qzdf7.
Import Qze47 Qze48 Qz36e Qz2b5 Qz2ac Qz8b1.
Import Qz13cd Qze50.
Import Qze5a.
Import Qz198c.
Import Qz18a2 Qz1988 Qze6f Qze93.
Import Qz21cb Qz21ce Qzef6 Qzf0c Qzf18 Qzf20 Qze97 Qzc08.
Import Qz21cf Qz21d0 Qz1300 Qz12fe.
Import Qz21d1 Qz21d2 Qz21d4.
Import Qz1b74.
Import Qz3b9.
Theorem metered_child_continuation_height input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
child_access_rows s floor child account storage ->child_message_links s child msg ->w2n bs<=w2n(table_address account) ->w2n bs<=w2n(table_address storage) ->
has_word s(strlit "msg")msg ->evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
has_word sys(strlit "target")operand ->gas_cell s msg 104=Word operand ->
((exists hp acc,cell_nat s child 64<3000 /\lookup_handles t bs pl rows n bo arr tx log builder msg fence first /\child_access_rows t hp child acc storage /\child_message_links t child msg /\active_message_tables t bs pl rows n bo arr tx log builder msg fence first) \/exists post hp acc,lookup_handles post bs pl rows n bo arr tx log builder msg fence first /\child_access_rows post hp child acc storage /\child_message_links post child msg /\reached process_child_tail s prepared post /\evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\active_child post child /\(placed_stack post child /\gas_cell post child 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) /\gas_cell post rec 16=Word(n2w 0))) /\gas_cell post msg 32=gas_cell s msg 32 /\dispatch_startup_fields s post child msg /\(gas_cell post msg 168=Word(n2w 1) \/memory post operand=memory s operand) /\active_message_tables post bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Msg Run Target Operand.
assert(AtPrep:reached Qz1e.entry_call start preparation s).
{ eapply reached_child;[eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Sys Child)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(U0:unpaired_releases_from Qz1e.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P0:saved_pair_words Qz1e.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
assert(Ts:lower<=clock s)by(pose proof(reached_return_time _ _ _ _ Child);pose proof(evaluate_clock _ _ _ _ Run);rewrite Run in *;cbn[snd]in *;lia).
destruct(initialized_empty_preparation_stack input ctxt s0 k lower s D U0 P0 AtPrep Ts)as(c & rec & _ & LowRec & GapRec & (A & CurRec & _ & Stack) & Zero).
pose proof(proj1(proj2 Layout))as V;unfold active_child in A,V;rewrite V in A;injection A as <-.
destruct(metered_child_startup_height input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage D Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run Target Operand Stack)as(raised & finish & hpf & acc & Rejected & Ifin & Rf & Lf & G & Exit & J & Ev & Df & Bf & Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root.
destruct raised.
- left;destruct Exit as(h & last & At & Frame & Handler & End & Names & Snap).
assert(Eh:active_child h child)by(change(active_child(state_frame h)child);now rewrite Frame).
assert(Gh:active_message_tables h bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame h)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(Mh:has_word h(strlit "msg")msg)by(unfold has_word;rewrite Names;exact Msg).
assert(U':unpaired_releases_from Qz1e.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz1e.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Child At))as Tc;rewrite Handler in Tc;cbn[snd]in Tc;pose proof(evaluate_clock _ _ _ _ Handler)as Th.
pose proof(matched_handler_tables start h last lower child bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) (ValWord child) M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root At) ltac:(lia) (proj1 Layout) Eh Mh (Snap J) (or_intror(conj eq_refl eq_refl)) Gh Handler)as Final.
destruct(matched_handler_child_rows start h last lower child bs tx msg fence first (message_table_regions bs pl rows n bo arr tx log builder fence first) (ValWord child) pl rows n bo arr log builder hpf acc storage M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root At) ltac:(lia) (proj1 Layout) Eh Mh (Snap J) (or_intror(conj eq_refl eq_refl)) Gh Handler (fun _ _ I=>I) (child_access_rows_frame finish h _ _ _ _ Frame Rf)(child_message_links_frame finish h _ _ (f_equal (@memory _ _)Frame)Lf))as(hp & Rz & Lz).
pose proof(lookup_handles_data finish h bs pl rows n bo arr tx log builder msg fence first Ifin (f_equal (@memory_globals _) Frame)(f_equal (@memaddrs _ _) Frame)(f_equal (@be _ _) Frame))as Ih.
pose proof(matched_handler_lookup_handles start h last lower child bs pl rows n bo arr tx log builder msg fence first (ValWord child) M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root At) ltac:(lia) (proj1 Layout) Eh Mh (Snap J) Ih Gh Handler)as Il.
exists hp,acc;split;[exact(Rejected eq_refl)|];split;[exact(lookup_handles_data last t bs pl rows n bo arr tx log builder msg fence first Il (f_equal (@memory_globals _) End)(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End))|];split;[exact(child_access_rows_frame last t _ _ _ _ End Rz)|split;[exact(child_message_links_frame last t _ _ (f_equal (@memory _ _)End)Lz)|]].
change(active_message_tables(state_frame t)bs pl rows n bo arr tx log builder msg fence first);now rewrite End.
- right;destruct Exit as(post & At & Eq & Tail);exists post,hpf,acc;split;[eapply(lookup_handles_data finish);[exact Ifin|exact Eq|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qze50.reached_byte_order _ _ _ _ At)]|];split;[apply(child_rows_data finish post);[exact(f_equal fst Eq)|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qze50.reached_byte_order _ _ _ _ At)|exact Rf]|split;[exact(child_message_links_frame finish post _ _ (f_equal fst Eq)Lf)|]];split;[exact At|split;[exact Tail|split]].
+ unfold active_child;rewrite(f_equal snd Eq:globals post=globals finish);exact Ev.
+ split.
{ destruct(proj1(Fields eq_refl))as(Ps & Hs & Keep).
split;[exact(placed_stack_same_data finish post child Eq Ps)|split;[rewrite(height_same_data finish post child Eq),Hs;exact Zero|]].
destruct(initialized_preparation_root_kind input ctxt s0 k s D AtPrep)as(saved & Current & Tag);rewrite CurRec in Current;injection Current as <-.
destruct(Keep rec CurRec LowRec GapRec)as(Cf & Tf);exists rec;unfold gas_cell in *;rewrite(f_equal fst Eq:memory post=memory finish),(f_equal snd Eq:globals post=globals finish);exact(conj Cf(eq_trans Tf Tag)). }
split;[exact(eq_trans (f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Eq)) (proj1(proj2(Fields eq_refl))))|].
destruct(proj2(proj2(Fields eq_refl)))as(F & Choice);split.
* unfold dispatch_startup_fields,gas_cell in *;rewrite(f_equal fst Eq:memory post=memory finish);exact F.
* split;[unfold gas_cell in *;rewrite(f_equal fst Eq:memory post=memory finish);exact Choice|].
apply(owned_message_same_data finish post bs pl rows n bo arr tx log builder msg fence first _ (fun _ _ H=>H) G Eq).
-- rewrite Df,(proj2(path_mapped _ _ _ _ M Root)),(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)));reflexivity.
-- rewrite Bf;exact(Qze50.reached_byte_order _ _ _ _ At).
Qed.
End Qz21d5.

Module Qz21d6.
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
Import Qz321 Qz2ea Qz17a Qz8c Qzd4 Qz5 Qz3.
Open Scope N_scope.
Import Qz328.
Local Opaque evaluate guest_table.
Lemma singleton_store_reads (dst:word 64) (w:word_lab 64) dm m m':
mem_stores dst [w] dm m=Some m' ->m' dst=w.
Proof.
cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[|discriminate].
intros [= <-];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma singleton_store_domain (dst:word 64) (w:word_lab 64) dm m m':
mem_stores dst [w] dm m=Some m' ->dm dst.
Proof. cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[intros;assumption|discriminate]. Qed.
Lemma snapshot_matches_journal {F} (s t:state 64 F) rec:
code s=guest_table ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(snapshot_prefix,s)=(None,t) ->
memaddrs s(rec+n2w 24)%w /\ exists w,gas_cell t rec 24=panSem.Word w /\FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP option.OPTION_BIND] in E.
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval set_locals dec_clock globals] in E.
change (globals(dec_clock s)) with (globals s) in E.
destruct(FLOOKUP(globals s)(strlit "journal_n")) as [v|] eqn:V;[|discriminate E].
destruct(_<=?_) eqn:Size;[|discriminate E].
destruct(_ && _)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as [Shape _];apply bool_decide_spec in Shape;destruct v as [atom|fields|nm fields];try discriminate Shape.
rewrite (evaluate_eqn (Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn snapshot_store) in E.
cbn [snapshot_store evaluate_body] in E.
match type of E with context[eval ?u (gas_addr _ _)]=>rewrite(gas_address_eval u _ _ 24 Cur) in E end.
cbn [eval set_var set_locals locals] in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn [ValWord flatten] in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem) as [m|] eqn:Store end;[|discriminate E].
rewrite (evaluate_eqn Skip) in E;cbn [evaluate_body] in E;injection E as <-.
split;[exact(singleton_store_domain _ _ _ _ _ Store)|].
destruct atom as[w];exists w;split;[|exact V].
change(m (rec+n2w 24)%w=panSem.Word w).
exact(singleton_store_reads _ _ _ _ _ Store).
Qed.

Import Qz1c6 Qz4a Qzfc Qz2e9 Qze0 Qz1da Qz55.
Theorem snapshot_at_start {F} (s u:state 64 F) rec:
code s=guest_table -> FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path (before_call "frame_start") process_launch_tail u prepared s ->
memaddrs s(rec+n2w 24)%w /\ exists w,gas_cell u rec 24=panSem.Word w /\ FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur Path;destruct(before_mark_state _ _ _ _ _ Path) as(t & E & Data).
destruct(snapshot_matches_journal _ _ _ C Cur E) as(Dom & w & At & Key);split;[exact Dom|].
pose proof(f_equal fst Data:memory t=memory u)as Mt.
pose proof(f_equal snd Data:globals t=globals u)as Gt.
exists w;split.
- exact(eq_trans(eq_sym(f_equal(fun m=>m (rec+n2w 24)%w) Mt)) At).
- exact(eq_trans(eq_sym(f_equal(fun g=>FLOOKUP g (strlit "journal_n")) Gt)) Key).
Qed.
End Qz21d6.

Module Qz21d7.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qzde Qz50.
Local Opaque guestAst guest_table evaluate.
Import Qz703 Qzd78 Qzabc ProtectedGlobal Qz17c Qze5f Qze62 Qz1 Qz2ac Qz4f Qz159 Qzddc Qzd65 Qz8c Qz18.
Import Parameters.

Import Qze63 Qz4ab Qzabb Qz1a9 Qz1d5 Qzaba Qzd78 Qz3dc.
Import Qz21d6 Qz328 Qz2e9 Qze0 Qz1c6 Qz321 Qz1da Qzfc Qz18ab Qz542 Qzf44 Qz464 Qz1af.
Import alignment.
Lemma snapshot_kind_at_start {F}(s u:state 64 F) rec:
code s=guest_table -> FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path (before_call "frame_start") process_launch_tail u prepared s ->
gas_cell u rec 16=gas_cell s rec 16.
Proof.
intros C Cur Path;destruct(before_mark_state _ _ _ _ _ Path)as(t & E & Data).
destruct(snapshot_effect _ _ _ C Cur E)as(_ & W).
unfold gas_cell;pose proof(f_equal fst Data:memory t=memory u)as Mt;rewrite <-Mt.
apply W;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate.
Qed.
Lemma matched_root_fields {F}(s:state 64 F) child rec:
mapped s ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
memaddrs s(rec+n2w 24)%w ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell s rec 16=panSem.Word(n2w 0) ->journal_matches s rec ->unmodified_root s.
Proof.
intros M Fr Low Gap Dom Cur Kind (w & At & Key).
assert(Al:aligned 3 (rec+n2w 24)%w=true)by(apply mapped_word_aligned;rewrite <-(proj2 M);exact Dom).
apply aligned_iff in Al;change(w2n(rec+n2w 24)%w mod 8=0)in Al;rewrite frame_slot_offset in Al by(pose proof(w2n_lt child);lia).
assert(FrR:frame_record rec).
{ destruct Fr as(Base & Top & Alg);unfold frame_record;split;[exact Low|split;[lia|]];apply aligned_iff;change(w2n rec mod 8=0);lia. }
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ rec 16 Cur) (scalar_frame_access s rec 16 M FrR ltac:(lia) eq_refl) Kind)as K.
change(eval s(gas_load(strlit "cur_cont")16)=Some(ValWord(n2w 0)))in K.
split;[unfold kind_test;cbn[eval];rewrite K;reflexivity|right;exists w;split;[exact(read_stored_scalar s _ _ _ (gas_address_eval s _ rec 24 Cur) Dom At)|exact Key]].
Qed.
End Qz21d7.

Module Qz21d8.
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
Import Qz2eb Qz2e3 Qz2c8 Qz2ea Qz2c7.
Open Scope N_scope.
Import Qz2ec Qzec Qzeb Qz8c Qzd4 Qz5 Qz3 Qz1 Qz1b0 Qz2c Qzc Qz40.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qzf2 Qz2c9 Qz149.
Import Qz68 Qz3b9 Qz3bf.
Import Qz3c0.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca Qz81 Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3d2 Qz18 Qz3cd Qz2b6 Qz2c2 Qz4a.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55 Qz54 Qz3de.
Import Qzde Qz50.
Local Opaque guestAst guest_table evaluate.
Import Qz703 Qzd78 Qzabc ProtectedGlobal Qz17c Qze5f Qze62 Qz1 Qz2ac Qz4f Qz159 Qzddc Qzd65 Qz8c Qz18.
Import Parameters.

Import Qze6f Qze63 Qze92 Qz8b1.
Import Qze93 Qz328 Qz321 Qz2e9 Qzfc Qz1da Qze0 Qz1c6.
Import Qz21d4.
Lemma snapshot_height {F}(s u:state 64 F)ev rec:
code s=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->gas_cell u ev 16=gas_cell s ev 16.
Proof.
intros C Fr Gap R Path;destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Same).
destruct(snapshot_effect s last rec C R Snap)as(_ & Keep);rewrite(height_same_data last u ev(eq_sym Same));unfold gas_cell;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz21d8.

Module Qz21d9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz21ca Qzcc1 Qzcb8 Qzd7f Qzef6 Qzf0c Qzd4 Qz3 Qz1 Qzf18 Qzcc3 Qzabc Qzd57 Qz44f Qz4a Qz2c2 Qzde Qze50 Qz8b1 Qz23 Qz31b Qz21d5 Qze5c Qz3de Qze64 Qzf21 Qze0 Qz1300 Qz18 Qz1da Qz1b7e Qzdf7 Qz301 Qz12fe Qz2ac Qz5d5 Qzf43 Qz1b98 Qz18ab Qz21d4 Qze93 Qzd78 Qze1 Qz81 Qz8b8 Qz54 Qz55 Qz6f6 Qzf44 Qz321 Qz3b4 Qze3 Qze97 Qz5 Qzf0b Qz21d6 Qze5b Qz21d7 Qz198f Qz21d8 Qzf1f Qze5d Qz1e Qz3b9 Qz3c3 Qz5ff Qze63 Qz159 Qzd41 Qz4f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem beacon_tables_at_entry input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->lower<=clock first ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs /\journal_output_state first bo arr(n2w 0) /\forall fin result,
evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return result),fin) ->lower<=clock fin ->
exists after last frame msg before returned out tx log builder fence first_tab,
(storage_key_order bs tx /\w2n sponge_frontier<=w2n bs) /\reached (function_body guestFn_process_unchecked_system_transaction)first process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(exists launch en mid rv head done_ ret ptr,
reached process_child_tail after process_launch_tail launch /\sourceBase<=w2n ptr /\w2n ptr+24<=w2n bs /\
active_message_tables launch bs pl rows n bo arr tx log builder msg fence first_tab /\gas_cell launch frame 112=Word msg /\gas_cell launch msg 136=Word(n2w 0) /\
(gas_cell launch msg 168=Word(n2w 1) \/gas_cell launch msg 104=Word ptr) /\
reached process_launch_tail launch(function_body guestFn_frame_start)en /\evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail launch driver head /\state_frame head=state_frame mid /\evaluate(driver,head)=(Some(panSem.Return ret),done_) /\state_frame last=state_frame done_ /\(exists fee n,(fee=0 \/fee=100 \/fee=3000) /\spendable head frame+fee<=30000000 /\reflected_potential 1 head=Some n /\n+fee<=30000002) /\
lookup_handles head bs pl rows n bo arr tx log builder msg fence first_tab /\(exists rec acc store,frame_record frame /\scratchStart<=w2n rec /\w2n rec+104<=w2n frame /\startup_stack head frame rec /\linked_driver_memory head bs pl rows n bo arr tx log builder msg fence first_tab frame acc store) /\gas_cell head frame 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) /\journal_matches head rec) /\unmodified_root head /\gas_cell head frame 112=Word msg /\gas_cell head msg 32=Word ptr /\live_driver_tables head bs pl rows n bo arr tx log builder msg fence first_tab) /\
reached (function_body guestFn_process_unchecked_system_transaction)first system_incorporate_then_mark before /\has_word before(strlit "out")out /\state_frame before=state_frame returned.
Proof.
intros D start At Entry Frame Cut U P.
destruct(beacon_rows_at_entry input ctxt s0 k b first lower D At Entry Frame Cut U P)
as(bo & arr & pl & rows & n & bs & Input & Journal & Rows).
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret SysRun Ord.
destruct(Rows fin ret SysRun Ord)as(after & last & frame & msg & te & before & returned & out & tx & log & builder & operand & InitialGas & (rc0 & fee & Fee & Credit) & Target & CodeAtOpen & Test & Site & Run & (Ch & Name) & Layout & Packet & Link & Empty & (Order & Floor) & Block & (fence & first_tab & G & Ix & hp0 & other & Hp & Linked & Links & (a & btab & Both & LA & LB) & Sa & Sb) & (Inputs & Handle) & Inc).
assert(Tm:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,first))))by(rewrite SysRun;cbn;lia).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as B.
exists after,last,frame,msg,before,returned,out,tx,log,builder,fence,first_tab;split;[exact(conj Order Floor)|];split;[exact Site|split;[exact Run|split;[|exact Inc]]].
destruct(metered_child_continuation_height input ctxt s0 k first after last lower frame msg te bs pl rows n bo arr tx log builder fence first_tab operand hp0 a btab D B Site U P Tm Layout Link Empty Inputs Ix G Order Floor Handle Both Links LA LB Name Run Target CodeAtOpen)as[(hp & acc & Insufficient & Il & Rf & Lf & Early)|(post & hpost & acc & Ip & Rpost & Lpost & Ready & Done & Ev & (Placed & PostHeight & saved & SavedCur & SavedKind) & Recipient32 & Fields & PostWord & Group)];[unfold cell_nat in Insufficient;rewrite InitialGas in Insufficient;vm_compute in Insufficient;discriminate|].
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u & launch_exit & Path & Go & _ & End).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ End)as(z & Back & Final);rewrite Done in Back;injection Back as <-.
assert(U':unpaired_releases_from Qz1e.entry_call start(lower+1))by(intros p aa f args body ls sh Pair R Here Enter T Aren;exact(U p aa f args body ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz1e.entry_call start(lower+1))by(intros tag aa sp fp R T;exact(P tag aa sp fp R ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ B Site)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Ra Ready)as Rp;pose proof(reached_trans _ _ _ _ _ _ Ra Go)as Ru.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Site Go))as Tu;rewrite End in Tu;cbn[snd]in Tu.
pose proof(evaluate_clock _ _ _ _ End)as Tu0;pose proof(path_clock_bound _ _ _ _ (path_visits _ _ _ _ _ Path _ _ (reached_root prepared post)))as Tp.
destruct(snapshot_launch_tables input ctxt s0 k lower post u bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Rp ltac:(lia) Path Group)as(Gl & Gu).
assert(Eu:active_child u frame)by(unfold active_child;now rewrite Gl).
destruct(initialized_launch_record input ctxt s0 k lower u frame D U' P' Ru ltac:(lia) Eu)as(rec & Fr & Cur & Low & Gap).
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Mstart:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
destruct(snapshot_child_rows post u bs pl rows n bo arr tx log builder msg fence first_tab frame hpost acc btab rec (seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ Group) Rpost Lpost ltac:(now rewrite(proj2(path_mapped _ _ _ _ Mstart Ru)),(proj2(path_mapped _ _ _ _ Mstart Rp))) ltac:(rewrite (Qze50.reached_byte_order _ _ _ _ Ru),(Qze50.reached_byte_order _ _ _ _ Rp);reflexivity) (path_code _ _ Cs _ _ Rp) Gl Cur Fr Low Gap Path)as(hu & RuRows & Lu).
destruct(snapshot_startup_fields after post u frame msg rec (path_code _ _ Cs _ _ Rp) Gl Fr Cur Low Gap (proj1 Empty) Path Fields)as(L & F & A).
destruct Inputs as(ptr & Base & Fit & To & Target32 & CodeAt & _);rewrite CodeAt in CodeAtOpen;injection CodeAtOpen as <-.
destruct(launch_driver_table_path input ctxt s0 k lower u launch_exit frame bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Ru ltac:(lia) Eu Gu End)
as(en & mid & rv & head & done_ & result & StartAt & EntryFrame & Started & Head & HeadFrame & Drive & ExitFrame & StartTables).
assert(Choice:gas_cell u msg 168=Word(n2w 1) \/gas_cell u msg 104=Word ptr)by(now rewrite To in A).
exists u,en,mid,rv,head,done_,result,ptr;split;[exact Go|split;[exact Base|split;[exact Fit|split;[exact Gu|split;[exact L|split;[exact F|split;[exact Choice|split;[exact StartAt|split;[exact Started|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[exact(eq_trans Final ExitFrame)|]]]]]]]]]]]]].
pose proof(w2n_lt frame)as Fr64.
pose proof(snapshot_heap_words post u rec (path_code _ _ Cs _ _ Rp) Gl Cur Low ltac:(lia) Path)as HeapWord.
assert(Try:gas_cell u msg 168=Word(n2w 1) \/installed_index_miss u ptr).
{ destruct PostWord as[Off|Preserved].
- left;unfold gas_cell;rewrite HeapWord;[exact Off|rewrite frame_slot_offset;pose proof(proj1 Empty);change scratchStart with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia].
- right;apply(Test process_launch_tail u Ru);rewrite HeapWord;[exact Preserved|].
pose proof Gu as(hp & old & fresh & warm & _ & _ & Hi & Bf & Tf & Mf & Top & Hfirst & _);change(w2n heap_limit)with scratchStart in Hi;lia. }
assert(Q:quiet_system_message u frame).
{ destruct Choice as[Disabled|Address].
- destruct(gas_cell u msg 104)as[code]eqn:Code;exists msg,code;auto 8.
- exists msg,ptr;split;[exact L|split;[exact F|split;[exact Address|destruct Try;auto]]]. }
assert(EmptyPost:empty_word post)by exact(installed_frame_words input ctxt s0 k _ _ post(strlit "evm_empty") D Rp ltac:(cbn;auto)).
assert(Cpost:FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec))by now rewrite <-Gl.
destruct(Credit post (reached_trans _ _ _ _ _ _ Site Ready))as(RootCredit & Balance).
pose proof(proj1(proj2 RootCredit))as Cr;rewrite Cpost in Cr;injection Cr as <-.
pose proof(installed_frame_words input ctxt s0 k _ _ u(strlit "evm_empty") D Ru ltac:(cbn;auto))as EmptyU.
destruct(prepared_quiet_driver_credit post u en mid head frame rec rv fee (path_mapped _ _ _ _ Mstart Rp) EmptyU (path_mapped _ _ _ _ Mstart Ru) Fr Gap RootCredit Balance Path Q EntryFrame Started HeadFrame)as(_ & Budget & v & Meter & Max).
split;[exists fee,v;exact(conj Fee(conj Budget(conj Meter Max)))|].
pose proof(snapshot_stack post u frame rec (path_code _ _ Cs _ _ Rp) Fr Gap (conj Ev(conj Cpost(conj EmptyPost Placed))) Path)as StackU.
assert(Map:mapped start)by(split;[exact Cs|exact(declaration_domain guestAst _ s0 D)]).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite EntryFrame;exact(path_mapped _ _ _ _ Map Ru)).
assert(Se:startup_stack en frame rec)by(change(startup_stack(state_frame en)frame rec);now rewrite EntryFrame).
assert(Qe:quiet_system_message en frame)by(change(quiet_system_message(state_frame en)frame);now rewrite EntryFrame).
pose proof(quiet_start_stack en mid frame rec rv Me Fr Gap Se Qe Started)as Sm.
assert(Sh:startup_stack head frame rec)by(change(startup_stack(state_frame head)frame rec);now rewrite HeadFrame).
assert(Ge:active_message_tables en bs pl rows n bo arr tx log builder msg fence first_tab)by(change(active_message_tables(state_frame en)bs pl rows n bo arr tx log builder msg fence first_tab);now rewrite EntryFrame).
pose proof Group as(hp & _ & _ & _ & HpostIx & Al & Hi & _).
assert(Pu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Gl;exact HpostIx).
destruct(message_output_handles post u bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ip Group HpostIx Pu Al (conj(N.le_refl _)Hi) ltac:(now rewrite Gl) ltac:(now rewrite Gl) ltac:(now rewrite(proj2(path_mapped _ _ _ _ Map Ru)),(proj2(path_mapped _ _ _ _ Map Rp))) ltac:(now rewrite (Qze50.reached_byte_order _ _ _ _ Ru),(Qze50.reached_byte_order _ _ _ _ Rp)) ltac:(intros addr Lb _;apply HeapWord;change(w2n hp<=scratchStart)in Hi;lia))as(_ & Iu).
pose proof(lookup_handles_data u en bs pl rows n bo arr tx log builder msg fence first_tab Iu (f_equal (@memory_globals _) EntryFrame)(f_equal (@memaddrs _ _) EntryFrame)(f_equal (@be _ _) EntryFrame))as Ie.
pose proof(snapshot_height post u frame rec (path_code _ _ Cs _ _ Rp) Fr Gap Cpost Path)as SnapHeight.
assert(StartHeight:gas_cell en frame 16=Word(n2w 0))by(change(gas_cell(state_frame en)frame 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans SnapHeight PostHeight)).
pose proof(quiet_start_height en mid frame rec rv Me Fr Gap Se Qe Started)as MidHeight.
assert(HeadHeight:gas_cell head frame 16=Word(n2w 0))by(change(gas_cell(state_frame head)frame 16=Word(n2w 0));rewrite HeadFrame;exact(eq_trans MidHeight StartHeight)).
destruct Se as(Een & Cen & Ben & Pen).
destruct(quiet_start_child_rows en mid bs pl rows n bo arr tx log builder msg fence first_tab frame hu acc btab rec rv (seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ Ge) (child_access_rows_frame u en _ _ _ _ EntryFrame RuRows)(child_message_links_frame u en _ _ (f_equal (@memory _ _)EntryFrame)Lu) Me Ben Een Cen Fr Low Gap Qe Started)as(hm & Rmid & Lmid).
destruct(quiet_start_table_words en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started)as(Keys & Keep).
assert(Pen0:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);now rewrite EntryFrame).
assert(Pm:heap_ptr_at mid hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact Pen0).
pose proof(evaluate_invariants _ _ _ _ Started)as(Dom & _ & Byte & _).
destruct(message_output_handles en mid bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ie Ge Pen0 Pm Al (conj(N.le_refl _)Hi) (Keys (strlit "bs") ltac:(cbn;auto)) (Keys (strlit "ts") ltac:(cbn;auto)) Dom Byte)as(_ & Im).
{ intros addr H _;pose proof(proj1 Fr)as BaseFr;pose proof(proj1(proj2 Fr))as EndFr;change(w2n frame+280<=2965299200)in EndFr;change(w2n hp<=scratchStart)in Hi;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
split;[exact(lookup_handles_data mid head bs pl rows n bo arr tx log builder msg fence first_tab Im (f_equal (@memory_globals _) HeadFrame)(f_equal (@memaddrs _ _) HeadFrame)(f_equal (@be _ _) HeadFrame))|].
split.
{ exists rec,acc,btab;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Sh|]]]].
split;[exact(seed_runtime_message _ _ _ _ _ _ _ _ _ _ _ _ _ (StartTables Q))|split;[exists hm;exact(child_access_rows_frame mid head _ _ _ _ HeadFrame Rmid)|exact(child_message_links_frame mid head _ _ (f_equal (@memory _ _)HeadFrame)Lmid)]]. }
split;[exact HeadHeight|].
destruct(snapshot_at_start post u rec (path_code _ _ Cs _ _ Rp) Cpost Path)as(D24 & Ju).
assert(Jh:journal_matches head rec).
{
assert(Je:journal_matches en rec)by(change(journal_matches(state_frame en)rec);now rewrite EntryFrame).
pose proof(quiet_start_matches en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started Je)as Jm.
change(journal_matches(state_frame head)rec);now rewrite HeadFrame. }
split;[exists rec;exact(conj(proj1(proj2 Sh))Jh)|split].
{ rewrite Cpost in SavedCur;injection SavedCur as <-.
pose proof(snapshot_kind_at_start post u rec (path_code _ _ Cs _ _ Rp) Cpost Path)as Ku.
assert(Ke:gas_cell en rec 16=Word(n2w 0))by(change(gas_cell(state_frame en)rec 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans Ku SavedKind)).
assert(Km:gas_cell mid rec 16=Word(n2w 0)).
{ unfold gas_cell in *;rewrite Keep;[exact Ke|].
pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top.
split;[intros i Mem|];intro Bad;apply(f_equal w2n)in Bad.
- assert(i<=192)by(repeat destruct Mem as[<-|Mem];try contradiction;lia);rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mh:mapped head)by(change(mapped(state_frame head));rewrite HeadFrame;exact(mapped_preserved _ _ _ _ Started Me)).
apply(matched_root_fields head frame rec Mh Fr Low Gap).
- rewrite(proj2 Mh),<-(proj2(path_mapped _ _ _ _ Map Rp));exact D24.
- exact(proj1(proj2 Sh)).
- change(gas_cell(state_frame head)rec 16=Word(n2w 0));now rewrite HeadFrame.
- exact Jh. }
assert(TopFrame:w2n frame+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(MsgBound:w2n msg+176<=scratchStart).
{ destruct Group as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & Fm & Ft & _).
change(w2n hh<=scratchStart)in Limit;lia. }
assert(A32:w2n(msg+n2w 32)%w=w2n msg+32)by(apply frame_slot_offset;change scratchStart with 2952790016 in MsgBound;change(dimword 64)with 18446744073709551616;lia).
assert(B32:gas_cell u msg 32=Word ptr)by(unfold gas_cell;rewrite HeapWord by lia;exact(eq_trans Recipient32 Target32)).
assert(Two:gas_cell head frame 112=Word msg /\gas_cell head msg 32=Word ptr).
{ change(gas_cell(state_frame head)frame 112=Word msg /\gas_cell(state_frame head)msg 32=Word ptr);rewrite HeadFrame;change(gas_cell mid frame 112=Word msg /\gas_cell mid msg 32=Word ptr).
assert(LiveEn:gas_cell en frame 112=Word msg /\gas_cell en msg 32=Word ptr)by(change(gas_cell(state_frame en)frame 112=Word msg /\gas_cell(state_frame en)msg 32=Word ptr);rewrite EntryFrame;exact(conj L B32)).
unfold gas_cell;rewrite !Keep;[exact LiveEn| |];split.
- intros i I Bad;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia).
apply(f_equal w2n)in Bad;rewrite A32,frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite A32,frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Bad;assert(i<=192 /\ i<>112)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(proj1 Two)|split;[exact(proj2 Two)|]].
destruct Sh as(Eh & CurHead & Bh & Ph);exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]];exact(conj Eh(conj CurHead(conj Bh(conj Ph(StartTables Q))))).
Qed.
End Qz21d9.

Module Qz21da.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz21c3 Qz21d9 Qz1e Qzcb8 Qz1da Qz5d5 Qz54 Qz81 Qze1 Qze3 Qz5 Qz3 Qz3b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem beacon_head_operands input ctxt s0 k b sys fin rv lower bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->exists head,reached body sys driver head /\beacon_initial_operands head bs.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
destruct(beacon_tables_at_entry input ctxt s0 k b sys lower D Beacon System Frame Time U P)
as(bo & arr & pl & rows & n & bs1 & (_ & B & _) & _ & Run).
assert(E:globals sys=globals b)by exact(f_equal (@globals 64 _)Frame).
rewrite <-E,Bs in B;injection B as <-.
destruct(Run fin rv Exec Cut)
as(after & last & ev & msg & before & returned & out & tx & log & builder & fence & tab & (Order & Front) & Site & Child & Branch & Inc).
destruct Branch as(launch & en & mid & r & h & done_ & ret & target & Path & Base & End & _ & _ & _ & _ & _ & _ & Head & _ & _ & _ & _ & Ix & (rec & acc & store & Fr & Low & Gap & Stack & _) & Zero & _ & _ & Ptr & To & _).
exists h;split;[exact(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Head))|].
pose proof Ix as(((hp & _ & _ & _ & _ & _ & Max & _ & _ & _ & Room & Tab & _) & _) & _).
assert(Fit:w2n msg+40<=scratchStart)by(change(w2n hp<=scratchStart)in Max;clear -Max Room Tab;lia).
exists ev,rec,msg,target,pl,rows,n,bo,arr,tx,log,builder,fence,tab.
refine(conj Fr(conj Low(conj Gap(conj Fit(conj Ptr(conj To(conj _(conj _(conj Order(conj Front(conj(conj Stack Ix)_))))))))))).
- change(2701131776<=w2n target)in Base;lia.
- lia.
- unfold cell_nat;rewrite Zero;reflexivity.
Qed.
End Qz21da.

Module Qz21db.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz1ef9 Qz1c09 Qz21da Qz20c4 Qz1f31 Qzcb8 Qz8b7 Qzd4 Qz3 Qz17c Qz8b1 Qz18 Qz1da Qz2ac Qz5d5 Qzad2 Qze1 Qz81 Qz11c8 Qz54 Qze3 Qze97 Qz5 Qz670 Qz1e Qz142d Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Definition root_fields {F}(head s:state 64 F)msg:=
(forall ev,active_child s ev ->gas_cell s ev 112=panSem.Word msg) /\
gas_cell s msg 32=gas_cell head msg 32.

Theorem beacon_root_target input ctxt s0 k b sys fin rv lower bs head msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
reached body sys driver head ->
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->
exists target,gas_cell head msg 32=panSem.Word target /\ w2n target+20<=w2n bs /\ w2n msg+40<=scratchStart.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut At Slot.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(beacon_head_operands input ctxt s0 k b sys fin rv lower bs D Beacon System Frame Bs U P Exec Cut)as(h & Reach & Data).
assert(h=head)by exact(unique_system_driver sys h head (path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Beacon System)) Reach At);subst h.
destruct Data as(ev & rec & cm & target & pl & rows & n & bo & arr & tx & log & builder & fence & tab &
_ & _ & _ & Fit & Ptr & To & _ & End & _ & _ & (Stack & _) & _).
rewrite(Slot ev(proj1 Stack))in Ptr;injection Ptr as <-.
exists target;auto.
Qed.

Import HostMemory.
Section Root.
Variables head s:state 64 HostMemory.HostMemory.
Variables bs msg target:word 64.
Hypotheses (To:gas_cell head msg 32=panSem.Word target)(End:w2n target+20<=w2n bs)(Fit:w2n msg+40<=scratchStart).
Lemma root_self_ready tx:root_fields head s msg ->selfbalance_ready s bs tx.
Proof.
intros(Link & Same)ev A;exists msg,target;split;[exact Fit|split;[exact(Link ev A)|]].
split;[rewrite Same;exact To|now left].
Qed.






End Root.


(* A failed read premise must have a concrete changed word. An active
   nested frame may legitimately point to a different message. *)
Definition target_change (head x:state 64 HostMemory.HostMemory)msg:=
(exists ev,active_child x ev /\gas_cell x ev 112<>panSem.Word msg) \/
gas_cell x msg 32<>gas_cell head msg 32.

Lemma unchanged_target (head x:state 64 HostMemory.HostMemory)msg:
~target_change head x msg ->root_fields head x msg.
Proof.
intros No;split.
- intros ev Active;apply NNPP;intro Bad;apply No;left;exists ev;auto.
- apply NNPP;intro Bad;apply No;now right.
Qed.
End Qz21db.

Module Qz21dc.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qz1f3a Qz21c2 Qz21db Qzd4 Qz158 Qz8b1 Qz1ebf Qzeb3 Qzc0c Qze97 Qzc08 Qz6a5 Qz159 Qzd60 Qz129d Qz8c5 Qzebc.
Open Scope N_scope.

Definition unlinked_mark {F}(s:state 64 F)tx:Prop:=
exists spec hp row,
(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\
heap_ptr_at s hp /\represents_block_row s tx spec row /\reusable_instance_ready s hp row /\
~root_known_empty s(table_address row) /\~linked_or_empty s row.

Lemma missing_mark {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
~remaining_links s tx ->unlinked_mark s tx.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) Missing.
assert(Find:forall spec,(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) ->
~linked_transaction_field s tx spec ->unlinked_mark s tx).
{ intros spec Kind No.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & row & post & Eq & Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group row InRow))as Ready.
assert(Bad:~linked_or_empty s row).
{ intro Linked;apply No;exists hp,row;exact(conj Ptr(conj(proj2(proj1 Binding))(conj Ready Linked))). }
exists spec,hp,row;exact(conj Kind(conj Ptr(conj Binding(conj Ready(conj(fun E=>Bad(or_introl E))Bad))))). }
destruct(classic(linked_transaction_field s tx(Build_record_table 24 52 56 32)))as[H|H].
- exact(Find _ (or_intror eq_refl)(fun K=>Missing(conj H K))).
- exact(Find _ (or_introl eq_refl) H).
Qed.

Lemma root_target_location (head s:state 64 HostMemory.HostMemory) ev msg bs dst:
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
~target_change head s msg ->active_child s ev ->target_location s ev msg bs.
Proof.
intros To End Same Active.
destruct(unchanged_target head s msg Same)as(Ptr & Field).
exists msg,dst;refine(conj(Ptr ev Active)(conj(eq_trans Field To)(conj _ (or_introl eq_refl)))).
left;lia.
Qed.
End Qz21dc.

Module Qz21dd.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qz1f3a Qz21c2 Qz21db Qzd4 Qz158 Qz8b1 Qz1ebf Qzeb3 Qzc0c Qze97 Qzc08 Qz6a5 Qz159 Qzd60 Qz129d Qz8c5 Qzebc.
Import Qz21dc Qzed2 Qz670 Qzeed Qzf46 Qz2e5 Qz1b4 Qz1b3 Qz1da Qzf.
Import Qz55.
Open Scope N_scope.
Local Opaque evaluate.

Lemma mark_links_data {F}(x y:state 64 F) tx:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
remaining_links x tx ->remaining_links y tx.
Proof.
intros D M B (St & Cr);split;[exact(linked_transaction_field_data x y tx _ D M B St)|exact(linked_transaction_field_data x y tx _ D M B Cr)].
Qed.

Definition mark_damage {F}(x y:state 64 F) tx:Prop:=
exists spec hp row stop broken,
(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\
heap_ptr_at x hp /\gas_cell x tx(record_offset spec)=panSem.Word(table_address row) /\truncate_row x hp row /\
heap_ptr_at y stop /\represents_block_row y tx spec broken /\reusable_instance_ready y stop broken /\
~root_known_empty y(table_address broken) /\~linked_or_empty y broken /\
(gas_cell y tx(record_offset spec)<>gas_cell x tx(record_offset spec) \/
exists b len a,instance_segments row b len /\contained_word b len a /\memory y a<>memory x a).

Lemma locate_mark_damage {F}(x y:state 64 F)tx:
remaining_links x tx ->unlinked_mark y tx ->memaddrs y=memaddrs x ->be y=be x ->mark_damage x y tx.
Proof.
intros(St & Cr)(spec & stop & broken & Kind & End & Binding & Ready & Pop & Bad) Dom Byte.
assert(Old:linked_transaction_field x tx spec)by(destruct Kind as[->| ->];assumption).
destruct Old as(hp & row & H & Slot & Tr).
exists spec,hp,row,stop,broken;repeat first[assumption|split].
apply NNPP;intro None;apply Bad.
assert(Still:truncate_row y hp row).
{ refine(truncate_row_segments x y hp row Tr Dom Byte _).
intros b len a Seg Cell;apply NNPP;intro Diff;apply None;right;exists b,len,a;auto. }
assert(Same:gas_cell y tx(record_offset spec)=gas_cell x tx(record_offset spec))by(apply NNPP;intro Diff;apply None;now left).
rewrite Slot in Same.
pose proof(proj2(proj1 Binding))as Field;rewrite Same in Field;injection Field as Eq.
rewrite <-(reusable_address_unique y hp stop row broken(proj1 Still)Ready Eq);exact(proj2 Still).
Qed.

Section Trace.
Context {F:Type}(head:state 64 F)(tx:word 64).
Definition mark_loss (Filter:state 64 F->state 64 F->Prop) cut (C G:state 64 F->Prop):Prop:=
exists x y,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
remaining_links (dec_clock x) tx /\~remaining_links y tx /\mark_damage (dec_clock x) y tx /\Filter (dec_clock x) y.



End Trace.
End Qz21dd.

Module Qz21de.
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
Import Qz21dd Qz1f3a Qzd4 Qz1850 Qz1386 Qz4a Qz54 Qz55 Qzed2 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz129d Qz8c5 Qzeed Qzebc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




(* The root message and the two links not supplied by the journal. *)
Definition call_records {F}(s t:state 64 F) tx msg:Prop:=
gas_cell t msg 32=gas_cell s msg 32 /\(remaining_links s tx ->remaining_links t tx).

Lemma call_records_trans {F}(s u t:state 64 F)tx msg:
call_records s u tx msg ->call_records u t tx msg ->call_records s t tx msg.
Proof. intros(A & B)(C & D);exact(conj(eq_trans C A)(fun H=>D(B H))). Qed.

Lemma call_records_frame {F}(s t:state 64 F)tx msg:
state_frame t=state_frame s ->call_records s t tx msg.
Proof.
intros E;split;[exact(f_equal(fun x=>gas_cell x msg 32)E)|].
exact(mark_links_data s t tx(f_equal (@memory_globals _)E)(f_equal (@memaddrs _ _)E)(f_equal (@be _ _)E)).
Qed.

Definition call_mark (spec:record_table):Prop:=
spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8.

Lemma call_records_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
memaddrs t=memaddrs s ->be t=be s ->
gas_cell t msg 32=gas_cell s msg 32 ->
(forall spec,call_mark spec ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
(forall spec,call_mark spec ->forall hp r,heap_ptr_at s hp ->
gas_cell s tx(record_offset spec)=Word(table_address r) ->truncate_row s hp r ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
call_records s t tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) Dom Byte Field Slots Keep.
assert(Pass:forall spec,call_mark spec ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Kind(h & r & H & Slot & Tr).
pose proof(truncate_row_segments s t h r Tr Dom Byte (Keep spec Kind h r H Slot Tr))as Post.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite (Slots spec Kind),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group q I))as Ready.
pose proof(reusable_address_unique t h top r q (proj1 Post) Ready Same)as Id;subst q.
exists top,r;split;[exact Ptr|rewrite Slots by assumption;exact(conj Slot(conj Ready(proj2 Post)))]. }
split;[exact Field|intros(A & B);exact(conj(Pass _ (or_introl eq_refl) A)(Pass _ (or_intror eq_refl) B))].
Qed.

Lemma call_records_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
call_records s t tx msg.
Proof.
intros(h & old & fresh & warm & H & _ & _ & BT & TF & FM & Top & Fit & _ & _ & _ & Tx & _ & G & _) R Ptr Dom Byte Keep.
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(heap_fold s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s hp hp r q (proj1 Tr) (proj1(proj1 G q I)) Same)as Id;subst q.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia.
Qed.
End Qz21de.

Module Qz21df.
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
Import Qzd65 Qz21de Qzd4 Qz3 Qz1 Qz1665 Qz4a Qzd52 Qzdcd Qz18 Qzed2 Qze9a Qzefe Qze99 Qze97 Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.





(* Journal writers update one transaction table. Its siblings need the
   original node words even if insertion relocates the destination. *)
Lemma call_records_peer {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->(forall spec,call_mark spec ->record_offset sp<>record_offset spec) ->
gas_cell s tx(record_offset sp)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
call_records s t tx msg.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Post Sp Off Field M T Body.
destruct(row_binding_member _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s /\be t=be s /\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,instance_segments item c k ->segment_apart b len c k) ->
contained_word b len a ->memory t a=memory s a).
{ destruct Body as[(key & value & K & V & Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:apart_from (fun x n=>x=b /\n=len) item).
{ intros x nn c k (-> & ->);apply Apart. }
exact(reusable_set_segment s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(apart_as_segments _ _)A b len (conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(runtime_delete_writes s t item hp ret Ready(proj1 M)T Run).
intros(c & k & Seg & C);pose proof(Apart c k Seg);unfold contained_word,segment_apart in *;lia. }
destruct Effect as(D & B & Keep).
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>proj2(proj1 Group item In)b len c k Ob) Cell). }
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold gas_cell;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst r.
assert(Ne:table_address item<>table_address q).
{ rewrite map_app in ND;pose proof(proj1(nodup_app_inv _ _ ND))as Dist;rewrite map_app in Dist.
exact(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))sp spec _ _ Sp Member (Off spec Kind) Sl (proj1 Binding)). }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma call_records_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp next:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->w2n log+journal_bytes<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->journal_write_frame s t hp next log ->
call_records s t tx msg.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & _ & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _) Post Hp After D B W.
unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
refine(call_records_rows s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(row_binding_member _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(reusable_address_unique s h hp r q (proj1 Tr) (proj1(proj1 Group q I)) Same)as Id;subst r.
destruct(proj1(proj1 Group q I))as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(proj2(proj1 Group q I)log journal_bytes b len Own Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;apply W;lia.
Qed.
End Qz21df.

Module Qz21e0.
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
Import Qzd65 Qz21df Qzd4 Qz3 Qz1 Qz4a Qzd52 Qz18 Qz2ac Qz81 Qz54 Qze9a Qzdd3 Qzefe Qz16de Qz1382 Qze97 Qz129c Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma transaction_update_root {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->
((exists key value,has_word s(strlit "key")key /\has_word s(strlit "value")value /\
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros R Member Field M T Body.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec tab R Member Field)as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
subst tab.
destruct R as(h & _ & _ & _ & H & _ & _ & _ & _ & FM & Top & Fit & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))
by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(Lo & Size & End).
assert(Cell:contained_word fence(w2n first-w2n fence)(msg+n2w 32)%w).
{ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Body as[(key & value & K & V & Run)|Run].
- exact(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run fence _ _ Lo Size End
(proj1(apart_as_segments _ _)Apart _ _ Own)Cell).
- apply(runtime_delete_writes s t row hp ret Ready(proj1 M)T Run).
intros(x & k & Seg & C);pose proof(Apart _ _ x k Own Seg);unfold contained_word,segment_apart in *;lia.
Qed.

Lemma tx_jset_root {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret value
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
has_word s(strlit "value")value ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros Value Visit Run.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(returning_jset_writer_frame root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia) J Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & Te & Ke & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:heap_ptr_at en stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first).
{ apply(runtime_tables_across_journal s en bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
assert(Slot:gas_cell en tx(record_offset spec)=Word tab).
{ rewrite <-Field;unfold gas_cell;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(gas_cell(state_frame t)msg 32=gas_cell s msg 32);rewrite End.
refine(eq_trans (transaction_update_root en last bs pl rows n bo arr tx log builder msg fence first spec tab v
In Member Slot (path_mapped _ _ _ _ Map At) Te (or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval)))))) _).
exact(proj1(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp stop
Layout In Ptr After Domain Byte Frame)).
Qed.

Lemma tx_jdel_root {F} root (start s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first spec tab key ret
(Map:mapped start)
(Layout:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+journal_bytes<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
(Member:List.In spec tx_rows) (Field:gas_cell s tx(record_offset spec)=Word tab)
(T:has_word s(strlit "t")tab) (K:has_word s(strlit "key")key):
reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell s msg 32.
Proof.
intros Visit Run.
destruct(runtime_jdel_prepares_table_delete_frame root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(en & last & v & Seen & Eval & End & Live & Table & Key & Old & _ & hp & top & Ptr & _ & _ & _ & _ & _ & Dom & Byte & Frame)].
- exact(f_equal(fun z=>fst z (msg+n2w 32)%w)Early).
- change(gas_cell(state_frame t)msg 32=gas_cell s msg 32);rewrite End.
exact(eq_trans (transaction_update_root en last bs pl rows n bo arr tx log builder msg fence first spec tab v
Live Member (eq_trans(Old _ (transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen) Table (or_intror Eval))
(proj1(call_records_journal s en bs pl rows n bo arr tx log builder msg fence first hp top
Layout Live Ptr After Dom Byte Frame))).
Qed.
End Qz21e0.

Module Qz21e1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz137b Qz2ef Qz4f5 Qz1c6 Qz1c25 Qz1c0f Qz101e Qzd4 Qz3 Qz1262 Qz16a Qz1388 Qz1384 Qz1386 Qz1531 Qz1387 Qz4a Qzde Qz1270 Qz11ff Qzd52 Qz473 Qz18 Qzdf7 Qze89 Qz67 Qz123e Qz102a Qz1024 Qz31e Qz81 Qz21e0 Qze97 Qz5 Qz1238 Qz1010 Qz8f2 Qz6ac Qz6a5 Qz159 Qz8f Qz14fd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(Qz1024.params(strlit "jset"))(strlit "key")=Some One /\
sget(Qz1024.params(strlit "jset"))(strlit "value")=Some One /\
sget(Qz1024.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem owner_jcall_root {F}(u t:state 64 F) g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret:
owner_jcall u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
Qz81.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell u msg 32.
Proof.
intros(M & Ru & _ & J & Cap & Ts & row & rest & Row & ->) Before After Hg En Run.
destruct(jrow_entry u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab & T & Slot).
pose proof(Qz1238.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
set(s:=set_locals ls(dec_clock u))in *.
assert(Ms:mapped s)by(destruct M as(C & D);split;[exact C|exact D]).
pose proof(rt_same u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk & Sv & Dk).
destruct Hg as[->| ->].
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1384.jset_lookup)as ->.
destruct(So _ _ Sk)as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] & V & Shv);try discriminate Shv.
exact(tx_jset_root _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value
Ms Rs Before After J Cap Row Slot T K V (reached_root _ s) Run).
- pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1384.jdel_lookup)as ->.
destruct(So _ _ Dk)as([[key]| |] & K & Sh);try discriminate Sh.
exact(tx_jdel_root _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret
Ms Rs Before After J Cap Row Slot T K (reached_root _ s) Run).
Qed.
Theorem transient_journal_root {F}(e u:state 64 F) q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(function_body guestFn_set_transient_storage)e q u ->calls_here q g args ->g=strlit "jset" \/g=strlit "jdel" ->
Qz81.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell u msg 32.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow.
pose proof(set_transient_jcall e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:evm_quiet_fn g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return u t g args b ls rt r (proj1(proj1 Owner)) Quiet Enter Run Flow)
as(ret & ->).
exact(owner_jcall_root u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret
Owner Before After Kind Enter Run).
Qed.
Definition journal_tail_root {F}(e:state 64 F)(msg:word 64):=
forall u t g args ret,
lreach transient_body e (panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell u msg 32.

Lemma transient_root_tail {F}(e:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->journal_tail_root e msg.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz81.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
exact(transient_journal_root e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z
M R Before After J Cap Sk Order So L (conj eq_refl eq_refl) Kind En Body Logic.I).
Qed.
Theorem transient_root {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
gas_cell t msg 32=gas_cell e msg 32.
Proof.
intros M R Before After J Cap Sk Order So Run.
set(a:=(msg+n2w 32)%w).
change(memory t a=memory e a).
pose proof(transient_root_tail e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
assert(Off:w2n a=w2n msg+32)by(unfold a;rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Past:w2n(block_key_address bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz11ff.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & _).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
pose proof(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest)as Keep.
unfold gas_cell in Keep;fold a in Keep;rewrite Keep.
destruct(store_eval_frame _ _ _ _ E5)as(_ & _ & _ & Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[lia|].
change(w2n h+8*4<dimword 64);rewrite limit_val in Lim;change(dimword 64)with 18446744073709551616;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_root {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz81.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell y msg 32.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(Qz1238.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(transient_root _ t bs pl rows n bo arr tx log builder msg fence first ret
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run).
Qed.
End Qz21e1.

Module Qz21e2.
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
Import Qz47f Qze6b Qz4f5 Qz1d06 Qz1bf8 Qz1c48 Qz1c24 Qz1c27 Qz1c26 Qzd4 Qz3 Qz1 Qz1d10 Qz2ee Qz3c9 Qz1899 Qz188a Qz152d Qz1387 Qz1528 Qz1a9 Qz4a Qzde Qz1c23 Qz23 Qz1aac Qz1aad Qzd52 Qz473 Qz1aff Qz1019 Qz1ef3 Qz18 Qzdf7 Qz1aee Qz2c Qz2ac Qz10 Qz81 Qzf19 Qz54 Qz55 Qz1d07 Qz1483 Qz165f Qz5 Qz1c5c Qz1010 Qz1e Qzc Qz1895 Qz8f2 Qz6ac Qze63 Qz4f.
Import Qz1ef4 Qz21e1 Qze97.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.

(* The caller supplies the handler effect. Both dispatcher exits, including
   the EvmErr handler, then preserve the observed word. *)
Lemma routed_target_cell {F} main(start a out:state 64 F)ev rec op addr name body:
(exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->
FLOOKUP guest_table name=Some([], (body,One)) ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
(forall h y r,reached main start body h ->
state_frame h=state_frame a ->evaluate(body,h)=(r,y) ->finish_or_error r ->
cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intros Route Lookup Site Fetch M Fe Gap Low Hand Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,state_frame y=state_frame x ->cellP x ev rec addr(memory a addr) ->cellP y ev rec addr(memory a addr)).
{ intros x y SF St;exact(cellP_data x y ev rec addr _ (f_equal (@memory_globals _) SF) St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn Route Lookup (proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(((Ez & Cz & Bz & Sz) & _) & _ & Same).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(_ & Keep).
rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same.
Qed.

Lemma simple_target_cell {F} main(start a out:state 64 F)ev rec op addr:
List.In op simple_ops ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
handler_outside ev rec addr ->
(forall h y r,reached main start (function_body(simple_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl op),h)=(r,y) ->finish_or_error r ->
cellP y ev rec addr(memory a addr)) ->
evaluate(frame_dispatch_call,a)=(None,out) ->memory out addr=memory a addr.
Proof.
intro Byte;exact(routed_target_cell main start a out ev rec op addr _ _ (simple_route op Byte)(simple_fn op Byte)).
Qed.

Theorem transient_target_body {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=w2n rec ->executing_stack_state h ev rec ->
evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
w2n kb+32<=w2n bs ->
kept_class ev rec addr ->cellP h ev rec addr(memory h addr) ->
(w2n rec<=w2n addr \/addr=(msg+n2w 32)%w) ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & Top & FitM & _).
assert(Off:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(LowWord:w2n(msg+n2w 32)%w+8<=scratchStart)by
(pose proof R as(p & _ & _ & _ & _ & _ & Lim & _ & _ & _ & Size & End & _);change(w2n p<=scratchStart)in Lim;lia).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At Current En Body Flow.
exact(packet_stack_writer _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W (vs & VsArgs & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(executing_stack_high_keys x z ev rec Fr Gap ltac:(intros;now rewrite G) High (proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(high_cell_step x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
assert(Away:w2n kb+32<=w2n(msg+n2w 32)%w)by lia.
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(Words (msg+n2w 32)%w (or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a (N.le_trans _ _ _ Lo Addr)). }
pose proof(executing_stack_high_keys x z ev rec Fr Gap
(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body) High (proj1 Current))as Stack.
destruct Mode as[A|Eq];[exact(high_cell_step x z ev rec addr _ Fr Gap A Current Stack High)|subst addr].
exact(below_cell z ev rec _ _ LowWord Stack
(eq_trans(tstore_site_root h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow)(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem transient_observe input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->
frame_record ev ->w2n rec+104<=w2n ev ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(addr=(ev+n2w 112)%w \/addr=(msg+n2w 32)%w) ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof R as(hp & old & fresh & warm & _ & _ & Lim & BFit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site (reached_root _ _))as(b & B & Sk).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(executing_stack_floor s ev rec St)as Low.
assert(Cells:kept_class ev rec addr /\handler_outside ev rec addr /\cellP s ev rec addr(memory s addr)).
{ destruct Mode as[->| ->];[exact(target_slot s ev rec Fr Gap St)|].
apply below_slot;[exact Fr|exact Gap|exact St|].
change(w2n heap_limit)with scratchStart in Lim;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Cells as(Clear & Hand & Live).
refine(simple_target_cell _ start s t ev rec 93 _ ltac:(cbn;tauto) Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(runtime_msg_state_frame s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(Hst:executing_stack_state h ev rec)by exact(executing_stack_data s h ev rec (f_equal (@memory_globals _) E) St).
rewrite <-(f_equal (@memory _ _) E:memory h=memory s).
refine(transient_target_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit) Ready (proj1(proj1 Hst)) Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia) Clear _ _);try now rewrite G.
- rewrite(f_equal (@memory _ _) E:memory h=memory s);exact(cellP_data s h ev rec addr _ (f_equal (@memory_globals _) E) Live).
- destruct Mode as[->|Same];[left|now right].
pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem transient_target input ctxt s0 k (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->
frame_record ev ->w2n rec+104<=w2n ev ->transient_journal s ev rec ->gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros D start Site Fetch Run St Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & R & Before & After & J & Cap).
exact(transient_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first _
D Site Fetch Run St Fr Gap R Before After J Cap (or_introl eq_refl)).
Qed.
End Qz21e2.

Module Qz21e3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1c28 Qz3 Qz17c Qz1d10 Qz188a Qz1a9 Qzde Qz127b Qz23 Qz6ad Qz1aac Qz1aad Qz1bef Qz1d08 Qzf21 Qz18 Qz2ac Qz8eb Qz81 Qz54 Qz55 Qze3 Qz5 Qz1d12 Qz1e Qz8f2 Qz6ac.
Import Qz1c2b Qz21e2 Qz1d07 Qz1c5c Qz1899 Qzd4 Qz473.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example load_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Definition storage_read_frames(s:S)(ev rec:word 64):=forall h,
reached frame_dispatch_call s(function_body guestFn_op_sload)h ->state_frame h=state_frame s ->
forall bs pl rows n bo arr tx log builder msg fence first a b,
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev.

Theorem storage_load_target input ctxt s0 k (s t:S) ev rec bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
storage_read_frames s ev rec ->qbb s ev rec t /\gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros D start Site Fetch Run St Buf Fr Gap L Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Handler:forall h z r,reached frame_dispatch_call s(function_body guestFn_op_sload)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_sload,h)=(r,z) ->finish_or_error r ->
qbb s ev rec z /\gas_cell z ev 112=gas_cell s ev 112).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
assert(Live:qbb s ev rec h)by exact(qbb_frame s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf)).
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
assert(All:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u A;pose proof(reached_trans _ _ _ _ _ _ At A)as R.
destruct(initialized_dispatch_storage_key input ctxt s0 k s p u D Site R)as(block & B & K).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as <-;exact K. }
assert(KeyH:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb)).
{ rewrite(f_equal (@globals _ _) E:globals h=globals s);exact Key. }
pose proof(sload_light h z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mh Rh
(proj1(proj1(proj1(proj1 Live)))) Fr Gap KeyH ltac:(change sourceBase with 2701131776 in Lo;lia) Space All Order
(Frames h At E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)
(conj(conj(proj1(proj1 Live))(fun addr _=>eq_refl))(proj2 Live)) Body Flow)as(((Stack & Obs) & Bz) & Slot).
split;[|unfold gas_cell;rewrite <-(f_equal memory E:memory h=memory s);exact Slot].
refine(conj(conj Stack _)Bz).
intros addr W;rewrite(Obs addr W);exact(proj2(proj1 Live)addr W).
}
split.
- refine(simple_dispatch_handler s t ev rec 84 ltac:(cbn;tauto) Fetch Ms Fr Gap St Buf _ Run).
intros h At E Mh I z r Body Good;exact(proj1(Handler h z r At E Body Good)).
- destruct(target_slot s ev rec Fr Gap St)as(_ & Hand & _).
refine(simple_target_cell frame_dispatch_call s s t ev rec 84 _ ltac:(cbn;tauto) (reached_root _ _) Fetch Ms Fr Gap (executing_stack_floor s ev rec St) Hand _ Run).
intros h z r At E Body Good.
destruct(Handler h z r At E Body Good)as(((Stack & Obs) & Bz) & Slot).
destruct(target_slot z ev rec Fr Gap Stack)as(_ & _ & Cells).
unfold gas_cell in Slot;now rewrite <-Slot.
Qed.
End Qz21e3.

Module Qz21e4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1eea Qz1d25 Qz1d26 Qz3 Qz1eef Qz1ef0 Qz1ef1 Qz450 Qz1899 Qz188a Qz1a9 Qz23 Qz21e3 Qz18 Qz5d5 Qze1 Qz81 Qz8b8 Qze3 Qz5 Qz1e.
Import Qz54.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition dispatch_cache lower (s:S)(ev rec:word 64):=forall h,
reached frame_dispatch_call s(function_body guestFn_op_sload)h ->state_frame h=state_frame s ->cache_at_sload h lower.

Theorem dispatch_cache_frames input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->evaluate(frame_dispatch_call,s)=(None,t) ->
lower<=clock t ->executing_stack_state s ev rec ->dispatch_cache lower s ev rec ->storage_read_frames s ev rec.
Proof.
intros D start U P Sys Run Time Live Cache h Body E bs pl rows n bo arr tx log builder msg fence first a b L.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs0 & Ts & _).
rewrite(dispatch_block_same s h _ (path_code _ _ (proj1 M) _ _ Sys) Body)in Bs0.
assert(EndTime:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P (Cache h Body E))as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ EndTime (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec Live)(dispatch_reads_from_trie input ctxt s0 k s x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec Live) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(dispatch_read_frames input ctxt s0 k s _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
exact Frames.
Qed.
End Qz21e4.

Module Qz21e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qz1c28 Qz3 Qz17c Qz1d10 Qz188a Qz1a9 Qzde Qz127b Qz23 Qz6ad Qz1aac Qz1aad Qz1bef Qz1d08 Qzf21 Qz18 Qz2ac Qz8eb Qz81 Qz54 Qz55 Qze3 Qz5 Qz1d12 Qz1e Qz8f2 Qz6ac.
Import Qz1eee Qz21e4 Qz1eef Qz1f08 Qz20c8 Qz5d5 Qze1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition load_cache_head(start s:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first a b,
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b /\
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first.

Theorem dispatch_cache_of_head input ctxt s0 k (s t:S) ev rec lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->evaluate(frame_dispatch_call,s)=(None,t) ->
lower<=clock t ->executing_stack_state s ev rec ->frame_record ev ->
load_cache_head start s ev rec ->dispatch_cache lower s ev rec.
Proof.
intros D start U P Site Run Time St Fr (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & a & b & L & Head) h At E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain _ _ _ D)]).
pose proof(proj1 L)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & Lo & Al & B & Key & Space).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(linked_driver_same_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_equal (@memory_globals _) E)
(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)L)as Rh.
destruct(initialized_dispatch_storage_key input ctxt s0 k s _ _ D Site At)as(block & B & Sk).
rewrite(dispatch_block_same s h _ (proj1 Ms) At),Bs in B;injection B as <-.
assert(G:globals h=globals s)by exact(f_equal (@globals _ _) E).
assert(TimeS:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(rewrite Run;exact Time).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
refine(dispatch_cache_from_mark input ctxt s0 k s h lower D M Site At TimeS U P _).
refine(sload_world_from_get start h bs pl rows n bo arr tx log builder msg fence first Mh Order _).
refine(get_from_cache_head start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Rh _ Fr _
ltac:(change sourceBase with 2701131776 in Lo;lia) Space Sk Order _).
- rewrite G;exact(proj1(proj1 St)).
- rewrite G;exact Key.
- rewrite E;exact Head.
Qed.
End Qz21e5.

Module Qz21e6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qze6b Qz1597 Qz4c4 Qze68 Qzd4 Qz3 Qz2ec Qz1885 Qz1889 Qz4a Qzde Qz2c8 Qz4c0 Qzf24 Qz17b Qz8b1 Qz473 Qz477 Qz18 Qz2c Qze6a Qz8b6 Qzf23 Qz4b7 Qze6f Qz2ac Qz4c6 Qze93 Qz31e Qz81 Qz479 Qz55 Qze66 Qz5 Qz4b5 Qz190 Qz173.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
(* The output offsets 72 and 80 require the full 104-byte exclusion from
   bank_excludes_record. The 64-byte link prefix alone does not suffice. *)
Theorem saved_push_cells {F}(s t:state 64 F) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->w2n rec+104<=w2n ev ->placed_stack s ev ->
bank_excludes_record s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall off,off<=96 ->gas_cell t rec off=gas_cell s rec off.
Proof.
intros M Fr Ev Gap (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & High & Hptr & Bottom & Floor & Ordered & Top)
(b & c & cursor & B' & C' & T & Ceiling & Side) Width Run Flow off Small.
rewrite B in B';injection B' as <-;rewrite Cap in C';injection C' as <-.
rewrite Hptr in T;injection T as <-.
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo & Hi & Al);assert(Fr:frame_record ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:away_stack_fields ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run a).
* unfold outside_interval;destruct Side;[right|left];lia.
* apply Free;cbn;auto.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) a ltac:(lia) Free).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Definition saved_observation(ev rec a:word 64):=(exists off,off<=96 /\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma saved_outside ev rec a:w2n rec+104<=w2n ev ->saved_observation ev rec a ->outside_live_frame ev a.
Proof.
intros Gap [(off & L & ->)|Hi];[left;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma saved_writer_cell {F} stmt (s:state 64 F) ev rec a value:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec /\memory x a=value) site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At (Words & Old) Enter Body Good.
split;[exact(executing_stack_writer stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply separated_live_slot;[exact(saved_outside ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(frame_slots_separate p en ev _ _ a (proj1 Mx) Ex (slot_globals_checked _ _ Globals)
(slot_calls_checked _ _ Calls) Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(run_memory_cell p en a (proj1 Mx) Safe (p,en)(reached_root _ _)(Qz17b.checked_callee _ _ _ _ _ _ (proj1 Mx) Enter) o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Qz4b5.stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr Ex ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ex Read Body)as(_ & _ & K);exact(K a (Away 16 ltac:(lia))).
+ exact(f_equal (fun d=>fst d a)(pop_exception_memory en z tag ex (proj1 Mx) Body)).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;destruct Watch as[(off & Small & ->)|High].
+ exact(saved_push_cells en z ev rec o Mx Fr Ex Gap St Bank Width Body Good off Small).
+ exact(push_above_frame en z ev o Mx Fr Ex St Width Body Good a High).
Qed.

Theorem saved_phrase_cells {F}stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_words s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
forall a,saved_observation ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>executing_stack_words x ev rec /\memory x a=memory s a).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B ((Stack & Bank & Record) & Old);split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0076.Qz1885.same_record x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(saved_writer_cell stmt s ev rec a (memory s a) M Fr Gap Watch) M fuel) M stmt Check s r t (reached_root _ _) (conj Live eq_refl) Run Flow)).
Qed.
End Qz21e6.

Module Qz21e7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qze6b Qz4f5 Qz21e6 Qzd4 Qz2ee Qz3c9 Qz188a Qz1889 Qz1a9 Qz4a Qzde Qzf31 Qz8c Qz473 Qz1ae8 Qzf33 Qz1582 Qz1aff Qz477 Qz18 Qz2c Qze6a Qz4b7 Qz2ac Qz10 Qz81 Qz479 Qz55 Qz5 Qzf2f Qzc Qze63.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Definition saved_word {F}(x:state 64 F) ev rec a v:=
executing_stack_words x ev rec /\memory x a=v.
Lemma saved_word_data {F}(x y:state 64 F)ev rec a v:
memory_globals y=memory_globals x ->saved_word x ev rec a v ->saved_word y ev rec a v.
Proof.
intros Eq(W & Old);split;[exact(executing_stack_data x y ev rec Eq W)|now rewrite(f_equal fst Eq:memory y=memory x)].
Qed.

Theorem saved_jump_body {F} conditional(s t:state 64 F)ev rec a v r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->
saved_word s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->saved_word t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>saved_word x ev rec a v).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(saved_word_data x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Old);pose proof W as((Ev & _) & _).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(bounded_store_effect _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
pose proof(bank_pc_store x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fields:forall i,8<=i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|].
rewrite(store_word_other x y _ _ _ res A Width E a Out);exact Old.
+ intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct L as(W & Keep).
split;[exact(executing_stack_phrase q x y ev rec 2 res Old Mx Fr (proj1 W)(proj1(proj2 W))(proj2(proj2 W)) E Good)|].
exact(eq_trans(saved_phrase_cells q x y ev rec 2 res Old Mx Fr Gap W E Good a Cls)Keep).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(saved_word_data x z ev rec a v Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(saved_writer_cell(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

(* A classified cell outside the pc word and the handler fields is kept across a jump dispatch (normal or caught). *)
Theorem saved_jump_cell {F} conditional(s t:state 64 F)ev rec a:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->handler_outside ev rec a ->
saved_word s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->saved_word z ev rec a(memory s a)).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>saved_word x ev rec a(memory s a))r Route Look eq_refl M
(fun x y=>saved_word_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(saved_jump_body conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);
destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t(n2w(jump_byte conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
End Qz21e7.

Module Qz21e8.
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
Import Qze6b Qz21e7 Qz21e6 Qz1afc Qzf34 Qz1af7 Qze68 Qz3 Qzed Qz2ee Qz3c9 Qz1889 Qz1a9 Qzde Qz23 Qz473 Qz1582 Qz477 Qz18 Qz2c Qze6a Qz2ac Qz10 Qz476 Qz81 Qz479 Qz55 Qz165f Qz5 Qz1aeb Qz1e Qzc Qz1595 Qze63.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

(* The CALLDATALOAD body keeps a classified scratch cell. *)
Lemma saved_phrase {F} stmt (s t:state 64 F) ev rec fuel r a v:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
saved_observation ev rec a ->saved_word s ev rec a v ->evaluate(stmt,s)=(r,t) ->launch_flow r ->saved_word t ev rec a v.
Proof.
intros Check M Fr Gap Watch (Live & Old) Run Flow.
split;[exact(executing_stack_phrase stmt s t ev rec fuel r Check M Fr (proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Run Flow)|].
exact(eq_trans(saved_phrase_cells stmt s t ev rec fuel r Check M Fr Gap Live Run Flow a Watch)Old).
Qed.
Lemma saved_calldata_body input ctxt s0 k ev rec a v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->scratchStart<=w2n a ->
preserves_phrase Qz1e.entry_call start(fun x=>saved_word x ev rec a v)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>saved_word x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y)by(intros x y E;exact(saved_word_data x y ev rec a v E)).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase Qz1e.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(saved_phrase p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Old).
split;[exact(proj1(scratch_frame_bank x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|].
- rewrite K by exact Sa;exact Old. }
apply preserves_bound_call;[exact Same| |].
- apply(saved_writer_cell _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[] eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(saved_phrase calldata_push_end u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good ||contradiction)).
Qed.

(* A nullary-routed opcode whose body keeps a classified cell keeps it across the dispatch (normal or caught). *)
Theorem saved_nullary_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec(op:word 64) f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase Qz1e.entry_call start(fun x=>saved_word x ev rec a(memory s a))body ->
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->saved_word s ev rec a(memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->saved_word z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:Qz81.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached Qz1e.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>saved_word x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>saved_word_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
End Qz21e8.

Module Qz21e9.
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
Import Qze6b Qz21e8 Qz21e7 Qz21e6 Qze68 Qzd4 Qz3 Qz3c9 Qz1a9 Qz4a Qzde Qz127b Qz1aff Qz477 Qz18 Qz1b06 Qz1b11 Qz1b07 Qz2c Qze6a Qz4b7 Qz1ac1 Qz1b1e Qz1ac2 Qz31e Qz81 Qz479 Qz5 Qz1e Qz63.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.


(* Reconstruct bank separation from the executing state after each helper. *)
Definition saved_slot (ev rec a:word 64):=w2n rec<=w2n a /\ w2n a+8<=w2n rec+104 /\
exists i,i<=96 /\ a=(rec+n2w i)%w.

Lemma saved_slot_apart {F}(x:state 64 F) ev rec a v:
saved_slot ev rec a ->saved_word x ev rec a v ->cellP x ev rec a v.
Proof.
intros(L & H & _)(W & Old);split;[exact W|split;[|exact Old]].
destruct(proj1(proj2 W))as(b & c & top & B & C & _ & _ & Side).
intros b' c' B' C';rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;lia.
Qed.
Lemma saved_slot_writer {F} stmt (s:state 64 F) ev rec a v:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Fr Gap Slot site f args Check Here x p ls rt o z Visit (Words & _ & Old) Enter Run Good.
apply(saved_slot_apart z ev rec a v Slot).
exact(saved_writer_cell stmt s ev rec a v M Fr Gap (or_introl(proj2(proj2 Slot))) site f args Check Here
x p ls rt o z Visit (conj Words Old) Enter Run Good).
Qed.
Lemma saved_slot_phrase {F}stmt(s t:state 64 F)ev rec fuel r a v:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
saved_slot ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->launch_flow r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Slot(W & _ & Old)Run Flow.
apply(saved_slot_apart t ev rec a v Slot).
exact(saved_phrase stmt s t ev rec fuel r a v Check M Fr Gap (or_introl(proj2(proj2 Slot))) (conj W Old) Run Flow).
Qed.

Lemma saved_mload_cell_run {F}(e y:state 64 F) ev rec a v o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->cellP e ev rec a v ->
evaluate(function_body guestFn_op_mload,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(mload_body_rule e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(saved_slot_writer root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[] eq_refl Here).
- intros x args p ls rt o' u Mx(W & Ba & Old)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(memory_charge_invocation x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
assert(N64:a<>(ev+n2w 64)%w)by(intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_ & Hi & _);lia).
assert(N184:a<>(ev+n2w 184)%w)by(intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_ & Hi & _);lia).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+ intros b0 c0 B0 C0;rewrite(charge_slot x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(charge_slot x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+ rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(saved_slot_phrase mload_after_charge x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.
Theorem saved_mload_dispatch_cell {F}(s t:state 64 F) ev rec a:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct mload_route as(Route & Fn).
apply(nullary_cell_run s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(saved_mload_cell_run (set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 81)))) y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.
Lemma saved_output_cell_run {F}(start e y:state 64 F)(rev:bool) ev rec a v o:
panSem.code start=guest_table ->reached Qz1e.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a) ->
placed_frame_buffer e ev ->guest_arenas e ->cellP e ev rec a v ->
evaluate(output_body rev,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Run Flow.
refine(output_body_rule start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(saved_slot_writer _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->gas_cell z ev q=gas_cell u ev q).
{ intros q Q;unfold gas_cell;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z K Px;exact(out_kept_cell x z ev rec a v Fr Gap Out K Px).
Qed.
Theorem saved_output_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool) ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a) ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Out Buf Arena Live Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(nullary_cell_in input ctxt s0 k s t ev rec(n2w(output_byte rev))(output_name rev)(output_body rev)a D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(saved_output_cell_run start _ y rev ev rec a(memory s a)o Cs Inside M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Body Flow).
Qed.
End Qz21e9.

Module Qz21ea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzc08 Qz670 Qz159 Qzd4 Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qze97 Qzed2.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1ba Qzd52 Qzdcb.
Import Qz1833 Qz1684 Qzf0d Qzd60 Qz1837.
Import Qz2011 Qz1466 Qz200f Qz1f4a Qz1729 Qz167f Qz46d Qz18 Qzd65 Qz1683.
Import Qz5 Qz54.
Local Opaque evaluate guest_table.
Import Qz1efa Qz184e Qz1f1e Qz1f0a Qz1c09 Qz1c13 Qz8b7 Qz182f Qz20f7 Qz1f39 Qz1f31 Qz184b Qz3ab Qz18 Qz17c Qz889.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R := (fun s prior=>rollback_live_p s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Local Abbreviation Rows := (fun s L=>floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Lemma registered_replay_rows prior :
R y prior ->pointer_floor lo prior ->
exists L,Rows y L /\ (forall r,List.In r L ->registered_storage_table prior(table_address r)).
Proof.
intros State Floor.
pose proof State as(rn & rows0 & Key & Cap & Dir & Hist & RM & OH & Ext & Cover).
destruct(registered_sublist prior rows0)as(L & I).
exists L;split.
2:{ intros q InL;exact(proj2(proj1(I q) InL)). }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each & Pair) & Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+ intros q Hit;exact(Each q(Sub q Hit)).
+ intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+ intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q & Hit & Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.

Lemma registered_replay prior:
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(epilogue_call,x)=(None,y) ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Run Rm.
destruct(epilogue_exit x y(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
+ exact(rollback_live_p_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+ apply(rollback_live_p_frame w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(rollback_live_p_frame x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.

Lemma replay_protected_region prior owns b len:
R x prior ->runtime_tables_owning x bs tx msg fence first owns ->owns b len ->
group_pass x y log ->
(forall h q,heap_ptr_at x h ->reusable_instance_ready x h q ->registered_storage_table prior(table_address q) ->
forall c k,instance_segments q c k ->segment_apart b len c k) ->
(forall a,contained_word b len a ->memory y a=memory x a) /\
(forall h q,heap_ptr_at y h ->reusable_instance_ready y h q ->registered_storage_table prior(table_address q) ->
forall c k,instance_segments q c k ->segment_apart b len c k).
Proof.
intros Rm Rt O Pass Clear.
assert(Sep:journal_separated x tx log b len).
{ intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn & inners & N & _ & (_ & outer & _ & _ & _ & Id & (_ & (_ & SlotO) & _) & _) & Hist & _).
rewrite Name in N;injection N as <-.
destruct(Hist i Lt)as(t & key & val & Sl & _ & _ & Known);rewrite Slot in Sl;injection Sl as <-.
destruct Known as[(off & Io & _ & Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ d m S).
}
pose proof(tracked_from_live x bs pl rows n bo arr tx log address builder msg fence first prior owns b len
(registered_storage_table prior) Rm Rt O Sep (fun _ T=>T) Clear)as G.
destruct Rt as(h & os & fs & ws & Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds b len O)as(Lo & Size & Fit).
assert(FitAll:forall u,heap_ptr_at x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold heap_ptr_at in Ph,Hu;rewrite Ph in Hu;injection Hu as <-;exact Fit. }
destruct(Pass b len _ Lo Size FitAll G)as(Next & Keep).
split;[exact Keep|]. intros hp r;exact(tracked_apart y log b len _ hp r Next).
Qed.
End Replay.

Import Qz1f38 Qz1f34 Qzc0d.
Import Parameters.
Theorem storage_epilogue {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
evaluate(epilogue_call,x)=(None,y) ->epilogue_protected x y ->group_pass x y log ->
preserves_reservations x y bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
exists ws item,live_cache x ws item /\live_cache y ws item /\cache_locations pl bs msg item.
Proof.
intros M Low Before After Ord Run (_ & _ & Dom & Mono) Pass Preserve
(ws & item & L & Work & PW & Placed & Loc & C & Gap & prior & (rn & State) & Floor).
pose (builder:=BuilderKeyBuffer buf).
pose (owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:rollback_live_p x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)
by(exists rn,L;exact State).
assert(Reg:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes)
by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(registered_replay x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia) Ord Low Reg Before After Run Rx)as Ry.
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
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
refine(cache_regions_frame x y hp stop ws item Cache Grow _ Dom Byte _).
+ exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run).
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
End Qz21ea.

Module Qz21eb.
Import Qz4f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz1ef9 Qz1c09 Qz20c9 Qz20b0 Qz2064 Qz20c8 Qz20d5 Qz8b7 Qz3 Qzf3d Qz46d Qz17c Qz46e Qz1 Qz138d Qz1a9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz472 Qzf46 Qz1321 Qzf Qz18 Qzf42 Qz1da Qz2e5 Qz2ac Qz40 Qz15af Qze93 Qze1 Qz81 Qz11c8 Qz54 Qz1742 Qz173a Qze3 Qz138e Qz5 Qz670 Qz1e Qz159 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz205e Qz1afe Qz20f7 Qz1f39 Qz1c13 Qz1c32 Qz1682 Qzd52 Qz189e Qz1594.

Import Qz46c Qz8f Qz2ee Qz3c8 Qz2c2 Qz15af Qz5 Qz18 Qz1576 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz182c Qz107e Qz8b1.
Import Qz1729 Qz1684 Qz1736 Qz8b7 Qzd52.
Import Qzdde Qz21a8.
Lemma storage_catch {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->driver_stack_placed t ->evaluate(child_catch,s)=(None,t) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Ms Stack Run Storage.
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
assert(J:forall key,List.In key Qz1682.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(storage_layout_frame start u (set_locals(locals s)u) bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl).
destruct(storage_layout_frame start s en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Storage)
as(ws & item & Ls & Work & PW & Placed & Loc & Cx & SepL & Rows).
clear A. pose proof Cx as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in P;rewrite H in P;injection P;auto).
subst h.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory en a)by(intros;apply Words;change(w2n heap_limit)with scratchStart in Max;lia).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|unfold catalog_opcode_keys,table_global_keys;cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab en u ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cx Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(rows_heap_step en u hp hp bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;unfold catalog_opcode_keys,table_global_keys;cbn;tauto|apply Keys;unfold catalog_opcode_keys,table_global_keys;cbn;tauto|exact D|exact B|exact W]. }
split.
+ exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(cache_regions_frame en u hp hp ws item R (N.le_refl _) _ D B _).
* set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key (strlit "ws") allow _ (exception_fn,en)(proj1 Ms) _ _ _ Body);vm_compute;reflexivity.
* intros c len q Seg Fit;apply W.
pose proof(cache_regions_fit en hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame en u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
* apply Keys;unfold catalog_opcode_keys,table_global_keys;cbn;tauto.
* apply Keys;unfold catalog_opcode_keys,table_global_keys;cbn;tauto.
* intros q Cell;apply W;exact(lookup_layout_below en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Layout q Cell).
Qed.
End Qz21eb.

Module Qz21ec.
Import Qz54 Qz1 Qz8b1 Qz81 Qz494 Qz48c.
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
Import Qz5 Qzde Qz18 Qz378 Qzf0c Qz133e Qz1305 Qz127b Qz182c Qz1596 Qz8b7 Qz1f45 Qz12c1 Qzd4 Qz3 Qz204e Qz1f46 Qz204f Qz487 Qzf2 Qz1311 Qz325 Qz1981 Qz1376 Qz1364 Qze93 Qz181c Qz181f Qz1576 Qzdde Qz107e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz21a9 Qz1f39 Qzd52 Qz148 Qz2b2.
Theorem storage_message_arms {F}(head s t:state 64 F) child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
startup_stack s child rec ->frame_link s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->suspended_operand_stack s parent ->frame_record parent ->
scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->placed_frame_buffer s parent ->holds(suspended_output parent rec)(memory s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->C s ->
(forall u,state_frame u=state_frame(switch_parent s parent previous) ->
reached finish_body s finish_dispatch u ->active_child u parent ->has_word u(strlit "kind")kind ->
has_word u(strlit "child")child ->has_word u(strlit "msg")message ->mapped u ->G u ->C u ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->reserved_chain u bs tx msg fence first [(parent,previous)] ->
full_packet u parent previous ->log_above u parent fence ->
forall p v o,(p=failed_message_arm \/ p=returned_message_arm) ->reached finish_body s p u ->
evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->C v) ->C t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
intros Layout Before After Cs Arms.
refine(storage_message_finish initial bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After
s t child rec parent previous kind message result M Cs Stack Link Kind Fr Flow Run _).
intros u Frame At Ev Ki Ch Ms Off Size Mu Lu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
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
- intros p0 r [E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:full_packet u parent previous).
{ apply(full_packet_frame s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low (h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:log_above u parent fence)by(unfold log_above,gas_cell;rewrite Mem;exact Floor).
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu (parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs) Fu)as Sites.
split;[exact(Arms u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok)|].
intro Eq;subst o.
exact(beacon_output_range head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm).
Qed.
End Qz21ec.

Module Qz21ed.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c09 Qz1682 Qz20f7 Qz1c32 Qz1f39 Qz21a9 Qz8b7 Qzd4 Qz492 Qz2b5 Qz713 Qz1317 Qz131b Qz2b4 Qzde Qz131f Qz1305 Qzd52 Qz477 Qz1321 Qz18 Qz1326 Qz494 Qze67 Qz48c Qz1327 Qz1b6a Qz5 Qz670 Qz1577 Qz159 Qzddd Qz1331 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.


Import Qz1c09 Qz1682 Qz20f7 Qz1c32 Qz1f39 Qz21a9 Qz8b7 Qzd4 Qz492 Qz2b5 Qz713 Qz1317 Qz131b Qz2b4 Qzde Qz131f Qz1305 Qzd52 Qz477 Qz1321 Qz18 Qz1326 Qz494 Qze67 Qz48c Qz1327 Qz1b6a Qz5 Qz670 Qz1577 Qz159 Qzddd Qz1331 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1c09 Qz1682 Qz20f7 Qz1c32 Qz1f39 Qz21a9 Qz8b7 Qzd4 Qz492 Qz2b5 Qz713 Qz1317 Qz131b Qz2b4 Qzde Qz131f Qz1305 Qzd52 Qz477 Qz1321 Qz18 Qz1326 Qz494 Qze67 Qz48c Qz1327 Qz1b6a Qz5 Qz670 Qz1577 Qz159 Qzddd Qz1331 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.
Section ReturnStorage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma storage_heap_frame (a b:state 64 F) hp stop:
table_heap_frame a b hp stop ->
(forall k,List.In k (strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
Layout a ->Layout b.
Proof.
intros Frame Keep (ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
pose proof Frame as[Ptr Hb Align Span BG TG D B W].
pose proof C as((h & H & A & Cap & L & R) & KeyAway & BufAway & ptr & old & fresh & warm & Lay & Sep).
pose proof Lay as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr;auto).
assert(ptr=hp)by(unfold heap_ptr_at in Ptr;rewrite P in Ptr;injection Ptr;auto).
subst h ptr.
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab a b ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
exact(rows_heap_step a b hp stop bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo Ls Rows Frame
(fun k I=>Keep k (or_intror I)) Before After). }
split.
+ exists stop;refine(conj Hb(conj Align(conj (proj2 Span)(conj L _)))).
refine(cache_regions_frame a b hp stop ws item R (proj1 Span) _ D B _).
* apply Keep;now left.
* intros c len q Seg Fit;apply W.
pose proof(cache_regions_fit a hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists stop,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame a b bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Hb Align Span BG TG D B _).
intros q Cell;apply W;exact(lookup_layout_below a bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay q Cell).
Qed.

Lemma storage_retdata (s t:state 64 F) ev rec:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
Layout s ->Layout t.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(storage_heap_frame s t hp top _ _ Ls).
2:{ intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8) message_set_retdata _ s t _ (proj1 M) Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply scratch_frame_slot_disjoint;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n heap_limit)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & _ & _ & _ & _ & Keep).
exact(Keep a (or_introl Bound) Sep).
Qed.

Theorem storage_message_result (s t:state 64 F) p ev rec r:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->Layout s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Layout t.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(u & SetData & Push).
pose proof(storage_retdata s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (or_introl Zero) SetData)as(Iu & Vu).
assert(Flow':launch_flow r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(stack_phrase_catalog_footprint (message_result_push p) u t ev rec 1 r (message_result_push_check p Q)
Mu Fr (proj1 Iu) Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
apply(storage_high_frame start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t D B);[|exact Low|exact GU].
intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8)(message_result_push p) _ u t _ (proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.
End ReturnStorage.
End Qz21ed.

Module Qz21ee.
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
Import Qzd65 Qz184c Qz184f Qz1837 Qzef6 Qzf0c Qz3 Qz2b5 Qz1 Qz1569 Qz1386 Qz184e Qzde Qzd52 Qz18 Qz1b41 Qz10 Qzed2 Qz1829 Qz5 Qz670 Qzc08 Qzc Qz159 Qzd60.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.

Lemma access_rollback_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L child bound account storage ret:
mapped s ->w2n log+journal_bytes<=w2n tx ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Ch Fr Access Links Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)s)as(k & Work).
destruct(owned_access_rollback s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Work)
as(_ & Own & Keep & _ & hp & o & f & Initial & Cold).
pose proof Initial as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bind & _ & Gr0 & _).
assert(Mutable:mutable_cells s t tx hp).
{ intros off r I Slot R b len a Seg Cell.
destruct(journal_mutable_spec off I)as(spec & Tin & _ & Eq);subst off.
destruct(row_binding_member s tx _ _ spec Bind Tin)as(pre & q & post & E & ((_ & Sl) & _)).
assert(Iq:List.In q(o++f))by(apply in_or_app;right;rewrite E;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr0 q(in_or_app _ _ _(or_introl Iq))))(proj1 R));congruence).
subst q;apply Cold;do 3 right;exists r,b,len;auto. }
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact H).
pose proof(N.le_refl(w2n hp))as Grow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp hp RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t hp top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(group_owners_weaken t hp _ O _ (fun b len Own=>or_introl Own) Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name _;apply Keys.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End Qz21ee.

Module Qz21ef.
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
Import Qz21ee Qz1f0a Qz1c09 Qz20f7 Qz1f39 Qz21a8 Qz21a9 Qz8b7 Qzef6 Qzf0c Qz48b Qz3 Qz2b5 Qz1 Qzf18 Qz131b Qzde Qz8b1 Qzd52 Qz18 Qze67 Qz48c Qz1b41 Qz10 Qz54 Qz5 Qz670 Qzc Qz159.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.


Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma access_layout_body (s t:state 64 F) child bound account storage ret:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Run (ws & item & L & Work & PW & Placed & Loc & C & Gap & Rows).
pose (O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(source_work_total statement_steps (function_body guestFn_rollback_child_access)s)as(k & Debit).
destruct(owned_access_rollback s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)
as(_ & Own & Keep & _).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
pose proof(proj1 C)as(_ & _ & _ & _ & Base & _);unfold sourceBase in Base.
intros a A B;apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;left;right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _
(proj1(proj2 C))(proj1(proj2(proj2 C))) Own).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(proj1 C)as(hp & H & A & Cap & Low & R).
exists hp;split;[unfold heap_ptr_at;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(cache_regions_frame s t hp hp ws item R (N.le_refl _) (Keys _) D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).
- exact(access_rollback_rows s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
child bound account storage ret M After Rows Ch Fr Access Links Run).
Qed.

Lemma access_layout_call (s t:state 64 F) child bound account storage:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s bound child account storage ->child_message_links s child msg ->
evaluate(rollback_child_call,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Move:forall a b:state 64 F,state_frame b=state_frame a ->Layout a ->Layout b).
{ intros a b;apply(storage_layout_frame start a b bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
apply(Move last (set_locals(locals s)last) eq_refl).
exact(access_layout_body en last child bound account storage ret M Name Fr
(child_access_rows_frame s en bound child account storage eq_refl Access) Links Body (Move s en eq_refl L)).
Qed.

Lemma storage_failed_accounting (s t:state 64 F) ev:
mapped s ->active_child s ev ->frame_record ev ->evaluate(failed_accounting,s)=(None,t) ->
Layout s ->Layout t.
Proof.
intros M Ev Fr Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(storage_high_frame start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t D B).
- intros k I;refine(full_globals_sound k _ (preserves_key_sound k 8)failed_accounting _ s t _ (proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
- intros a Bound;apply(failed_accounting_frame s t ev None(proj1 M)Ev Run).
intros i I;apply scratch_frame_slot_disjoint;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia].
Qed.
End Storage.
End Qz21ef.

Module Qz21f0.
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
Import Qz1f39 Qz21ed Qz21ef Qz8b7 Qzef6 Qzf0c Qzd4 Qz492 Qz1333 Qz1 Qz131b Qz4a Qzde Qz8b1 Qz127b Qz1305 Qzd52 Qz133e Qz18 Qz48c Qz10 Qz5 Qzc Qz1347 Qzebc Qz1331.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import alignment.

Theorem storage_failed_arm {F}(start s u t:state 64 F) child parent previous r bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->active_child s child ->
frame_record parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
child_message_links s parent msg ->
mapped u ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->
gas_cell u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->C u ->
evaluate(failed_message_arm,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->C t.
Proof.
intros builder C BL LT Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Cu Run Flow.
assert(Valid:valid_return_buffer u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(cleanup_step_then rollback_child_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) Run Flow)as(a & Roll & After).
destruct(source_work_total statement_steps rollback_child_call u)as(k & W).
destruct(switched_access_rollback s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(mapped_preserved _ _ _ _ Roll M)as Ma.
destruct(cleanup_step_then child_merge_call _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Ma) After Flow)as(b & Merge & Next).
destruct(cleanup_step_then refund_if_charged _ _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma)) Next Flow)as(c & Refund & End).
assert(Account:evaluate(failed_accounting,a)=(None,c)).
{ unfold failed_accounting;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(failed_accounting_index a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(accounting_valid_buffer a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr (proj1(proj1 Ia)) Va Account)as Vc.
pose proof(mapped_preserved _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:gas_cell c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->gas_cell c parent i=gas_cell u parent i).
{ intros i I;unfold gas_cell;rewrite(failed_accounting_frame a c parent None (proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold active_child in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:child_access_rows u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold child_access_rows;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(truncate_row_data s u bound x Mem Dom Be Ra)(conj(truncate_row_data s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(access_layout_call start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
u a child bound x y M Name Fc Ru (child_message_links_frame s u child msg Mem Links) Roll Cu)as Ca.
pose proof(storage_failed_accounting start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
a c parent Ma Act Fr Account Ca)as Cc.
exact(storage_message_result start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT
c t failed_message_result parent previous r (or_introl eq_refl) Mc Fr Ic FC Cc End Flow).
Qed.
End Qz21f0.

Module Qz21f1.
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
Import Qz1f45 Qz1f46 Qz1 Qz2b2 Qz1f4a Qzde Qz1376 Qz1305 Qz1323 Qz18 Qze67 Qz135a Qz1350 Qz1364 Qz1353 Qz1981 Qz5 Qz135b Qz134d Qz486.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem protected_success_word {F}(u t:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
forall hp old fresh warm,indexed_lookup_layout u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
evaluate(incorporate_success_call,u)=(None,t) ->
forall q, (beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence q \/
(w2n q+8<=w2n hp /\forall b len,packet_allocations u parent b len ->w2n q+8<=w2n b \/w2n b+len<=w2n q)) ->
memory t q=memory u q.
Proof.
intros C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Run q Q.
set(Extra:=fun a:word 64=>w2n a+8<=w2n hp /\forall b len,packet_allocations u parent b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
set(R:=fun a=>beacon_success_cells bs tx msg ((old++fresh)++warm)parent fence a \/Extra a).
assert(Sites:owned_merge_log u parent R /\repayment_union_sites u R).
{ refine(protected_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Extra R (fun _ H=>H) (fun _ H=>proj1 H) _ _).
- intros l data cap Slot Data Cap Fit Low a (_ & Away).
apply(Away data (8*cap));right;exists l,cap;auto 8.
- intros b len Seg a (_ & Away);apply(Away b len);now left. }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
pose proof(success_layout_away u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a [[B|B]|[B _]];[exact(parent_log_band u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia|now left]. }
assert(Away:forall a,R a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a [[[Read| ->]|Low]|[Low _]].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all: change(w2n hp<=scratchStart)in Limit;
split;[intros i J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|lia]|
apply scratch_frame_slot_disjoint;[exact Fr|lia|lia]]. }
exact(success_call_owned_log_frame u t parent child hp R M Fr Gap (proj1(proj1 I)) Ch Ptr Limit Band
(or_introl(or_introl(or_intror eq_refl))) Away (proj1 Sites)(proj2 Sites) Run q Q).
Qed.
End Qz21f1.

Module Qz21f2.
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
Import Qzd65 Qz1c09 Qz1c13 Qz1f38 Qz20b4 Qz20f7 Qz1f31 Qz1f1e Qz1f39 Qz1f46 Qz21f1 Qz8b7 Qzd4 Qz2b5 Qz1 Qz2b2 Qz156a Qz1386 Qz184e Qz1f4a Qzde Qz1376 Qz1305 Qzd52 Qz1ba Qz1321 Qz18 Qz1364 Qz11c8 Qz1981 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz134c Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzd65 Qz1c09 Qz1c13 Qz1f38 Qz20b4 Qz20f7 Qz1f31 Qz1f1e Qz1f39 Qz1f46 Qz21f1 Qz8b7 Qzd4 Qz2b5 Qz1 Qz2b2 Qz156a Qz1386 Qz184e Qz1f4a Qzde Qz1376 Qz1305 Qzd52 Qz1ba Qz1321 Qz18 Qz1364 Qz11c8 Qz1981 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz134c Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Lemma success_rows_post {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,log_row_cell bs tx msg log (L++(old++fresh)++warm) a ->memory t a=memory s a) ->
heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep Pt At Span.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r & b & len & I & Seg & Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r (in_or_app _ _ _(or_intror I)) b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(cold_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:reusable_instance_group t stop(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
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

Definition packet_storage_layout {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb :=
exists ws item L,witness_cache_after_workspaces start ws /\w2n pl+64<=w2n ws /\
cache_placed s ws bs /\cache_locations pl bs msg item /\
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L /\
apart_from(packet_allocations s parent)item /\
(forall r,List.In r L ->apart_from(packet_allocations s parent)r).

Theorem storage_success {F}(start s t:state 64 F) child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
mapped s ->frame_record parent ->w2n child+280<=w2n parent ->has_word s(strlit "child")child ->
indexed_stack_state s parent previous bs pl rows n bo arr tx log builder msg fence first ->
reserved_chain s bs tx msg fence first [(parent,previous)] ->full_packet s parent previous ->
parent_log_owned s parent bs pl rows n bo arr tx log builder msg fence first ->log_above s parent fence ->
w2n log+journal_bytes<=w2n tx ->
packet_storage_layout start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(incorporate_success_call,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After
(ws & item & L & Work & PW & Placed & Loc & Prefix & Gap & Rows & ItemAway & RowAway) E.
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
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
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold segment_apart in Clear;lia. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
refine(success_rows_post s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L
Rows Lay After Dom Byte _ (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) _ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a [[B|[T|[Msg|(r & b & len & I & S & W)]]]|J].
+ apply Early;unfold contained_word in B;lia.
+ apply Early;unfold contained_word in T;lia.
+ apply LK;right;right;now left.
+ apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base & Width & Wide & Rep) & _).
exact(Protected r (RowAway r Inner)b len a S W(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len S)))).
+ apply Early;unfold contained_word in J;lia. }
split.
+ destruct Cache as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp top ws item C0 (proj1 Span) (Keys _ (or_introl eq_refl)) Dom Byte _).
intros b len a [(-> & ->)|Seg] Cell.
* pose proof Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
pose proof C0 as(_ & (_ & Slot) & _ & Earlier & _).
unfold gas_cell in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold contained_word in Cell;lia.
* exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(cache_regions_fit s hp ws item Low C0 b len(or_intror Seg))))).
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte LK).
Qed.
End Qz21f2.

Module Qz21f3.
Import Qzd4.
Import asm.
Import Qz6f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz133c Qz1ef9 Qz1c09 Qz20c9 Qz20b0 Qz2064 Qz20c8 Qz20d5 Qz8b7 Qz3 Qzf3d Qz46d Qz17c Qz46e Qz1 Qz138d Qz1a9 Qz1b3 Qz1b4 Qzde Qz1b0 Qz472 Qzf46 Qz1321 Qzf Qz18 Qzf42 Qz1da Qz2e5 Qz2ac Qz40 Qz15af Qze93 Qze1 Qz81 Qz11c8 Qz54 Qz1742 Qz173a Qze3 Qz138e Qz5 Qz670 Qz1e Qz159 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz205e Qz1afe Qz20f7 Qz1f39 Qz1c13 Qz1c32 Qz1682 Qzd52 Qz189e Qz1594.

Import Qz5 Qz1 Qzde Qz18 Qz81 Qz4a Qz8b1 Qz378 Qz17a Qz48c Qzf0c Qz133e Qz1305 Qz127b Qz2b5 Qz2b4 Qz1314 Qz2c8 Qz17b Qz1f43 Qz182c Qz1596 Qz1576 Qz107e Qz8b7.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qzddd Qzdde Qz487 Qz1ba Qz4f.
Import Qz200f Qz1f4a Qz184e Qz1377 Qz21a9 Qzed2 Qzc08 Qze97.
Lemma switch_packet_live {F}(a b:state 64 F)parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
state_frame b=state_frame(switch_parent a parent previous) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
packet_live a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
packet_live b b parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Eq Before After Live.
destruct(packet_live_rows a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)
as(L & Rows & Clear).
assert(Mem:memory b=memory a)by exact(f_equal (@memory _ _) Eq).
assert(Keep:forall k,List.In k storage_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k).
{ intros k InK;rewrite(f_equal (@globals _ _) Eq : globals b=globals(switch_parent a parent previous)).
unfold switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold storage_keys,table_global_keys,rollback_counter_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Keys:forall k,List.In k table_global_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)
by(intros k I;apply Keep;right;apply in_or_app;now left).
assert(Post:floored_rows b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
{ pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & wm & Ptr & Al & Max & _) & _) & _).
refine(rows_heap_step a b hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys;[exact Ptr|cbn;tauto]|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact(f_equal (@memaddrs _ _) Eq)|exact(f_equal (@be _ _) Eq)|intros;now rewrite Mem].
- intros k I;apply Keep;right;apply in_or_app;now right. }
destruct Post as(prior & (rn & State) & Low).
exists prior;split;[exists rn,L;exact State|split;[exact Low|]].
intros hp r P R Reg.
destruct State as(_ & _ & _ & _ & (top & os & fs & wm & Lay) & _ & Ext & Cv).
destruct(Cv _ Reg)as(q & J & Addr).
pose proof(proj1(proj1(proj1(Ext top os fs wm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
assert(q=r)by exact(reusable_address_unique b top hp q r Q R Addr);subst q.
intros base len c k Alloc;apply(Clear r J base len c k).
unfold packet_allocations,relocated_segment,gas_cell in *;now rewrite Mem in Alloc.
Qed.
End Qz21f3.

Module Qz21f4.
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
Import Qzd65 Qz1c09 Qz1c13 Qz1f38 Qz20b4 Qz20f7 Qz1f31 Qz1f1e Qz1f39 Qz1f46 Qz21f1 Qz8b7 Qzd4 Qz2b5 Qz1 Qz2b2 Qz156a Qz1386 Qz184e Qz1f4a Qzde Qz1376 Qz1305 Qzd52 Qz1ba Qz1321 Qz18 Qz1364 Qz11c8 Qz1981 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz134c Qz159 Qz4f.
Open Scope N_scope.
Import Qz21f2 Qz1f41 Qz21ea Qz200f Qz1683 Qz1684 Qzed2 Qz1466 Qzf0d.
Lemma packet_storage_meet {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
(forall ws item,cache_placed s ws bs ->cache_locations pl bs msg item ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
apart_from(packet_allocations s parent)item) ->
packet_storage_layout start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder (ws & item & L & Work & PW & Pl & Loc & C & Gap & prior & (rn & State) & Floor)
(other & Live & _ & Clear) Sep.
destruct(intersect_storage s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L State)) Live)as(small & Meet & Spec).
assert(Low:pointer_floor lo small)by(intros p R;exact(Floor p(proj1(proj1(Spec p)R)))).
destruct(registered_replay_rows s bs pl rows n bo arr tx log address builder msg fence first lo small Meet Low)
as(L' & Rows & Only).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (top & os & fs & wm & Layout) & _ & ExtY & _) & _).
pose proof(proj1(proj1(ExtY top os fs wm Layout)))as Each.
exists ws,item,L';refine(conj Work(conj PW(conj Pl(conj Loc(conj C(conj _(conj Rows(conj (Sep ws item Pl Loc C) _)))))))).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r & I & Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
destruct State as(_ & _ & _ & _ & _ & _ & Ext & Cv).
destruct(Cv _ (proj1(proj1(Spec _)(Only r I))))as(q & J & Eq).
pose proof(proj1(proj1(proj1(Ext top os fs wm Layout))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(Each r(in_or_app _ _ _(or_introl I))))as R.
assert(q=r)by exact(reusable_address_unique s top top q r Q R Eq);subst q.
apply(Gap b len c k);[do 7 right;exists r;auto|exact S].
- intros r I;exact(Clear top r(proj1 Layout)(proj1(Each r(in_or_app _ _ _(or_introl I))))
(proj2(proj1(Spec _)(Only r I)))).
Qed.
End Qz21f4.

Module Qz21f5.
Import Qz131b.
Import Qz54 Qz1 Qz8b1 Qz81 Qz494 Qz48c.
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
Import Qz5 Qzde Qz18 Qz378 Qzf0c Qz133e Qz1305 Qz127b Qz182c Qz1596 Qz8b7 Qz1f45 Qz12c1 Qzd4 Qz3 Qz204e Qz1f46 Qz204f Qz487 Qzf2 Qz1311 Qz325 Qz1981 Qz1376 Qz1364 Qze93 Qz181c Qz181f Qz1576 Qzdde Qz107e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz21a9 Qz1f39 Qzd52 Qz148 Qz2b2.
Import Qz204b Qz21ec Qz21f0 Qz21ed Qz1f47 Qz2b4 Qz134d Qz492.
Import Qz21f2 Qz1f4a.
Import Qz21f3 Qz21f4 Qz200f Qzc08 Qz1f38 Qz1f31 Qz1c13.
Section Child.
Context {F:Type}(initial head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb.

Definition storage_incorporation (s:state 64 F):Prop:=
forall child rec parent previous kind message,
startup_stack s child rec ->frame_link s rec parent previous kind message ->kind<>n2w 2 ->
w2n child+280<=w2n parent ->frame_record parent ->reserved_log s bs tx msg fence first parent ->
forall u,state_frame u=state_frame(switch_parent s parent previous) ->
reached finish_body s incorporate_success_call u ->active_child u parent ->has_word u(strlit "child")child ->
mapped u ->G u ->C u ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer u parent ->reserved_chain u bs tx msg fence first [(parent,previous)] ->
full_packet u parent previous ->log_above u parent fence ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->
forall c,evaluate(incorporate_success_call,u)=(None,c) ->
forall ws item,cache_placed u ws bs ->cache_locations pl bs msg item ->
cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first ->
~apart_from(packet_allocations u parent)item ->C c.

Theorem storage_message_entry (s t:state 64 F) result:
mapped s ->G s ->C s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_message_entry bs pl rows n bo arr tx log buf msg fence first s ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(function_body guestFn_finish_child,s)=(Some result,t) ->
(forall rec parent,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->memory s rec=panSem.Word parent ->
packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (w2n packet+96)) ->
storage_incorporation s ->C t.
Proof.
intros M Gs Cs BL LT Pl Bo (Joint & child & rec & parent & previous & kind & message & Stack & Link & Kind &
Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & Floor & Rlog) Flow Run Live Merge.
refine(storage_message_arms head s t child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb
M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo Chain Pk Logs Floor Flow Run BL LT Cs _).
intros u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal (@memaddrs _ _) Frame).
assert(Mem:memory u=memory s)by exact(f_equal (@memory _ _) Frame).
assert(Byte:be u=be s)by exact(f_equal (@be _ _) Frame).
assert(Zero:gas_cell u parent 216=Word(n2w 0))by(unfold gas_cell;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(storage_failed_arm initial s u v child parent previous o bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
BL LT Joint (proj1 Stack) Fr Low Gap Parent Mu Ch Iu Bu Zero ltac:(now rewrite Mem,Dom,Byte) Lu Arm Ok).
- unfold returned_message_arm in Arm,Site.
destruct(cleanup_step_then incorporate_success_call cleanup_result _ _ _ ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 Mu) Arm Ok)as(c & Succ & End).
pose proof(parent_log_owned_same s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as LogsU.
assert(Lc:C c).
{ destruct(classic(C c))as[Done|Bad];[exact Done|].
pose proof(switch_packet_live s u parent previous bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first
(w2n packet+96) Frame BL LT (Live rec parent (proj1(proj2 Stack)) (proj1 Link)))as Safe.
assert(Layout:packet_storage_layout initial u parent bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb).
{ refine(packet_storage_meet initial u parent bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Lu Safe _).
intros ws item Placed Loc Prefix;apply NNPP;intro Conflict;apply Bad.
exact(Merge child rec parent previous kind message Stack Link Kind Above Fr Rlog u Frame
(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) Ev Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ ws item Placed Loc Prefix Conflict). }
exact(storage_success initial u c child parent previous bs pl rows n bo arr tx log buf address msg fence first
(w2n packet+96) kb Mu Fr Above Ch Iu Cu Pu LogsU Fu LT Layout Succ). }
pose proof(beacon_success_sites u child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu LogsU Fu)as Sites.
destruct(beacon_success_merge head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(ZeroC:gas_cell c parent 216=Word(n2w 0))by(rewrite Fields by(unfold success_parent_fields;cbn;tauto);exact Zero).
exact(storage_message_result initial bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb BL LT
c v cleanup_result parent previous o (or_intror eq_refl) (mapped_preserved _ _ _ _ Succ Mu) Fr Ic ZeroC Lc End Ok).
Qed.
End Child.
End Qz21f5.

Module Qz21f6.
Import Qze93 Qz55.
Import Qz3d1.
Import Qz2010 Qz2012 Qz200f.
Import Qz2019 Qz1713.
Import Qz2011.
Import Qz1833.
Import Qz1838.
Import Qz1be6.
Import Qz182f.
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
Import Qz5 Qz18 Qz182c Qz8b7 Qz3 Qz325 Qz1576 Qzdde.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzf0d Qz204b Qz1f4d Qzd4 Qz184b Qz1736 Qzd52 Qz2050 Qz54 Qz81 Qz2044 Qz150a Qz46c Qz1b3 Qz46d Qz1727 Qz2e4 Qz17c Qz15af Qz1 Qz464 Qz1bc.
Import Qz205a Qz1f39 Qz21a8 Qz21ea Qz21eb.
Import Qz21f5 Qz205f Qz2060 Qz20b0 Qz1739 Qz1f47 Qzf0c Qzf2 Qz1596 Qz378 Qz133e.
Import Qzd65 Qz21aa.
Section StorageFinish.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start (F:=F).
Let Layout := (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb).
Definition storage_parent_fields (x:state 64 F):Prop:=
forall child rec parent previous kind message rest,
current_chain x child rec ((parent,previous)::rest) ->
frame_link x rec parent previous kind message ->kind<>n2w 2 ->
child_message_links x parent msg /\holds(suspended_output parent rec)(memory x) /\
reserved_log x bs tx msg fence first parent.

Definition storage_child_exit (x y:state 64 F):Prop:=
forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->
eval ep kind_test=Some(ValWord(n2w 0)) ->reached frame_finish_select x child_arm ep ->
evaluate(child_arm,ep)=(None,y) ->state_frame en=state_frame ep ->reached child_arm ep Qz325.finish_body en ->
mapped en ->G en ->Layout en ->epilogue_protected x en ->
((exists rv,result=panSem.Return rv /\state_frame y=state_frame z) \/
(exists exn,result=Exception(strlit "EvmErr")exn /\exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u)) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->
Layout z \/
(storage_parent_fields x /\
(forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->gas_cell en ptr 16=panSem.Word(n2w 2) ->Layout z) /\
(beacon_message_entry bs pl rows n bo arr tx log buf msg fence first en ->
(exists child rec parent prev rest,current_chain x child rec ((parent,prev)::rest) /\parked_cache_overlap x parent msg) ->
storage_incorporation start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb en)).

Theorem storage_finish (x y:state 64 F):
mapped x ->G x ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->has_word x(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,x)=(None,y) ->~has_word y(strlit "go")(n2w 0) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(exists pre,state_frame x=state_frame(dec_clock pre) /\clock x<=clock pre /\
separated_head start bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) pre /\
banked_buffer_head start pre /\
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre)) ->
driver_stack_placed y ->Layout x ->storage_child_exit x y ->Layout y.
Proof.
intros M Gx Lx Fit Before After Low Addr Done Run Go Pl Bo (pre & X & Cut & Sep & Buffer & Joint) Stack Cx Child.
destruct(finish_branches_root x y Done Run)as(ep & _ & Epi & [(Stop & _)|(Test & At & Arm)]);[contradiction|].
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(storage_epilogue start x ep bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
M Low Before After Addr Epi High Pass Pres Cx)as(Ce & ws & item & Old & New & Loc).
pose proof(mapped_preserved _ _ _ _ Epi M)as Me.
destruct(beacon_child_exit ep y Me Arm)as(en & z & Same & Visit & Exit).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Same;exact Me).
pose proof(epilogue_trans x ep en High(epilogue_frame ep en Same))as Hentry.
assert(Move:forall a b:state 64 F,state_frame b=state_frame a ->Layout a ->Layout b).
{ intros a b;apply(storage_layout_frame start a b bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After). }
assert(Cen:Layout en)by exact(Move ep en Same Ce).
assert(Body:forall result,
((exists rv,result=panSem.Return rv /\state_frame y=state_frame z) \/
(exists exn,result=Exception(strlit "EvmErr")exn /\exists h u,state_frame h=state_frame z /\
evaluate(child_catch,h)=(None,u) /\state_frame y=state_frame u)) ->
evaluate(Qz325.finish_body,en)=(Some result,z) ->Layout z).
{ intros result Flow Eval.
destruct(Child ep en z result Epi Test At Arm Same Visit Men Gen Cen Hentry Flow Eval)as[Direct|(Fields & Create & Msg)];[exact Direct|].
pose proof(selected_buffer start pre x X Cut Buffer)as Bank.
destruct(separated_selection start start pre x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96)
X Bank Sep)as(Head & _ & All).
assert(Saved:saved_head_fields bs pl rows n bo arr tx log buf msg fence first x address (w2n packet+96)).
{ split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L & O & R).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(replay_trans x ep en bs tx msg Replay(replay_frame ep en bs tx msg Same))as Ext.
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(preserve_reservations_trans x ep en bs tx msg fence first Pres(preserve_reservations_frame ep en bs tx msg fence first Same))as Reservations.
pose proof(undo_words_frame x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:packet_seed bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(group_from_live x bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) owns b len Lx RT O S). }
destruct(parked_message bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt
(proj1(proj1(proj2 Gen))) ReservedWords (pass_end x ep en log Same Pass) Seed
(saved_head_restore bs pl rows n bo arr tx log buf msg fence first x address (w2n packet+96) Lx Saved))
as[(Entry & Back)|(ptr & Cur & Tag)];[|exact(Create ptr Cur Tag)].
refine(storage_message_entry start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
en z result Men Gen Cen Before After Pl Bo Entry _ Eval _ _).
3:{ intros child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU
c Succ w q Place Where Prefix Conflict.
pose proof(proj1(proj2 St))as Cur.
destruct(Back rec parent Cur (proj1 Link))as((kid & prev & rest & Chain) & Preserved).
assert(BeforeMsg:w2n bs<=w2n msg).
{ pose proof Prefix as(_ & _ & _ & hp & os & fs & wm & (_ & _ & _ & BT & TF & FM & _) & _);lia. }
assert(Bad:parked_cache_overlap x parent msg).
{ exact(overlap_before_switch x ep en u parent previous bs tx msg fence first pl ws item Same Frame Old New Loc BeforeMsg Rlog Cu
(fun b len A=>proj1(Preserved b len A)) w q (proj1 Prefix) Conflict). }
exact(Msg Entry (ex_intro _ kid(ex_intro _ rec(ex_intro _ parent(ex_intro _ prev(ex_intro _ rest(conj Chain Bad))))))
child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU
c Succ w q Place Where Prefix Conflict). }
2:{ intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child & prev & rest & Chain) & Preserved).
assert(Reg:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(packet_replay x ep en parent bs pl rows n bo arr tx log address (BuilderKeyBuffer buf) msg fence first (w2n packet+96)
M ltac:(lia) Addr Low Reg Before After Epi Same (pass_end x ep en log Same Pass) Preserved
(All child rec _ Chain parent prev(or_introl eq_refl))). }
destruct Flow as[(v & E & _)|(v & E & _)];[left|right];exists v;exact E. }
destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & H & Catch & U)].
- exact(Move z y Frame (Body _ (or_introl(ex_intro _ rv(conj eq_refl Frame))) Return)).
- pose proof(Body _ (or_intror(ex_intro _ exn(conj eq_refl(ex_intro _ h(ex_intro _ u(conj H(conj Catch U))))))) Throw)as Cz.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact(mapped_preserved _ _ _ _ Throw Men)).
apply(Move u y U).
refine(storage_catch start h u bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After Mh _ Catch(Move z h H Cz)).
destruct Stack as(ev & rec & Fr & Lo & Gap & St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(startup_stack_data y u ev rec);[|exact St].
change(memory_globals(state_frame u)=memory_globals(state_frame y));now rewrite U.
Qed.
End StorageFinish.
End Qz21f6.

Module Qz21f7.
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



Import Qz20b3 Qz1f47 Qz184b Qz21f6 Qz1f4d Qzf0c Qzd4 Qz464 Qzf2 Qz4a Qzde Qz8c Qz3d1 Qz8b1 Qz378 Qz1b65 Qz54 Qz5 Qz202e Qz1596 Qz4f.
Import Qz21de Qz21c2.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition parent_ready {F}(x:state 64 F)bs tx msg fence first parent rec:Prop:=
child_message_links x parent msg /\holds(suspended_output parent rec)(memory x) /\
reserved_log x bs tx msg fence first parent.

(* The frame link identifies the immediate caller uniquely. No facts
   about other suspended frames are needed to invoke the return proof. *)



Definition return_parent {F}(s en:state 64 F) child rec parent prev kind message rest:Prop:=
current_chain s child rec ((parent,prev)::rest) /\frame_link s rec parent prev kind message /\
kind<>n2w 0 /\frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\
w2n child+280<=w2n prev /\frame_record parent /\w2n prev+104<=w2n parent /\
active_child en child /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
frame_link en rec parent prev kind message.

Lemma selected_parent {F}(start x ep s:state 64 F):
banked_buffer_head start x ->eval ep kind_test=Some(ValWord(n2w 0)) ->
state_frame s=state_frame ep ->epilogue_protected x s ->
exists child rec parent prev kind message rest,return_parent x s child rec parent prev kind message rest.
Proof.
intros(child & rec & tail & root & stack & Ex & N & Ch & Launch & Pk & ActiveBuf & fp & Fm & Buf)
Test Same Protection.
pose proof Protection as(Hi & Keys & _).
pose proof Ex as((Act & Cur & (ew & Empty) & Pl) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi & _)).
unfold active_child in Act,Act1;rewrite Act in Act1;injection Act1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
assert(Keys4:forall k,List.In k [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(
change(FLOOKUP(globals(state_frame ep))(strlit "cur_cont")=Some(ValWord rec));rewrite <-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_ & End & _);lia).
assert(R:forall i,i<=104 ->gas_cell s rec i=gas_cell x rec i).
{ intros i L;unfold gas_cell;apply Hi;change(w2n heap_limit)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite frame_slot_offset by lia;lia. }
assert(Nz:gas_cell x rec 16<>panSem.Word(n2w 0)).
{ unfold kind_test in Test;cbn[eval]in Test.
destruct(eval ep (gas_load(strlit "cur_cont")16)) as [[[tag]| | ]|] eqn:L;try discriminate Test.
pose proof(read_cell_word _ _ _ _ (gas_address_eval ep _ rec 16 Ce) L)as E.
change(gas_cell(state_frame ep)rec 16=panSem.Word tag)in E;rewrite <-Same in E.
change(gas_cell s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as <-;discriminate Test. }
destruct(parked_link_parent2 x root stack child rec tail N Ch Pk Nz)
as(parent & prev & kind & message & rest & -> & Link & Nk & Fc & Ord & Gap & Fp & Gp & Bank).
exists child,rec,parent,prev,kind,message,rest.
refine(conj(conj Act(conj Cur Ch))(conj Link(conj Nk(conj Fc(conj Rlo(conj Ord(conj Gap(conj Fp(conj Gp _))))))))).
split;[unfold active_child;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|]].
unfold frame_link;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link.
Qed.

Lemma parent_at_head {F}(s x en:state 64 F) child rec parent prev kind message rest:
state_frame x=state_frame s ->return_parent x en child rec parent prev kind message rest ->
return_parent s en child rec parent prev kind message rest.
Proof.
intros Frame ((Ev & Cur & Chain) & Link & More).
pose proof(f_equal (@memory _ _)Frame:memory x=memory s)as Mem.
rewrite(f_equal (@globals _ _)Frame:globals x=globals s)in Ev,Cur.
split;[exact(conj Ev(conj Cur(spill_chain_memory x s _ _ _ (eq_sym Mem) Chain)))|].
unfold frame_link,gas_cell in Link;rewrite Mem in Link;exact(conj Link More).
Qed.

Lemma restored_target (s x en:state 64 HostMemory.HostMemory) parent tx msg bs:
state_frame x=state_frame s ->frame_record parent ->epilogue_protected x en ->
call_records s en tx msg ->target_location s parent msg bs ->target_location en parent msg bs.
Proof.
intros Frame (Low & Roof & _) (High & _) (Root & _) (pm & addr & Slot & Field & Key & Where).
assert(Keep:forall p,w2n parent<=w2n p ->memory en p=memory s p).
{ intros p P;rewrite High;[exact(f_equal(fun z=>memory z p)Frame)|change(w2n heap_limit)with scratchStart;lia]. }
exists pm,addr;split;[|split;[|exact(conj Key Where)]].
- unfold gas_cell;rewrite Keep;[exact Slot|].
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
- destruct Where as[->|Top];[now rewrite Root|].
unfold gas_cell;rewrite Keep by lia;exact Field.
Qed.
End Qz21f7.

Module Qz21f8.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qz21c2 Qz21db Qz21dc Qzd4 Qz8b1 Qz1ebf Qzf46 Qz2e5 Qz1b4 Qz1b3 Qz1da Qzf.
Open Scope N_scope.
Local Opaque evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition located_target (s:S) msg bs:Prop:=
forall ev,active_child s ev ->target_location s ev msg bs.

Lemma located_seed (head:S) msg bs dst:
(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg) ->
gas_cell head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
located_target head msg bs.
Proof.
intros Slot To End.
intros ev A;refine(root_target_location head head ev msg bs dst To End _ A).
intros [(child & Act & Bad)|Bad];[exact(Bad(Slot child Act))|exact(Bad eq_refl)].
Qed.

(* A change of active frame is legal. Only follow the first step where
   locating the destination of the new active frame becomes impossible. *)
Definition target_loss (head:S) msg bs (Filter:S->S->Prop) cut (C G:S->Prop):Prop:=
exists x y ev,Qzf46.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_iteration,dec_clock x)=(None,y) /\enters_loop frame_guard y=true /\
cut<=clock y /\clock y<clock x /\C x /\G x /\C y /\G y /\
located_target (dec_clock x) msg bs /\active_child y ev /\~target_location y ev msg bs /\
Filter (dec_clock x) y /\
(~active_child x ev \/gas_cell y ev 112<>gas_cell x ev 112 \/
exists pm,gas_cell x ev 112=panSem.Word pm /\gas_cell y pm 32<>gas_cell x pm 32).
End Qz21f8.

Module Qz21f9.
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
Import Qzd4 Qz3 Qz17c Qz1 Qz1884 Qz2ee Qz3c9 Qz3e4 Qz1a9 Qz4a Qz2c2 Qzde Qz8b1 Qz473 Qz18 Qz2c Qz10 Qze93 Qz81 Qz54 Qz165f Qz5 Qz1c5c Qz1c5d Qzc Qze63.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.


(* The exception handler only needs three globals, independently of
   stack placement or the location of the storage key. *)
Lemma simple2_word_dispatch {F} (op:N) (Kind:List.In op simple2_ops) main(start a out:state 64 F)ev rec watch:
startup_stack a ev rec ->reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->
handler_outside ev rec watch ->
let Q:=fun y:state 64 F=>memory y watch=memory a watch /\active_child y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in
(forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->
memory y watch=memory a watch) ->
evaluate(frame_dispatch_call,a)=(None,out) ->active_child out ev /\memory out watch=memory a watch.
Proof.
intros Live Site Fetch M Fe Gap Hand Q Body Call.
set(en:=dispatch_entry a(n2w op)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->Q x ->Q y).
{ intros x y SF (W & St).
split;[now rewrite(f_equal (@memory 64 _) SF:memory y=memory x)|].
unfold active_child,empty_word in *;now rewrite(f_equal (@globals 64 _) SF:globals y=globals x). }
assert(Post:forall h y r,reached main start (function_body (simple2_decl op))h ->
state_frame h=state_frame a ->evaluate(function_body (simple2_decl op),h)=(r,y) ->finish_or_error r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal (@globals 64 _) Eq:globals h=globals a)as G.
assert(Code:code h=guest_table)by(rewrite(f_equal (@code 64 _) Eq:code h=code a);exact(proj1 M)).
unfold active_child in *.
assert(Keep:forall (key:mlstring) allow, List.forallb (entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow (function_body(simple2_decl op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(run_keeps_key _ _ Table (function_body(simple2_decl op),h) Code Ok r y Eval). }
split;[rewrite(Keep _ _ (proj1 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _ (proj2 active_writer_table) ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
assert(Hop:has_word en(strlit "op")(n2w op)).
{ unfold has_word,en,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en z op _ _ ret (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en z op _ _ exn (simple2_route op Kind) (simple2_fn op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(conj Ez Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught out exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v [strlit "ev"] ltac:(vm_compute;reflexivity) Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
split;[unfold active_child;rewrite(f_equal (@globals 64 _) End:globals out=globals u),Keys by (cbn;auto);exact Ez|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Words watch Hand);exact Qz.
Qed.

Definition destruct_watch (ev x:word 64):=x=(ev+n2w 112)%w \/w2n ev+280<=w2n x.

Lemma destruct_word_dispatch {F} main(start s t:state 64 F)ev rec:
startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start (function_body guestFn_op_selfdestruct)h ->
state_frame h=state_frame s ->evaluate(function_body guestFn_op_selfdestruct,h)=(r,y) ->finish_or_error r ->
forall x,destruct_watch ev x ->memory y x=memory s x) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
active_child t ev /\gas_cell t ev 112=gas_cell s ev 112 /\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros St Site Fetch M Fr Gap Body Run.
assert(Watch:forall x,destruct_watch ev x ->active_child t ev /\memory t x=memory s x).
2:{ destruct(Watch _ (or_introl eq_refl))as(A & W);exact(conj A(conj W(fun x H=>proj2(Watch x (or_intror H))))). }
intros x Where.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold destruct_watch in Where;destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)
by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
exact(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec x St Site Fetch M Fr Gap Hd
(fun h y r Hit Eq Eval Good=>Body h y r Hit Eq Eval Good x Where) Run).
Qed.
End Qz21f9.

Module Qz21fa.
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
Import Qz21f9 Qz1f46 Qz1279 Qzd4 Qz136a Qz1365 Qz1 Qz6c0 Qz1273 Qz1366 Qz2b2 Qz4a Qzde Qz1376 Qz1305 Qz1323 Qz18 Qz136b Qz135a Qz1350 Qz136c Qz136f Qz1364 Qz6f5 Qz1b3e Qz1981 Qz5 Qz135b Qz486 Qz1c7 Qz4f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

(* The suspended parent's target is above the deletion table and the log
   vector, including when either moves into the heap. *)
Theorem success_target_words {F}(u t:state 64 F) child parent previous bs pl rows n bo arr tx log builder msg fence first frames:
reserved_chain u bs tx msg fence first frames ->List.In(parent,previous)frames ->full_packet u parent previous ->
mapped u ->frame_record parent ->w2n child+280<=w2n parent ->has_word u(strlit "child")child ->
indexed_stack_state u parent previous bs pl rows n bo arr tx log builder msg fence first ->
parent_log_owned u parent bs pl rows n bo arr tx log builder msg fence first ->log_above u parent fence ->
evaluate(incorporate_success_call,u)=(None,t) ->
forall a,destruct_watch parent a ->memory t a=memory u a.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor Run.
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 I))as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & _ & Limit & _).
pose proof Fr as(Pf & Roof & _);change(w2n parent+280<=2965299200)in Roof.
set(P:=fun a=>a=(parent+n2w 88)%w \/destruct_watch parent a).
assert(Where:forall a,P a ->w2n a=w2n parent+88 \/w2n a=w2n parent+112 \/w2n parent+280<=w2n a).
{ intros a [->|[->|Hi]];try rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);tauto. }
assert(High:forall a,P a ->w2n parent<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->outside_refund parent a /\a<>(parent+n2w 96)%w).
{ intros a A;specialize(Where a A);split;[intros i J Eq|intro Eq];subst a.
- destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite frame_slot_offset in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Log:owned_merge_log u parent P).
{ destruct(Logs u eq_refl hp old fresh warm L)as(l & data & count & cap & Slot & Vec & Low & Top & Pos & Fit & Gap & Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A [(i & J & ->)|Span];specialize(High _ A).
- cbn in J;rewrite frame_slot_offset in High by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:repayment_union_sites u P).
{ pose proof(pair_owned u parent previous(full_pair u parent previous Pk))as Own0.
destruct Pk as(tab & kk & nn & oo & cc & sz & st & Htab & _).
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold gas_cell in Htab;now rewrite Htab).
assert(D0:Qz136a.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(owned_sites_from_loop u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(owned_packet_parts u u parent Own0 eq_refl eq_refl (fun _ A=>A))as(Own & keys & nodes & ord & cap & size & stride & R & Order).
split;[exact Own|split;[exact(refund_obligation2 u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R |- *;intros ns Ns Lo a A.
exact(pop_reserved_clear u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(deletion_destination u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller & Call & Mem2 & Dom2 & ->).
destruct(D0 caller Call Dom2)as(Field & keys & nodes & ord & cap & size & stride & R & Order & Keep & _).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite <-Etab;unfold load_table;now rewrite Field).
rewrite E in D |- *;rewrite Etab in R,Order,Keep.
destruct(union_entry_floor u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop & Ptr' & Lo & Hi).
assert(Re:deletion_ready en tab keys nodes ord cap size stride).
{ refine(bounded_deletion_frame u en tab keys nodes ord cap size stride R(reached_domain _ _ _ _ At)_ _).
- intros low(h & H & B & _);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists keys,nodes,ord,cap,size,stride;split;[exact Re|].
intros a A;specialize(High _ A).
destruct Order as(Floor0 & O & N & Kt & Tab).
split;[change(w2n heap_limit)with scratchStart;lia|unfold table_apart,seg_apart;lia]. }
intros a W.
exact(success_call_owned_log_frame u t parent child hp P Mu Fr Above (proj1(proj1 I)) Ch Ptr Limit
(fun p H=>or_intror(High p H)) (or_introl eq_refl) Away Log Union Run a (or_intror W)).
Qed.
End Qz21fa.

Module Qz21fb.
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
Import Qze6b Qz21f9 Qz4c4 Qzd4 Qz3 Qz492 Qz713 Qz131b Qz2b4 Qzde Qz131f Qz4c0 Qzf24 Qz8b1 Qz1305 Qz473 Qz7 Qz18 Qz1326 Qz716 Qz494 Qzf23 Qze6f Qz48c Qz1327 Qz1b6b Qze93 Qz81 Qz1b6a Qze66 Qz5 Qz1331 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma watch_position ev a:frame_record ev ->destruct_watch ev a ->
w2n ev<=w2n a /\(forall i,i<=232 ->i<>112 ->a<>(ev+n2w i)%w).
Proof.
intros Fr Where.
assert(Offset:w2n a=w2n ev+112 \/w2n ev+280<=w2n a).
{ destruct Where as[->|Hi];[left;apply frame_offset;[exact Fr|lia]|now right]. }
split;[lia|intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite (frame_offset ev i Fr ltac:(lia)) in Eq;lia].
Qed.

Lemma push_target {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall a,destruct_watch ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
intros a Watch;destruct(watch_position ev a Fr Watch)as(Above & Off).
assert(Free:away_stack_fields ev a)by(intros i I;apply Off;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;lia|apply Free;cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) a ltac:(lia) Free).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma discard_push_target {F}(s t:state 64 F)args ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,destruct_watch ev a ->memory t a=memory s a.
Proof.
intros M Fr (Ev & Cur & Empty & Stack) Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p [ls sh]]|]eqn:L in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
assert(Enter:Qz81.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(stack_push_entry_width s args p ls sh (proj1 M) Enter)as(-> & Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(function_body guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as <- <-;destruct Flow as[Bad|(exn & Bad)];discriminate|injection Run as <- <-].
exact(push_target en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as <- <-;destruct Flow as[Bad|(exn & Eq)];[discriminate|injection Eq as -> ->].
exact(push_target en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma retdata_target {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(message_set_retdata,s)=(None,t) ->
forall a,destruct_watch ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(retdata_heap_facts s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix (or_introl Zero) Run)
as(hp & top & Ptr & Hst & Al & Span & BG & TG).
intros a Watch;destruct(watch_position ev a Fr Watch)as(Above & Off).
destruct Ix as((Ev & Cur & (empty & Empty) & Pl) & Ix).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(_ & Keep);exact(Keep a Sep).
- pose proof(retdata_parent_read s ev 216 (n2w 0) M Fr Ev ltac:(cbn;auto) Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite <-(n2w_w2n len),E;reflexivity);lia. }
destruct(fresh_message_retdata s t ev hp len (n2w 0) (proj1 M) Ev Ptr ltac:(lia) Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(_ & Room & _ & _ & _ & Keep).
apply Keep;[right;change(w2n heap_limit<=w2n ev)in Low;lia|exact Sep].
Qed.

Theorem message_result_target {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(p=failed_message_result \/p=cleanup_result) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall a,destruct_watch ev a ->memory t a=memory s a.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq message_set_retdata(message_result_push p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(cleanup_step_then message_set_retdata (message_result_push p) s t r ltac:(apply cleanup_helpers_avoid_evm;unfold checked_cleanup_helpers;cbn[List.In];tauto) (proj1 M) E Flow)as(u & SetData & Push).
destruct(returning_valid_buffer s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I (or_introl V) SetData)as(Iu & Vu).
pose proof(mapped_preserved _ _ _ _ SetData M)as Mu.
intros a W;rewrite <-(retdata_target s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData a W).
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[message_flag_argument 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[message_flag_argument 1],u)=(r,t))in Push];
eapply(discard_push_target u t _ ev rec r Mu Fr (proj1 Iu));eassumption.
Qed.
End Qz21fb.

Module Qz21fc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import finite_map.
Import Qz76 Qz3 Qz335 Qz334 Qz18 Qz3ab Qz64c Qz159 Qz18b9 Qz4f.
Open Scope N_scope.
Import Parameters.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation append:=(function_body guestFn_log_append).
Theorem transfer_log_frontier {F}(s t:state 64 F)b hp ret:
List.In b [emitter;append] ->mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(b,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros In M Ptr Al Limit E;pose proof ProofBatch0076.Qz18b9.log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena & Keys).
assert(Frontier:@credit_effect(allocated_through(w2n hp))F b).
{ refine(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ _ _ Arena).
exact(fold_property add_arena_routine (@credit_env(allocated_through(w2n hp))F)
(@extend_credit_env (allocated_through(w2n hp))(unrelated_heap_floor(w2n hp))F) ProofBatch0076.Qz18b9.helpers allocator_only (allocator_heap_floor(w2n hp))). }
assert(Alignment:@credit_effect aligned_heap_global F b).
{ refine(credit_check_sound _ unrelated_heap_alignment _ _ _ Arena).
exact(fold_property add_arena_routine (@credit_env aligned_heap_global F)
(@extend_credit_env aligned_heap_global unrelated_heap_alignment F) ProofBatch0076.Qz18b9.helpers allocator_only allocator_aligned_heap). }
destruct(Frontier s t _ M (ex_intro _ hp(conj Ptr(conj (N.le_refl _) Limit))) E Logic.I)as(top & End & Span).
destruct(Alignment s t _ M (ex_intro _ hp(conj Ptr Al)) E Logic.I)as(w & W & Alw);rewrite End in W;injection W as <-.
exists top;auto.
Qed.
End Qz21fc.

Module Qz21fd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1953 Qz18b6 Qz3ae Qz123d Qzd4 Qz3 Qz17c Qz1952 Qz1955 Qz1954 Qz318 Qz3e4 Qz4a Qzde Qz8b1 Qz18 Qz1350 Qz2ac Qz7c1 Qz1044 Qze1 Qz31e Qz81 Qz5 Qz1010 Qz1e Qz159 Qz4f.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Local Opaque evaluate guest_table guestAst.

(* The vector data can be on the heap. Only the header and the frame slot
   need scratch protection through the emitter prefix. *)
Lemma emitter_append_protected input ctxt s0 k en ev hp q x args b ls rt y v a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start emitter en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
owned_merge_log en ev (fun p=>p=a \/p=(ev+n2w 88)%w) ->
lreach emitter en q x ->calls_here q(strlit "log_append")args ->
Qz81.entry_call x(strlit "log_append")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
memory y a=memory x a.
Proof.
intros D start M Enter Fr Ev H Hi Low Layout Trail Here E Ex.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof(lreach_reached _ _ _ _ Trail)as At.
pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ ProofBatch0077.Qz1952.mark Trail
ltac:(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity))as Sites.
rewrite ProofBatch0077.Qz1952.site_list in Sites;destruct Sites as[<-|[]].
pose proof(proj2 Here)as Arg;rewrite <-Arg in E;clear Arg Here args;assert(Here:calls_here ProofBatch0077.Qz1955.log_site(strlit "log_append")ProofBatch0077.Qz1955.log_args)by(split;reflexivity).
pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0077.Qz1955.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0077.Qz1955.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0077.Qz1955.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.

assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(emitter_prefix_scratch input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:owned_merge_log x ev P).
{ destruct Layout as(l & data & n & cap & Slot & (Data & Len & Size) & Above & Gap & Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold gas_cell;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold vector_words,gas_cell;repeat split;rewrite Keep by(rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0077.Qz1955.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0077.Qz1955.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/w2n ev<=w2n p).
{ intros p [->| ->];[left;lia|right;rewrite Off;lia]. }
exact(proj2(append_owned_log (set_locals ls(dec_clock x)) y ev entry h v P Mx Fr Ptr (proj2 Bound)
Band (or_intror eq_refl) Px Name Log Ex) a (or_introl eq_refl)).
Qed.
End Qz21fd.

Module Qz21fe.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz82 Qz21fd Qz18b6 Qz123d Qz3 Qz6a1 Qz1 Qz1952 Qzde Qz8b1 Qz3de Qz1715 Qz18 Qz1350 Qz2ac Qz123e Qz31e Qz81 Qz55 Qz3ab Qz1483 Qz18ba Qz5 Qz1010 Qz1e Qz159 Qz18b5 Qz18b7 Qz18b8 Qz1018 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation emitter_body:=(function_body guestFn_emit_transfer_log).
Import finite_map.
Import lemmas.
Import Parameters.
Local Abbreviation append:=(function_body guestFn_log_append).
Import SourceSemantics.

Theorem emitter_older_word input ctxt s0 k en t ev hp ret a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start emitter_body en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
owned_merge_log en ev (fun p=>p=a \/p=(ev+n2w 88)%w) ->
evaluate(emitter_body,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Decl start Map Root Fr Ev H Max Low Layout Run.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Sys:global_word en(strlit "vm_system_address")).
{ apply(reached_global_word _ _ _ _ _ Root);change(global_word s0(strlit "vm_system_address")).
exact(install_word _ guestAst _ s0 false ltac:(discriminate) Decl ProofBatch0077.Qz1952.system_word). }
assert(Floor:allocated_through(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y).
{ intros x y D Prev;unfold P in *;now rewrite(f_equal fst D:memory y=memory x). }
refine(lexical_phrase_check emitter_body en P Same ProofBatch0076.Qz18ba.leaf ProofBatch0076.Qz18ba.allows _ _ emitter_body (proj1 ProofBatch0076.Qz18ba.log_checked) en _ t (lr0 _ _) eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+ exact(ProofBatch0068.Qz1483.neutral_statement_sound emitter_body en P Same (proj1 M) q Pure).
+ intros x r y At Prior Ex Flow;unfold P in *;rewrite(emitter_store_frame en x y(w2n hp)q r a(proj1 M) Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(fn & K & Eq);apply bool_decide_spec in Eq;subst fn.
pose proof(lreach_code _ _ _ _ (proj1 M)At)as C.
destruct(quiet_call_finishes_as_return x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 ProofBatch0076.Qz18ba.log_checked)f K)Enter Ex Flow)as(value & ->).
unfold P in *;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+ destruct Enter as(vs & _ & L & _);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@arithmetic_functions_sound _ 2 (strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x)) y _ C Ex)).
+ destruct Enter as(vs & _ & L & _);rewrite C in L;exact(f_equal(fun m=>m a)(allocating_call_memory vs b ls rt (dec_clock x)y value L C Ex)).
+ refine(emitter_topic_frame en x y(w2n hp) q _ args b ls rt value a(proj1 M) Floor At _ Here Enter Ex Low).
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ refine(emitter_topic_frame en x y(w2n hp) q _ args b ls rt value a(proj1 M) Floor At _ Here Enter Ex Low).
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
+ assert(Mark:emitter_data_write q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct(proj2(proj2(emitter_write_buffers en x(w2n hp)q(proj1 M) Floor At))Mark)as(data & D & B & High).
pose proof(ProofBatch0076.Qz18b6.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite ProofBatch0076.Qz18ba.data_site in Places;destruct Places as[<-|[]].
destruct Here as(_ & Args);subst args.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter ProofBatch0076.Qz18ba.encode_decl eq_refl eq_refl)as(out & -> & Ep & Out).
change(has_word x(strlit "data")out)in Ep;unfold has_word in Ep,D;rewrite D in Ep;injection Ep as <-.
apply(proj2(u256_writes (set_locals ls(dec_clock x)) y data value C Out ltac:(pose proof(w2n_lt heap_limit);lia) Ex));left;lia.
+ exact(emitter_append_protected input ctxt s0 k en ev hp q x args b ls rt y value a
Decl Map Root Fr Ev H Max Low Layout At Here Enter Ex).
Qed.
End Qz21fe.

Module Qz21ff.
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
Import Qz21de Qz21fc Qz21fe Qz2f2 Qzd4 Qz3 Qz1e33 Qz1386 Qz4a Qzde Qz8b1 Qz18 Qz1350 Qz2ac Qz81 Qze99 Qz5 Qz670 Qzc08 Qz1e Qz6a5 Qz159 Qz129d Qzeed Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* Only the two live transaction rows and the originator slot need a
   frame. Other tables may have changed since the handler was entered. *)
Definition record_word {F}(s:state 64 F) tx msg (p:word 64):Prop:=
p=(msg+n2w 32)%w \/exists spec,call_mark spec /\
(p=(tx+n2w(record_offset spec))%w \/exists hp r base len,heap_ptr_at s hp /\
gas_cell s tx(record_offset spec)=Word(table_address r) /\truncate_row s hp r /\
instance_segments r base len /\contained_word base len p).

Lemma record_word_bound {F}(s:state 64 F) tx msg hp:
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
forall p,record_word s tx msg p ->w2n p+8<=w2n hp.
Proof.
intros Hp Msg Tx p [->|(spec & Kind & [->|(h & r & base & len & H & Slot & Tr & Seg & Cell)])].
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- pose proof(heap_fold s hp h Hp H)as Eq;subst h.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str base len Seg)as(_ & _ & End).
unfold contained_word in Cell;lia.
Qed.

Lemma records_from_words {F}(s t:state 64 F)tx msg hp stop:
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall p,record_word s tx msg p ->memory t p=memory s p) ->
call_records s t tx msg.
Proof.
intros Hp Stop Le Dom Byte Keep.
assert(Pass:forall spec,call_mark spec ->linked_transaction_field s tx spec ->linked_transaction_field t tx spec).
{ intros spec Kind(h & r & H & Slot & Tr).
pose proof(heap_fold s hp h Hp H)as Eq;subst h.
exists stop,r;split;[exact Stop|split].
- unfold gas_cell;rewrite Keep;[exact Slot|right;exists spec;auto].
- apply(truncate_row_mono t hp stop r);[|exact Le].
apply(truncate_row_segments s t hp r Tr Dom Byte).
intros base len p Seg Cell;apply Keep;right;exists spec;split;[exact Kind|right].
exists hp,r,base,len;auto 6. }
split;[apply Keep;now left|intros(A & B);exact(conj(Pass _ (or_introl eq_refl) A)(Pass _ (or_intror eq_refl) B))].
Qed.

Theorem emitter_records input ctxt s0 k en t ev tx msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log) en ->
frame_record ev ->active_child en ev ->heap_in_range en ->
(forall hp,heap_ptr_at en hp ->w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp) ->
owned_merge_log en ev (fun p=>record_word en tx msg p \/p=(ev+n2w 88)%w) ->
evaluate(function_body guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->
heap_in_range t /\call_records en t tx msg.
Proof.
intros D start M Enter Fr Ev (hp & H & Lo & Max & Al) Fit Layout Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(transfer_log_frontier en t _ hp ret (or_introl eq_refl) Me H Al Max Run)as(top & Stop & Align & Le & Limit).
split;[exists top;split;[exact Stop|split;[lia|auto]]|].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(records_from_words en t tx msg hp top H Stop Le Dom Byte).
destruct(Fit hp H)as(Msg & Tx).
intros p Watch.
refine(emitter_older_word input ctxt s0 k en t ev hp ret p D M Enter Fr Ev H Max
(record_word_bound en tx msg hp H Msg Tx p Watch) _ Run).
destruct Layout as(l & data & n & cap & Slot & Vec & Low & Gap & Pos & Size & End & Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a [->| ->];apply Clear;auto.
Qed.
End Qz21ff.
