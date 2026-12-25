From Candidate Require Import ProofBatch0089 ProofBatch0053 ProofBatch0000 ProofBatch0034 ProofBatch0075 ProofBatch0038 ProofBatch0004 ProofBatch0062 ProofBatch0007 ProofBatch0056 ProofBatch0057 ProofBatch0039 ProofBatch0087 ProofBatch0044 ProofBatch0102 ProofBatch0073 ProofBatch0006 ProofBatch0011 ProofBatch0066 ProofBatch0054 ProofBatch0021 ProofBatch0002 ProofBatch0083 ProofBatch0064 ProofBatch0060 ProofBatch0051 ProofBatch0069 ProofBatch0040 ProofBatch0010 ProofBatch0088 ProofBatch0023 ProofBatch0014 ProofBatch0096 ProofBatch0001 ProofBatch0055 ProofBatch0003 ProofBatch0050 ProofBatch0045 ProofBatch0091 ProofBatch0048 ProofBatch0095 ProofBatch0094 ProofBatch0093 ProofBatch0078 ProofBatch0032 ProofBatch0071 ProofBatch0101 ProofBatch0097 ProofBatch0025 ProofBatch0098 ProofBatch0103 ProofBatch0036 ProofBatch0065 ProofBatch0031 ProofBatch0035 ProofBatch0070 ProofBatch0059 ProofBatch0029 ProofBatch0076 ProofBatch0013 ProofBatch0030 ProofBatch0092 ProofBatch0080 ProofBatch0081 ProofBatch0082 ProofBatch0024 ProofBatch0072 ProofBatch0058 ProofBatch0063 ProofBatch0084 ProofBatch0085 ProofBatch0022 ProofBatch0043 ProofBatch0028 ProofBatch0027 ProofBatch0052 ProofBatch0012 ProofBatch0005 ProofBatch0046 ProofBatch0037 ProofBatch0009 ProofBatch0079 ProofBatch0067 ProofBatch0042 ProofBatch0077 ProofBatch0100 ProofBatch0099 ProofBatch0041 ProofBatch0074 ProofBatch0061.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qz2680.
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
Import Qzd65 Qz1f0b Qz1f09 Qz3 Qz1 Qz44f Qz185f Qz185e Qz5d5 Qz81 Qz11c8 Qze3 Qze97 Qzf0d Qz5 Qz670 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Definition setter_band {F}(x y:state 64 F)(ws bs:word 64):Prop:=
forall q,w2n ws<=w2n q ->w2n q+8<=w2n bs ->memory y q=memory x q.

Lemma band_owns {F}(s:state 64 F) ws bs pl rows n bo arr tx log builder msg fence first:
88<=w2n ws ->w2n ws+40<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first
(fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
Proof.
intros Low End RM.
destruct RM as(h & os & fs & warm & Ptr & A & Cap & BT & TF & FM & MF & FH & B & T & Old & Fresh & Warm & (Each & Pair) & N & Fit).
exists h,os,fs,warm;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact N|]].
- intros r I;destruct(Each r I)as(R & Away);split;[exact R|].
intros b len c size [Own|(-> & ->)] Seg;[exact(Away _ _ _ _ Own Seg)|].
pose proof(Away (n2w 88)(w2n bs+80-88) c size ltac:(left;left;right;right;right;right;right;split;reflexivity) Seg)as Clear.
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
- intros b len [Own|(-> & ->)];[exact(Fit b len Own)|lia].
Qed.

Theorem get_account_band input ctxt initial k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
setter_band s t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Low End RM.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose (O:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
destruct(ProofBatch0089.Qz1f0b.tracked_account ws input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(cache_witness_tri ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as(_ & _ & Keep).
intros q L H;apply Keep;split;[exact L|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz2680.

Module Qz2681.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e46 Qz8c3 Qzd65 Qz25d9 Qz1736 Qz182c Qz1849 Qz2680 Qz8b7 Qzd4 Qz3 Qz1 Qz16a Qz1386 Qzd52 Qz18 Qzdf7 Qz2ac Qz81 Qz54 Qzed2 Qze9a Qz1c36 Qz11ab Qz12cb Qz5 Qz670 Qz10bf Qzc08 Qz1e Qz8f2 Qz1522 Qz6ac Qz6a5 Qz159 Qzd60 Qz8c5 Qzeed Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem clear_buffer_band (ws:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->storage_key_order bs tx ->
w2n(block_key_address bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
88<=w2n ws ->setter_band s t ws bs.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) PL After Bo Arr Floor (Lo & Hi) Gap Key Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _).
pose proof(w2n_lt hp)as Dim.
destruct(storage_key_range s t (block_key_address bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl & W).
intros Low a Lw End;apply W;lia.
Qed.
Theorem clear_mark_band (ws:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped s ->G s ->Live s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
88<=w2n ws ->setter_band s t ws bs.
Proof.
intros G Live M Gs(prior & (rn & L & Facts) & Pf) After Order K Run.
pose proof Facts as(_ & _ & _ & _ & R & _).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & Ts & _ & Tx & _).
set(builder:=BuilderKeyBuffer buf).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx (table_address item) key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(clear_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay (proj2 Slot))
as(r & Addr & Ready & Apart).
rewrite <-Addr in T.
pose proof(reusable_ready_frame s en hp r Entry Ready)as Re.
intros Low a Lw End.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
apply(separated_row_set_word en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
exists (n2w 88),(w2n bs+80-88).
refine(conj _ (conj _ (conj _ (conj (proj1(apart_as_segments _ r)Apart (n2w 88) (w2n bs+80-88) (or_introl E)) _))));
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem clear_delete_band (ws:word 64) {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
mapped start ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
gas_cell s tx 32=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
reached Qz1e.entry_call start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
88<=w2n ws ->setter_band s t ws bs.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as
(prior & (rn & L & N & C & D & Tg & R & O & E & Cv) & Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:base log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & _ & TF & FM & Top & Fit & _ & _ & _ & _ & _ & Gr & _ & Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low & _).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0 & outer & rws & _ & _ & Id & (_ & Sl & _ & _ & H0 & _ & J & Cap & (Tr & LogO & _) & _) & _).
pose proof(heap_fold s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(returning_jdel_writer_frame Qz1e.entry_call start s t hp log (table_address outer) key rn ret M H Lim FitLog J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
{ intros _ q _ _;now rewrite(f_equal fst Same:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
assert(Rs:truncate_row en next outer).
{ apply(truncate_row_raise_bound en hp next outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(row_segments_below s hp outer b len Tr Seg).
pose proof(journal_before_linked_row s hp log outer Tr LogO log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L (table_address outer)
Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
assert(r=outer)by(exact(reusable_address_unique s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(runtime_delete_writes en fin outer next rv (proj1 Rs)(proj1 Me)Te Ev)as W.
intros Lws a Lw End.
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c & k & Hit & Aw).
pose proof(Apart (n2w 88)(w2n bs+80-88) c k (or_introl Early) Hit)as Clear.
unfold contained_word,segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
- apply Jf;[left;lia|lia].
Qed.
End Qz2681.

Module Qz2682.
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
Import Qz8c3 Qz2681 Qz25d7 Qz25dd Qz25d4 Qz25da Qz25d5 Qz25bd Qz1736 Qz182c Qz2680 Qz25bc Qzd4 Qz3 Qz1 Qzd52 Qz18 Qzdf7 Qz81 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz6ac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear := (function_body guestFn_destroy_storage).

Theorem clear_band_effects (ws:word 64) input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Write:=fun x y=>Step x y /\gas_cell y tx 32=gas_cell x tx 32 /\setter_band x y ws bs in
mapped start ->mapped s ->reached Qz1e.entry_call start clear s ->G s ->Live s ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->storage_key_order bs tx ->
evaluate(clear,s)=(Some(panSem.Return ret),t) ->
88<=w2n ws ->Step s t /\setter_band s t ws bs.
Proof.
intros D start G Live Step Write Map M Site Gs Ls PL Before After Output Array Floor Order Body Base.
assert(Buf:forall x y v,mapped x ->G x ->Live x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
evaluate(function_body guestFn_sk_make,x)=(Some(panSem.Return v),y) ->
w2n(block_key_address bs)+64<=w2n log ->Write x y).
{ intros x y v Mx Gx Lx Key Run Gap.
destruct(clear_buffer head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap Key Run)as(A & B & _).
exact(conj A(conj B(clear_buffer_band ws head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia) Array ltac:(lia) Order Gap Key Run Base))). }
assert(Mark:forall x y,mapped x ->G x ->Live x ->has_word x(strlit "k")(block_key_address bs) ->
evaluate(mark_read_call 24 "k",x)=(None,y) ->Write x y).

{ intros x y Mx Gx Lx K Run.
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(A & B & _).
exact(conj A(conj B(clear_mark_band ws head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run Base))). }
assert(Delete:forall x y v tab key,reached Qz1e.entry_call start(function_body guestFn_jdel)x ->
mapped x ->G x ->Live x ->gas_cell x tx 32=Word tab ->
has_word x(strlit "t")tab ->has_word x(strlit "key")key ->
evaluate(function_body guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y).
{ intros x y v tab key Hit Mx Gx Lx Slot T K Run.
destruct(clear_delete start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run)as(A & B & _).
exact(conj A(conj B(clear_delete_band ws start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run Base))). }
pose proof(proj1(proj1 Gs))as(_ & _ & _ & _ & _ & _ & _ & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof Ls as(_ & (_ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & _) & _) & _) & _).
destruct(clear_storage_key input ctxt s0 k s clear s bs tx log D Site (reached_root _ _) Bs Ts J BT)as(Key & Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A & I & Wx)(B & K & Wy);exact(conj(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(fun a L C=>eq_trans(Wy a L C)(Wx a L C)))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx & Lx & _) & _).
apply(Join x y W);split.
- exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia) Array ltac:(lia) x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros a L C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Buf x y v Mx Gx Lx K Run Gap))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx & Lx & _) & Eq & _).
exact(Lift y(mapped_preserved _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key (reached_trans _ _ _ _ _ _ Site Hit) Mx Gx Lx (eq_trans Eq Sl) T K Run))).
- exact(Lift s M(conj(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl (fun _ _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S & _ & W);exact(conj S W).
Qed.
End Qz2682.

Module Qz2683.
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
Import Qz25bd Qz1736 Qz182c Qz2680 Qz25bc Qz8b7 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qzd52 Qz18 Qz2ac Qz81 Qz54 Qz55 Qz1eb5 Qz5.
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

Theorem commit_band (ws:word 64) (s t:state 64 F) key ret:
mapped s ->G s ->Live s ->has_word s(strlit "addr")key ->
evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->
gas_cell x tx 16=Word tab ->has_word x(strlit "t")tab ->has_word x(strlit "key")key ->has_word x(strlit "value")value ->
evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y /\setter_band x y ws bs) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->
evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y /\setter_band x y ws bs) ->
Step s t /\setter_band s t ws bs.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Step s y /\setter_band s y ws bs).
assert(Lift:forall x,mapped x ->Step s x ->setter_band s x ws bs ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx & Lx & _).
split;[|intros a L C;rewrite(f_equal fst E:memory y=memory x);exact(Wx a L C)].
exact(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(returning_indexed_commit_frame s t ret P(proj1 M) _ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx & Wx).
assert(Next:Step x y /\setter_band x y ws bs ->P(state_frame y)).
{ intros (Sy & Wy).
pose proof(setter_effect_trans head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(mapped_preserved _ _ _ _ Eval Mx)St (fun a L C=>eq_trans(Wy a L C)(Wx a L C))). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+ rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof Sx as(Gx & _);destruct(proj1(proj1 Gx))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(commit_jset_operands s x tx(proj1 M)Site Ts)as(tab & k & value & _ & Slot & T & _ & V).
exact(Journal x y v tab value Site Mx Sx Slot T(modify_state_commit_journal_key s x key(proj1 M)Addr Site)V Eval).
+ rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros a L C;now rewrite(f_equal fst E:memory y=memory s)];exact(commit_data head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qz2683.

Module Qz2684.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd65 Qz1736 Qz1849 Qz8b7 Qzd4 Qz3 Qz1 Qzd52 Qz18 Qz2ac Qz81 Qz54 Qzed2 Qzdd3 Qz11ab Qz12cb Qz5 Qz670 Qz10bf Qzc08 Qz1e Qz159 Qzeed Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem owner_band {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first (packet:word 64) address off tab key value ret:
let builder:=BuilderKeyBuffer buf in
mapped start ->beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) s ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In off [16;48;64] ->gas_cell s tx off=Word tab ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
reached Qz1e.entry_call start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros builder Ms (prior & (rn & L & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & Cv) & _)
Before After Field Slot T K V At Run.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & Cap & _) & _).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(returning_jset_writer_frame Qz1e.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(replay_target_separation s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r & Addr & Ready & Apart).
destruct(O hp rn H N off Field)as(q & Sq & Tr & Far & _).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:heap_ptr_at en next).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:truncate_row en next r).
{ apply(truncate_row_raise_bound en hp next r);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp r Tr De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp r b len Tr Seg).
pose proof(Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
rewrite <-Addr in Te.
intros a Low High.
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
change(memory(state_frame t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(separated_row_set_word en fin next r key value rv a (proj1 Rs) Hen (proj2 Span) Me Te Ke Ve Ev).
exists (n2w 88),(w2n bs+80-88).
refine(conj _ (conj _ (conj _ (conj (proj1(apart_as_segments _ r)Apart (n2w 88) (w2n bs+80-88) (or_introl E)) _))));
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- apply Jf;[left;lia|lia].
Qed.
End Qz2684.

Module Qz2685.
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
Import Qz1c5b Qzd65 Qz2ef Qz1c6 Qz1f09 Qz22f5 Qz2680 Qz8d7 Qz3 Qz1 Qz25c2 Qz450 Qz44f Qz23 Qze2e Qz1c50 Qz18 Qz186f Qz185f Qze7 Qz1c53 Qz2ac Qz5d5 Qz64 Qz81 Qz11c8 Qzf19 Qz54 Qzbfc Qz906 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qzab5 Qz1e Qz159 Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_band input ctxt initial k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\setter_band s t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Low End RM.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose (O:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz23.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qze3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz1c50.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen (function_body guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & _ & Keep).
split;[exact Post|].
intros q L H;apply Keep;split;[exact L|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).
Theorem resident_getter_band input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
88<=w2n ws ->w2n ws+40<=w2n bs ->G s ->witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->setter_band s t ws bs.
Proof.
intros D start G main Map Sys Path U P Low EndWs Tables Work Sponge Phase Block Addr Run Time.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,state_frame b=state_frame a ->G a ->G b).
{ intros a b E;exact(runtime_msg_state_frame a b bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(function_body guestFn_get_account)s(function_body guestFn_get_account_optional)en ->state_frame en=state_frame s ->
(forall m,has_word s(strlit "addr")m ->has_word en(strlit "addr")m) ->G en ->
evaluate(function_body guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last /\setter_band en last ws bs).
{ intros en last v At E Ad GE Get.
pose proof(table_resident_key_frame s en tx 8 20 key E Phase)as Tx.
pose proof(table_resident_key_frame s en bs 72 20 key E Block)as Bs.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(optional_band input ctxt s0 k sys en last v lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys (Qze3.reached_trans _ _ _ _ _ _ Path At) U P Get ltac:(lia) Work Sponge key Tx Bs (Ad _ Addr) Low EndWs GE). }
pose proof(reached_root (function_body guestFn_get_account)s)as Visit.
rewrite get_account_shape in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid /\setter_band s mid ws bs).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s (set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold has_word;cbn[set_locals locals];exact Lm. }
destruct Tm as(Tm & Kept).
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(returning_sequence empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
intros q L H.
rewrite (f_equal (@memory _ _) (eq_trans Frame(direct_return_frame _ _ _ _ End)):memory t=memory u).
transitivity(memory b q);[|exact(Kept q L H)].
destruct(if_or_skip _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|reflexivity].
assert(At:reached (function_body guestFn_get_account)s empty_sender_call b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _)) _).
pose proof(branch_run empty_sender_test empty_sender_call panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(hp & os & fs & warm & Ptr & A & Hi & BT & TF & FM & MF & FH & _).
pose proof(Qze3.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(returning_empty_account_heap_frame_keys5 start b u hp Map (declaration_base _ _ _ D)
Site Ptr A Hi ltac:(lia) Empty)as(next & Alloc & Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
exact(Keep q ltac:(lia)).
Qed.
End Qz2685.

Module Qz2686.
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
Import Qz1c5b Qz229a Qz2244 Qz1848 Qz2685 Qz2680 Qz3 Qz1 Qz44f Qz1ebf Qz12bc Qz18 Qz5d5 Qz81 Qz11c8 Qze97 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem readable_band input ctxt s0 k lower sys s t bs pl rows n bo arr tx log builder msg fence first ws key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
beacon_reads s bs tx msg ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->setter_band s t ws bs.
Proof.
intros D start main Map Sys Path U P RM Reads Low End Work [Sep|Held] Addr Body Time;
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof(proj1 Work);lia).
- destruct Reads as(Cache & Idx & _).
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[L|H];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key (conj RM(conj Cache Idx)) L)|now left]. }
destruct(key_facts_of_lookup s bs tx key Idx Mode)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Body Time Work SB key Kp Kb Addr Low End RM).
- destruct(created_key_reads s bs tx msg fence first key Held (proj1(proj2 Reads)))as(Tk & Bk).
exact(resident_getter_band input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret
D Map Sys Path U P Low End RM Work SB Tk Bk Addr Body Time).
Qed.
End Qz2686.

Module Qz2687.
Import Qz4a.
Import Qz44f Qz1824.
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
Import Qz662 Qz21de Qz25c6 Qz25c7 Qz25b9 Qz1736 Qz182c Qz2127 Qz184b Qz2680 Qz25bc Qz25c9 Qz8b7 Qzd4 Qz3 Qz1 Qz19d2 Qz1386 Qzd52 Qz41a Qz18 Qz2ac Qz81 Qz8b8 Qz54 Qze3 Qzf0d Qz5 Qz670 Qz1e85 Qzddd Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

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

Theorem hash_entry_band (s t:state 64 F)ptr len key st pad frontier ret:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(function_body guestFn_set_code,s)=(Some(panSem.Return ret),t) ->
exists en fin hp,
reached(function_body guestFn_set_code)s set_code_updates en /\
mapped en /\G en /\Live en /\
has_word en(strlit "h")hp /\has_word en(strlit "code_len")len /\
has_word en(strlit "code")ptr /\has_word en(strlit "addr")key /\
(forall a,query_words hp 32 a ->contained_word hp 32 a) /\
hash_reservations s en bs tx msg fence first hp /\call_records s en tx msg /\replay_extension s en bs tx msg /\
epilogue_protected s en /\setter_band s en pl bs /\
evaluate(set_code_updates,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp & os & fs & ws & H & Al & Cap & BT & TF & FM & MF & FH & _).
destruct(hash_before_updates s t hp len st pad frontier ret M H Cap Len Scratch Run)
as(en & fin & Visit & Hash & Narg & Loc & Top & Span & Gl & D & B & W & Updates & End).
set(next:=heap_next hp(n2w 32))in *.
assert(Align:aligned 3 next)by exact(aligned_heap_next _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(beacon_read_heap head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia) Output Array Floor H Top Align ltac:(lia) _ _ _ _ D B _).
5:{ intros a [Lo|[E|(_ & _ & Sfront & _)]] EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
- apply W;[lia|now left]. }
all:try intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L;apply Band;lia).
pose proof(hash_live s en bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) hp next
Before After H Align ltac:(lia) Gl D B Above Ls)as Le.
destruct(hash_resources s en bs pl rows n bo arr tx log builder msg fence first hp next
(runtime_tables_with_packet s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))
H Top Align Span Gl D B Above)as(P & C & R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj (fun q L (U:w2n q+8<=w2n bs)=>Band q L ltac:(lia))(conj Updates End))))))))))))))).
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

Context (ws:word 64).
Let Q:=(fun x y:state 64 F=>setter_band x y ws bs).
Theorem setter_band_rule (Start:w2n pl<=w2n ws) (s t:state 64 F)ptr len key st pad frontier ret lower:
mapped s ->G s ->Live s ->has_word s(strlit "code")ptr ->
has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\Q x y) ->
(forall b x y v hash,(b=function_body guestFn_get_account \/b=function_body guestFn_modify_state_commit) ->
reached root s b x ->mapped x ->Progress s x hash ->has_word x(strlit "addr")key ->
evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\Q x y) ->
Step s t /\Q s t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Publish Account.
destruct(hash_entry_band head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)
as(en & fin & hp & Visit & Me & Ge & Le & Hash & Narg & Ptr & Key & Words & Own & C & R & High & Preserved & Updates & Back).
pose proof(setter_hash_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & _);exact T. }
assert(AfterCall:forall b x y v,reached set_code_updates en b x ->
evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x /\mapped x /\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose (I:=fun x=>Progress s x hp /\Q s x).
assert(Next:forall x y,I x ->Step x y /\Q x y ->I y).
{ intros x y (Px & X) (E & Y).
exact(conj(setter_advance head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(fun q L U=>eq_trans(Y q L U)(X q L U))). }
assert(Move:forall x y,mapped y ->state_frame y=state_frame x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
- exact(setter_effect_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- intros a L W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(setter_updates en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates (conj Initial(fun q (L:w2n ws<=w2n q) U=>Preserved q ltac:(lia) U))).
- intros x (((Gx & _) & _) & _);destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & A & Cap & _);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx & Lx & _) & _) & _).
apply(Next x y Px);split.
+ exact(setter_effect_alloc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+ intros q _ Bound;apply(table_older_words _ _ _ _ Frame).
destruct(proj1(proj1 Gx))as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Frame)as PtrHeap.
rewrite (heap_fold x h p H PtrHeap);lia.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Publish x y v tab desc hp Site Mx (proj1 Px) Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site & Mx & Ty).
exact(Next x y Px (Account b x y v hp Which Site Mx (proj1 Px) (Inh key Key) Body Ty)). }
destruct(Move fin t (mapped_preserved _ _ _ _ Run M) Back Pfin)as((Eff & _) & Last);auto.
Qed.

End Rule.
End Qz2687.

Module Qz2688.
Import Qz8e9 Qz927.
Import Qz44f Qz1824.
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
Import Qz662 Qz229a Qz1736 Qz182c Qz2686 Qz25cc Qz2680 Qz2687 Qz25b6 Qz25bc Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qzde Qz1ebf Qzd52 Qz41a Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qze3 Qzf0d Qz5 Qz670 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_band_writers ws input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab desc hash,reached main sys(function_body guestFn_jset)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->
(forall a,query_words hash 32 a ->contained_word hash 32 a) ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=panSem.Word tab ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),y) ->
lower<=clock y ->Step x y /\setter_band x y ws bs) ->
(forall x y v hash,reached main sys(function_body guestFn_modify_state_commit)x ->
mapped x ->Progress s x hash ->setter_child x child rec bs tx msg ->has_word x(strlit "addr")key ->
evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y /\setter_band x y ws bs) ->
Step s t /\setter_band s t ws bs.
Proof.
intros D start G Live main Step Progress Work Base Prior Fit Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map (reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(reached_return_time _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->setter_child x child rec bs tx msg).
{ intros x h ((_ & _ & Safe & _ & _ & Replay) & _);exact(setter_child_frame s x child rec bs tx msg Fr Safe Replay Child). }
refine(setter_band_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor ws Prior s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body (N.le_trans _ _ _ Time End) _ _).
- intros x y v tab desc h Hit Mx Px.
exact(Publish x y v tab desc h (reached_trans _ _ _ _ _ _ Path Hit) Mx Px (Keep x h Px)).
- intros b x y v h Which Hit Mx Px Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty)].
destruct Cx as(St & Buf & Links & Reads);destruct Px as((Gx & Lx & _ & Pass & _) & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(created_key_keep s x bs tx msg fence first key Pass K)]. }
split;[exact(proj1(readable_setter_get_account input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run))|].
exact(readable_band input ctxt s0 k lower sys x y bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws key v
D Map Sys Site U P (runtime_tables_with_packet x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop (proj1(proj1 Gx)))
Reads Base Fit Work Ready Key Run Ty).
Qed.
End Qz2688.

Module Qz2689.
Import Qz8e9 Qz927.
Import Qz44f Qz1824.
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
Import Qz25d2 Qz2682 Qz2683 Qz229a Qz25bf Qz25c1 Qz1736 Qz2684 Qz25b5 Qz182c Qz2680 Qz2688 Qz25b6 Qz25bc Qz252d Qz3 Qz1 Qz44f Qzde Qz1ebf Qzd52 Qz41a Qz18 Qzdf7 Qz5d5 Qz81 Qz11c8 Qze3 Qz5 Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation root:=(function_body guestFn_set_code).
Theorem setter_band_complete ws input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
let Step:=setter_effect head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=setter_progress head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys root s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
G s ->Live s ->setter_child s child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
has_word s(strlit "code")ptr ->has_word s(strlit "code_len")len ->has_word s(strlit "addr")key ->
keccak_scratch_layout s st pad frontier ->w2n frontier<=w2n pl /\w2n frontier<=w2n sponge_frontier ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->
Step s t /\setter_band s t ws bs.
Proof.
intros D start G Live main Step Progress Work Base Prior Fit Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(setter_band_writers ws input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Work Base Prior Fit Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia) Array ltac:(lia) Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ _).
{ intros x y v tab desc hash Site Mx ((Gx & Lx & _) & Hash) _ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(hash_publication start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy & Regions & Records).
pose proof(hash_history start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run)as(Safe & Replay & Preserved).
split;[|intros q L H;exact(owner_band start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto) Slot T K V At Run q ltac:(lia) H)].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
}
intros en fin rv hash Site Me ((Ge & Le & _ & ToEntry & _) & _) Ce Ke Run _.
assert(Keep:forall x,Step en x ->setter_child x child rec bs tx msg).
{ intros x (_ & _ & Safe & _ & _ & Replay);exact(setter_child_frame en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_band head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) ws en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:separated_block_account_key bs key \/created_key x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(created_key_keep en x bs tx msg fence first key ToJournal
(created_key_keep s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(account_publication start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Gy & Ly & Regions & Records).
destruct(owner_replay start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval)as(Safe & Replay & Preserved).
split;[|intros q L H;exact(owner_band start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto) Slot T K V (reached_trans _ _ _ _ _ _ Sys Here) Eval q ltac:(lia) H)].
exact(conj Gy(conj Ly(conj(setter_full x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
exact(clear_band_effects ws input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Map Mx (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Site Hit)) Gx Lx PL Before After Output Array Floor Order Eval Base).
Qed.
End Qz2689.

Module Qz268a.
Import Qz8e9 Qz927.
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
Import Qz229a Qz25e0 Qz2544 Qz1736 Qz182c Qz22eb Qz2344 Qz2680 Qz2689 Qz25b6 Qz25df Qzd4 Qz3 Qz325 Qz44f Qzde Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qz11c8 Qze3 Qz5 Qz1e Qz159 Qzddd Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem deposit_band ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped en ->G en ->Live en ->setter_child en child rec bs tx msg ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
readable_target bs tx msg fence first en child ->gas_cell en child 112=panSem.Word message ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->

returned_deposit s en mid child message ->
setter_band en mid ws bs.
Proof.
intros D start G Live main Work LowWs Prior FitWs Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Loc Msg Fr Rlo Gap Ret.
destruct Child as((A & Cur & (ew & Empty) & Stack) & Buf & Links & Reads).
destruct(deposit_heap_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia) Array ltac:(lia) s en mid child message M A Fr Ge Le Ret)
as(x & y & rv & hp & len & key & At & Heap & Mx & Gx & Lx & Ax & H & Code & Len & Addr & Cell & _ & _ & Res & Calls & R & Safe & Zero & Body & Back & Dom & Byte).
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
pose proof(setter_band_complete ws input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key
sponge_state_address sponge_pad_address sponge_frontier rv D Work LowWs Prior FitWs Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch (conj Sponge (N.le_refl _)) Body)as(Effect & Wxy).
intros q L Uq;rewrite(f_equal fst Back:memory mid=memory y),(Wxy q L Uq).
apply(table_older_words _ _ _ _ Heap).
destruct(proj1(proj1 Ge))as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(table_heap_before _ _ _ _ Heap)as H0.
unfold heap_ptr_at in Ptr,H0;rewrite Ptr in H0;injection H0 as <-;lia.
Qed.
End Qz268a.

Module Qz268b.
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
Import Qz238c Qz2679 Qz182c Qz2548 Qz25a9 Qz1f45 Qz1f46 Qz21f1 Qz8b7 Qzd4 Qzd2 Qz492 Qz17c Qz1 Qz131b Qz495 Qz3e4 Qz148 Qz2b4 Qz2b2 Qz4a Qzde Qz1376 Qz8b1 Qz1305 Qz477 Qz48a Qz1323 Qz18 Qz1364 Qze93 Qz54 Qz1981 Qz5 Qz1577 Qz134d Qz238b Qzf0.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_tail_early (s t:S) ev rec r:
mapped s ->frame_record ev ->startup_stack s ev rec ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->return_bank s ev rec ->
evaluate(create_success_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
forall q,w2n q+8<=scratchStart ->memory t q=memory s q.
Proof.
intros M Fr (Act & Cur & (empty & Emp) & Stack) Low Gap Bank Run Flow.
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
intros q L;rewrite(f_equal (@memory _ _) End:memory t=memory z);exact(W q L).
Qed.
Theorem normal_arm_early (head u v:state 64 HostMemory.HostMemory) child parent previous o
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
forall q,w2n q+8<=w2n fence ->w2n q+8<=scratchStart ->memory v q=memory u q.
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
intros q L Cap.
rewrite(creation_tail_early c v parent previous o (mapped_preserved _ _ _ _ Succ Mu)
Fr (proj1 Ic) Low Gap Bc Tail Ok q Cap).
destruct(lookup_layout_exists u _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Iu))as(hp & old & fresh & warm & L0).
apply(protected_success_word u c child parent previous bs pl rows n bo arr tx log builder msg fence first [(parent,previous)]
Cu (or_introl eq_refl) Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm
(conj (proj1 L0)(proj2 Iu)) Succ).
left;right;lia.
Qed.
Section Dispatch.
Context (base:S)(parent prev q:word 64).
Context (Gap:w2n prev+104<=w2n parent)(Limit:w2n q+8<=scratchStart).
Let Good:=fun s:S=>memory s q=memory base q.
Lemma normal_descriptor_choice (s t:S) child empty o:
has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
(forall x u,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->Good u) ->
evaluate(dispatch_before_release,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s create_dispatch_guard=Some(ValWord(n2w 1))) by(unfold create_dispatch_guard;cbn [eval];rewrite Kind;reflexivity).
let other:=eval cbv delta [dispatch_before_release finish_dispatch] iota beta zeta in (match dispatch_before_release with If _ _ b=>b|_=>panLang.Skip end) in change(evaluate(If create_dispatch_guard create_dispatch other,s)=(o,t)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite G in Body.
change(evaluate(create_dispatch,s)=(o,t)) in Body;rewrite(proj1 create_choice_shape) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body.
change(eval s(Var Global(strlit "evm_empty"))) with (FLOOKUP(globals s)(strlit "evm_empty")) in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals (locals s |+ (strlit "empty", ValWord empty)) s) with x in Body.
destruct(evaluate(create_choice,x)) as[r v] eqn:Choice;injection Body as <- <-.
assert(Cx:has_word x(strlit "child")child) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(child_gas_load 160)(panLang.Const(n2w 0)):exp 64).

rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn [evaluate_body] in Choice;fold test in Choice.
assert(Read:exists err,eval x(child_gas_load 160)=Some(ValWord err)).
{ unfold test in Choice;cbn [eval] in Choice;destruct(eval x(child_gas_load 160)) as[[[w]| | ]|] eqn:R;try(eexists;reflexivity);injection Choice as <- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err & E).
pose proof(read_cell_word _ _ _ _ (Qz1.increment_eval x _ _ (n2w 160) Cx) E) as Cell.
change(gas_cell s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as <-.
assert(T:eval x test=Some(ValWord(n2w 0))) by(unfold test;cbn [eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(successful_create_result,x)=(r,v)) in Choice.
assert(Ex:has_word x(strlit "empty")empty)by(unfold x,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exact(Arm x v eq_refl Cx Ex Choice).
Qed.

Theorem normal_descriptor_dispatch (s t:S) child empty r:
mapped s ->has_word s(strlit "kind")(n2w 2) ->has_word s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
gas_cell s child 160=panSem.Word(n2w 0) ->
frame_record parent ->active_child s parent ->
(forall x u o,state_frame x=state_frame s ->has_word x(strlit "child")child ->
has_word x(strlit "empty")empty ->evaluate(successful_create_result,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(finish_dispatch,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(dispatch_before_release,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_descriptor_choice s u child empty o K Ch Empty Flag
(fun x z E C Emp R=>Arms x z o E C Emp R F) B F). }
change(evaluate(Seq dispatch_before_release cleanup_release,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(dispatch_before_release,s))as[[out|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(falls_through_sound dispatch_before_release eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix (or_intror(ex_intro _ exn eq_refl))).
- pose proof(mapped_preserved _ _ _ _ Prefix M)as Mu.

assert(Ev:active_child u parent).
{ unfold active_child;rewrite(run_keeps_key _ _ (proj1 active_writer_table)(dispatch_before_release,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(descriptor_release base parent prev q Gap Limit u t _ Mu Fr Ev Run (Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qz268b.

Module Qz268c.

Import Qz8e9 Qz927.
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
Import Qz1597 Qz21de Qz25b3 Qz2545 Qz268a Qz25e1 Qz2341 Qz1736 Qz268b Qz182c Qz2540 Qz200d Qz22eb Qz2344 Qz182f Qz1f47 Qz184b Qz253f Qz253d Qz2548 Qz25a9 Qz21f7 Qz2680 Qz25b6 Qz252d Qz252e Qz107e Qz8b7 Qzd4 Qz3 Qz1 Qz325 Qz148 Qz44f Qz4a Qz8b1 Qz1305 Qzd52 Qz18 Qz1311 Qz487 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz54 Qz3ab Qz1576 Qz6f5 Qze3 Qzf0d Qz5 Qzdde Qz1e Qz1631.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_switch_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
exists mid u last,setter_band s mid ws bs /\setter_words s mid bs tx msg fence first /\
memaddrs mid=memaddrs s /\(forall low,allocated_through low(globals s) ->allocated_through low(globals mid)) /\
G mid /\Live mid /\setter_child mid child rec bs tx msg /\gas_cell mid child 160=panSem.Word(n2w 0) /\
mapped mid /\call_records s mid tx msg /\replay_extension s mid bs tx msg /\
(forall a,w2n rec<=w2n a ->outside_recovery child a ->memory mid a=memory s a) /\
(forall name,List.In name [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
reached finish_body s finish_dispatch u /\
has_word u(strlit "child")child /\has_word u(strlit "kind")(n2w 2) /\has_word u(strlit "msg")message /\
state_frame u=state_frame(switch_parent mid parent prev) /\
evaluate(finish_dispatch,u)=(Some result,last) /\state_frame last=state_frame z /\
has_word u(strlit "child_mark")(load_table(memory s)rec 48) /\
has_word u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\
saved_exit s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
(en & mid & Site & Frame & _ & _ & _ & Pre & Le & Ge & Ret & Next).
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
destruct(deposit_complete input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi ltac:(rewrite Gl;exact Sp) Low Ret)
as(Kept & Dm & Grow & Gm & Lm & Cm & Zero & Pres & Records & Replay & High & Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite <-Mem;exact(High a H(recovery_away child a Fc L)). }
destruct Fp as(Lp & Roof & _).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:gas_cell mid rec 8=panSem.Word prev).
{ rewrite <-(proj1(proj2 Link));unfold gas_cell;apply Hi;rewrite frame_slot_offset by lia;lia. }
destruct(Next R8)as(u & last & At & Ev & Rc & Cu & Ku & Mu & U & Dispatch & End & Mark & Buffer).
pose proof(deposit_band ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message
D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold gas_cell;rewrite Mem;exact Msg) Fc Rlo Rhi Ret)as Band.
exists mid,u,last.
split;[intros q L H;rewrite (Band q L H);now rewrite Mem|].
split.
{ refine(setter_words_trans s en mid bs tx msg fence first (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal (@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj (mapped_preserved _ _ _ _ Pre Me)
(conj (call_records_trans s en mid tx msg (call_records_frame s en tx msg Frame) Records)
(conj (replay_trans s en mid bs tx msg (replay_frame s en bs tx msg Frame) Replay)
(conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal (@memory _ _) U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a ([(i & Small & ->)|HighA] & _);rewrite Mu0;apply Hi;try rewrite frame_slot_offset by lia;lia.
- refine(preserve_reservations_trans s en u _ _ _ _ _ (preserve_reservations_frame _ _ _ _ _ _ _ Frame) _).
refine(preserve_reservations_trans en mid u _ _ _ _ _ Pres _).
exact(preserve_reservations_trans _ _ _ _ _ _ _ _ (proj1(switch_keeps_reservations mid parent prev bs tx msg fence first))
(preserve_reservations_frame _ _ _ _ _ _ _ U)).
- intros i I;unfold gas_cell;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(replay_frame s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold gas_cell;rewrite Mu0;apply Hi;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem normal_finish_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
setter_band s z ws bs.
Proof.
intros D start G Live main Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(normal_switch_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)
as(mid & u & last & Band & LowCells & Domain & Grow & Gm & Lm & (St & Bm & Links & Reads) & Zero & Mid &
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
intros q Lq Hq.
assert(FitF:w2n bs<=w2n fence).
{ destruct Tables as(h0 & _ & _ & _ & _ & _ & _ & BT & TF & _);lia. }
assert(Qlow:w2n q+8<=scratchStart).
{ destruct Tables as(h0 & _ & _ & _ & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n h0<=scratchStart)in Cap;lia. }
rewrite <-(f_equal (@memory _ _) End:memory last=memory z).
refine(normal_descriptor_dispatch s parent prev q Gap Qlow u last child ew result
Um Ku Cu Eu Fu Fr (proj1 Initial) _ Flow Dispatch).
intros x y o Eq Name _ Arm Ok.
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
pose proof Tables as(h & os & fs & warm & _ & _ & _ & _ & _ & FM & _).
destruct(reserved_log_facts x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia) Lx)as(Own & Fl).
rewrite(normal_arm_early head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok q ltac:(lia) Qlow).
rewrite MemX;exact(Band q Lq Hq).
Qed.
End Qz268c.

Module Qz268d.
Import Qz8e9 Qz927.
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
Import Qz21de Qz2545 Qz1736 Qz268c Qz182c Qz2540 Qz22eb Qz182f Qz184b Qz2548 Qz21f7 Qz2680 Qz1f4d Qzd4 Qz3 Qz325 Qz44f Qz4a Qz8b1 Qzd52 Qz18 Qzdf7 Qz5d5 Qz81 Qz11c8 Qz5 Qz1e Qz1631 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem normal_at_selection_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@beacon_live HostMemory bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) in
let main:=function_body guestFn_process_unchecked_system_transaction in
witness_cache_after_workspaces start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->reached main sys finish_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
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
setter_band s z ws bs.
Proof.
intros D start G Live main Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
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
refine(normal_finish_band ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
(eq_trans(WordKeep 112 ltac:(lia))Msg) _ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qz268d.

Module Qz268e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf64 Qz1ef9 Qz1c09 Qz22e0 Qz1f31 Qz266e Qz17c Qz1893 Qz188f Qz1a9 Qz4a Qzde Qz3d1 Qz8b1 Qz18 Qz1374 Qz2c Qz15af Qze93 Qz5 Qz670 Qz3b9 Qz3ca Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma observed_safe (s t:S) ev rec tail root stack r p pl bs msg:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
startup_stack t ev rec ->observed_equal s t ev rec ->cache_step s t pl bs msg ->
parked_edge t r p ->~suspended_writer s t pl bs msg r p.
Proof.
intros C N (Et & Ct & _) Obs Cache (e & top & rest & (E & R & Chain) & Edge) Bad.
destruct(nested_frame_geometry _ _ _ N)as(((_ & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
pose proof(transport_spill_links s t ev rec _ _ (proj2(proj2 C))
(proj1(nested_link_cells _ _ _ _ _ N)) Obs)as Sp.
assert(High:above_active_frame s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;lia);lia. }

unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ Chain)as Eq;injection Eq as <-.
destruct Bad as[New|[(q & Act & W)|No]].
- apply New;exists ev,rec,tail;auto.
- unfold active_child in Act;rewrite(proj1 C)in Act;injection Act as <-;exact(W High).
- exact(No Cache).
Qed.

Lemma priced_cache_step (s t:S) ev rec hp ws item pl bs msg (op:word 8):
live_cache s ws item ->cache_locations pl bs msg item ->heap_ptr_at s hp ->
priced_stack_at s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->cache_step s t pl bs msg.
Proof.
intros Live Loc H Price Fetch M Fr Low Gap Exec Run.
exists hp,ws,item,item;split;[exact H|split;[exact Live|split;[exact Loc|split;[intros X Away _;exact Away|]]]].
destruct Live as(h & Ptr & A & Max & Floor & Ready).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(priced_dispatch_footprint s t ev rec hp op Price Fetch M Fr Low Gap Exec H Max Run)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists hp;split;[unfold heap_ptr_at;rewrite K by(cbn;tauto);exact H|].
refine(conj A(conj Max(conj Floor _))).
refine(cache_regions_frame s t hp hp ws item Ready (N.le_refl _) _ D B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Run).
- intros b len a Region Fit;apply W.
pose proof(cache_regions_fit s hp ws item Floor Ready b len Region);unfold contained_word in Fit;lia.
Qed.
End Qz268e.

Module Qz268f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz2366 Qz2193 Qz1c09 Qz20c3 Qz2593 Qz2092 Qz2060 Qz205f Qz21a1 Qz2599 Qz22e0 Qz259b Qz22e5 Qz1f39 Qz21a8 Qz266e Qz268e Qz1f4d Qz8b7 Qz3 Qz1893 Qz189f Qz44f Qz1a9 Qz1b3 Qz1b0 Qz3d1 Qz8b1 Qz1aac Qzd52 Qz133e Qz1b51 Qz2c Qz1b65 Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Definition suspended_safe (s t:S) pl bs msg:Prop:=
forall r p,parked_edge t r p ->~suspended_writer s t pl bs msg r p.

Lemma move_edge (s t:S) r p:state_frame t=state_frame s ->parked_edge s r p ->parked_edge t r p.
Proof.
intros Frame(e & top & tail & (A & B & Ch) & Edge).
exists e,top,tail;split;[|exact Edge].
unfold current_chain;rewrite(f_equal globals Frame:globals t=globals s).
exact(conj A(conj B(spill_chain_memory s t _ _ _ (f_equal (@memory _ _) Frame) Ch))).
Qed.

Lemma suspended_exclude (x t:S) j pl bs msg r p (R:S->word 8->Prop)(test:N->Prop):
let s:=dec_clock x in
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j R ->
(forall en u op,state_frame en=state_frame s ->clock en<=clock s ->reached frame_iteration s frame_dispatch_call en ->
R en op ->test(w2n op) ->eval en frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->suspended_safe en u pl bs msg) ->
saved_pending s t j (fun en op=>R en op /\~test(w2n op)).
Proof.
intros s Edge Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)] Step;[now left|right].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply(Step en u op eq_refl (N.le_refl _) Site Other Test Fetch Call r p (move_edge t u r p (eq_sym End) Edge)).
destruct Bad as[No|[(ev & Act & Fail)|Fail]].
- left;intro E;exact(No(move_edge en x r p eq_refl E)).
- right;left;exists ev;split;[exact Act|].
intro Hi;apply Fail;intros q Above;rewrite(f_equal memory End:memory t=memory u);exact(Hi q Above).
- right;right;intro Keep;apply Fail;change(cache_step x (state_frame t) pl bs msg);rewrite End;exact Keep.
Qed.

Theorem suspended_account_dispatch input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
((op=49 \/op=63 \/op=59) \/ (op=60 /\copy_ready s)) ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
joint_live bs pl rows n bo arr tx log builder msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
suspended_safe s t pl bs msg.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
(ws & item & items & Work & _ & Placed & Loc & Prefix & _ & Rows) Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold active_child in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
assert(Both:Qz189f.xinv ev rec tail l t /\observed_equal s t ev rec /\live_cache t ws item).
{ destruct Kind as[Kind|(-> & Copy)].
- destruct(account_dispatch_packet input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(balance_dispatch_placed input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work (conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))).
- destruct(extcopy_dispatch_packet input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt & _ & Obs) & _) & _).
destruct(extcopy_dispatch_placed input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work (conj Placed Prefix))as(_ & Ct).
exact(conj Xt(conj Obs(proj1 Ct))). }
destruct Both as(Xt & Obs & Late).
intros q v Edge.
refine(observed_safe s t ev rec tail root stack q v pl bs msg (conj Ev(conj Cur Spill)) N (proj1(proj1 Xt)) Obs _ Edge).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem suspended_after_accounts input ctxt s0 k sys lower (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n(block_key_address bs)+64<=w2n log ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
metered_head x ->parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending s t j log_writer_filter ->saved_pending s t j saved_extcopy_left.
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Layout Fuel Edge Bad Pending.
assert(Step:forall en u op,state_frame en=state_frame s ->clock en<=clock s ->
reached frame_iteration s frame_dispatch_call en ->
((op=49 \/op=63 \/op=59) \/op=60) ->eval en frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,en)=(None,u) ->suspended_safe en u pl bs msg).
{ intros en u op Eq Clock Site Kind Fetch Call.
assert(Cut:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(suspended_account_dispatch input ctxt s0 k sys en u op lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D _ Sys (reached_trans _ _ _ _ _ _ At Site) U P Time Floor Before After Key
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Cut Bank) Sep)
(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s en Eq Live)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) Fetch Call).
destruct Kind as[K|K];[now left|right;exact(conj K(proj1(meter_ranges x en Fuel Eq)))]. }
refine(suspended_exclude x t j pl bs msg r p saved_accounts_left (fun v=>v=60) Edge Bad _ _).
- refine(suspended_exclude x t j pl bs msg r p log_writer_filter (fun v=>v=49 \/v=63 \/v=59) Edge Bad Pending _).
intros en u op Eq Clock Site _ Kind;exact(Step en u (w2n op) Eq Clock Site (or_introl Kind)).
- intros en u op Eq Clock Site _ Kind;exact(Step en u (w2n op) Eq Clock Site (or_intror Kind)).
Qed.
End Qz268f.

Module Qz2690.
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

Import Qzf64 Qz1ef9 Qz1c09 Qz23c6 Qz23cb Qz23c5 Qz205f Qz205d Qz2514 Qz22de Qz266c Qz22e0 Qz22e1 Qz268f Qz266e Qz266d Qzd4 Qz3 Qz17c Qz188f Qz1a9 Qz4a Qz1b3 Qz1b0 Qz1376 Qz3d1 Qz8b1 Qz480 Qz18 Qz1374 Qz54 Qz1be6 Qz5 Qz670 Qz3b9 Qz3ca Qz159 Qz1375.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma suspended_refund_back (start s t:S) ev rec bs pl rows n bo arr tx log buf address msg fence first lo r0 p:
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo t ->
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
local_refund ev rec s t ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
parked_edge t r0 p ->suspended_loss t p msg ->
parked_edge s r0 p /\suspended_loss s p msg.
Proof.
intros (((B & Xs) & _) & (owns & Rt & _) & _) A C ((((Et & Ct & _) & _) & Obs) & Ptr & Extra & Dom & Be & Glob & Low) W
(e0 & rt & tl & (E0 & R0 & Sp) & Edge) Loss.
destruct B as(e & r & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
unfold active_child in Ev,Et;rewrite Et in Ev;injection Ev as <-.
rewrite Ct in Cur;injection Cur as <-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l & X) & _).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct Rt as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:current_chain s ev rec tail).
{ exact(conj A(conj C(transport_spill_links t s ev rec _ _ Spill
(proj1(nested_link_cells _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:tail_full s tail).
{ refine(tail_full_frame t s root stack ev rec tail hp N Full Hp (eq_sym Dom) _ _ _).
- intros low (h & PH & Bound);exists h;rewrite <-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,frame_slot_offset in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p1 r1 a _ _ Bound;symmetry;apply Low;lia. }
unfold active_child in E0;rewrite Et in E0;injection E0 as <-;rewrite Ct in R0;injection R0 as <-.
pose proof(chain_determined t ev rec _ Spill _ Sp)as Eq;injection Eq as <-.
split;[exists ev,rec,tail;auto|].
destruct(saved_position root stack ev rec tail r0 p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(nested_records_above _ _ _ _ _ N p prev I)as(Above0 & Fp).
assert(High:above_active_frame s t ev).
{ intros q H;apply Obs;split;[now right|].
intro Eq1;rewrite Eq1,frame_slot_offset in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Prev p prev I)as Pk.
destruct Loss as[(ws & item & b & len & c & j & Cache & Alloc & Rest)|(l0 & Slot & Tiny)].
- left;exists ws,item,b,len,c,j;split;[|exact(conj(parked_allocations_high s t ev p prev High Fp Above0 Pk b len Alloc)Rest)].
destruct Cache as(h & H & Aligned & Cap & Floor & Ready).
unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
exists hp;split;[unfold heap_ptr_at;rewrite <-Key;exact Hp|].
refine(conj Aligned(conj Cap(conj Floor _))).
refine(cache_regions_frame t s hp hp ws item Ready (N.le_refl _) (eq_sym W) (eq_sym Dom) (eq_sym Be) _).
intros base bytes q Region Within;symmetry;apply Low.
pose proof(cache_regions_fit t hp ws item Floor Ready base bytes Region);unfold contained_word in Within;lia.
- destruct Pk as(tab & k & n1 & o & cap & size & stride & Tab & _ &
(A1 & B1 & D & E & F) & (v & data & count & max & V & _ & _ & Room & _) & Lower & Above & _).
specialize(Above v V).
pose proof Fp as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(Keep:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->gas_cell t q i=gas_cell s q i).
{ intros q i H End;unfold gas_cell;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Keep in Slot by lia;rewrite V in Slot;injection Slot as <-.
rewrite Keep in Tiny by lia;right;exists v;auto.
Qed.

Lemma suspended_handler (start x y:S) bs pl rows n bo arr tx log buf address msg fence first lo r0 p:
mapped x ->record_launch x y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
parked_edge y r0 p ->suspended_loss y p msg ->
launch_handler x y (fun _ _ t _=>parked_edge t r0 p /\suspended_loss t p msg).
Proof.
intros M Launch Post Edge Loss.
destruct(launch_handler_run x y M Launch)as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & _ & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
destruct Suffix as[(v & _ & Fin)|(exn & z & u & _ & Z & Err & Catch & Fin)].
- split;[exact(move_edge y t r0 p (eq_sym Fin) Edge)|].
change(suspended_loss(state_frame t)p msg);rewrite <-Fin;exact Loss.
- pose proof(mapped_preserved _ _ _ _ Hr Mh)as Mt.
destruct(catch_refund start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(ev & rec & A & C & W).
refine(suspended_refund_back start t y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r0 p
Post A C W _ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(state_frame z));rewrite Z;exact Mt).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_error_call,z)(proj1 Mz) eq_refl _ _ Catch).
Qed.

Lemma suspended_launch (start a y:S) bs pl rows n bo arr tx log buf address msg fence first lo r0 p:
mapped a ->record_launch (dec_clock a) y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
reserved_full_head start a bs tx msg fence first ->readable_saved bs tx msg fence first a ->
suspended_clear a msg ->parked_edge y r0 p ->suspended_loss y p msg ->
launch_handler (dec_clock a) y (fun _ h t _=>
parked_edge t r0 p /\suspended_loss t p msg /\suspended_writer h t pl bs msg r0 p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws")).
Proof.
intros M Launch Post Res Saved Clear Edge Loss.
destruct(suspended_handler start (dec_clock a) y bs pl rows n bo arr tx log buf address msg fence first lo r0 p
M Launch Post Edge Loss)as(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & En & Hr & (Park & Damage) & Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj (conj Park(conj Damage(conj _ _))) Suffix))))))))).
- destruct(first_suspended_writer start a t r0 p bs pl tx msg fence first Res Saved Clear Damage)
as[No|[(ev & Act & Fail)|Fail]].
+ left;intro E;exact(No(move_edge h a r0 p (eq_sym En) E)).
+ right;left;exists ev;split.
* unfold active_child;rewrite(f_equal globals En:globals h=globals a);exact Act.
* intro Hi;apply Fail;intros q Above;rewrite <-(f_equal memory En:memory h=memory a);exact(Hi q Above).
+ right;right;intro Keep;apply Fail;change(cache_step (state_frame h) t pl bs msg)in Keep;rewrite En in Keep;exact Keep.
- assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite En;exact M).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body(opcode_decl(w2n b)),h) (proj1 Mh)
(proj1(reached_keeps_key _ _ (proj1 ws_pointer_after_init) frame_dispatch_call (frame_call_state(before_selection(dec_clock a))pc) _ _ (proj1 M) eq_refl Path)) _ _ Hr).
Qed.
End Qz2690.

Module Qz2691.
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

Import Qz1ef9 Qz2512 Qz23c6 Qz205f Qz266c Qz22e0 Qz268f Qz2690 Qz46c Qz17c Qz325 Qz464 Qz1bc Qz1a9 Qz1b3 Qz18 Qz2ac Qz81 Qz54 Qze3 Qz5 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The child catch and opcode catch differ only in the name of the
   local passed to frame_exception. A discarded return restores locals. *)
Lemma child_catch_as_handler (h u:S):
evaluate(child_catch,h)=(None,u) ->
exists z v exn,state_frame z=state_frame h /\FLOOKUP(locals z)(strlit "err")=Some exn /\
evaluate(frame_error_call,z)=(None,v) /\state_frame v=state_frame u.
Proof.
intros Run.
destruct(ordinary_call_exit _ _ h u None Run Logic.I)as(vs & p & ls & rt & rv & last & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval h)[Var Local(strlit "err2")]=Some vs)in Args.
pose proof Args as Original.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
set(z:=set_locals(FUPDATE(locals h)(strlit "err",ex))h).
assert(Arg:FLOOKUP(locals z)(strlit "err")=Some ex).
{ unfold z;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]. }
exists z,(set_locals(locals z)last),ex;split;[reflexivity|split;[exact Arg|split;[|reflexivity]]].
assert(V:extra.OPT_MMAP(eval z)[Var Local(strlit "err")]=Some[ex])by(cbn[extra.OPT_MMAP eval];rewrite Arg;reflexivity).
unfold frame_error_call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
change(code z)with(code h);change(clock z)with(clock h).
unfold child_catch in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Original,Look in Run;rewrite Look.
destruct(clock h=?0);[discriminate Run|].
rewrite fix_clock_evaluate in Run|-*.
change(set_locals ls(dec_clock z))with(set_locals ls(dec_clock h)).
rewrite Body in Run|-*.
destruct(negb _);[discriminate Run|reflexivity].
Qed.

Definition suspended_child_exit (x y:S) r p msg (Q:S->S->Prop):Prop:=
exists mid ep en z result,
reached frame_iteration x frame_finish_select mid /\
state_frame mid=state_frame x /\evaluate(epilogue_call,mid)=(None,ep) /\
eval ep kind_test=Some(ValWord(n2w 0)) /\state_frame en=state_frame ep /\
reached frame_iteration x Qz325.finish_body en /\
evaluate(Qz325.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv /\state_frame y=state_frame z) \/
exists exn,result=Exception(strlit "EvmErr")exn) /\
(forall a,w2n a+8<=scratchStart ->memory y a=memory z a) /\
Q en z /\parked_edge z r p /\suspended_loss z p msg.

Lemma suspended_cleanup (start x y:S) bs pl rows n bo arr tx log buf address msg fence first lo r p:
mapped x ->child_cleanup x y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->
parked_edge y r p ->suspended_loss y p msg ->
suspended_child_exit x y r p msg (fun _ _=>True).
Proof.
intros M (mid & fin & ep & en & z & At & X & Done & End & Go & Y & Epi & Test & Arm & Eval & Same & Visit & Exit)
Post Edge Damage.
assert(Fy:state_frame y=state_frame fin)by(rewrite Y;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
exists mid,ep,en,z.
destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & Hz & Catch & U)].
- pose proof(eq_trans Fy Frame)as F.
exists(panSem.Return rv);do 5(split;[assumption|]);refine(conj Hit(conj Return(conj (or_introl(ex_intro _ rv(conj eq_refl F))) _))).
split;[intros a _;rewrite(f_equal memory F:memory y=memory z);reflexivity|].
split;[exact Logic.I|].
split;[exact(move_edge y z r p (eq_sym F) Edge)|].
change(suspended_loss(state_frame z)p msg);rewrite <-F;exact Damage.
- exists(Exception(strlit "EvmErr")exn);do 5(split;[assumption|]);refine(conj Hit(conj Throw(conj (or_intror(ex_intro _ exn eq_refl)) _))).
destruct(child_catch_as_handler h u Catch)as(q & v & err & Q & Arg & Call & V).
pose proof(eq_trans Q Hz)as Z.
pose proof(eq_trans (eq_trans Fy U)(eq_sym V))as F.
pose proof(mapped_preserved _ _ _ _ Throw (path_mapped _ _ _ _ M Hit))as Mz.
destruct(catch_refund start z y q v err bs pl rows n bo arr tx log buf address msg fence first lo
Mz Z Arg Call F Post)as(ev & rec & A & C & W).
split;[exact(proj2(proj2(proj2(proj2(proj2(proj2 W))))))|].
split;[exact Logic.I|].
refine(suspended_refund_back start z y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p
Post A C W _ Edge Damage).
rewrite(f_equal globals F:globals y=globals v),<-(f_equal globals Z:globals q=globals z).
assert(Mq:mapped q)by(change(mapped(state_frame q));rewrite Z;exact Mz).
exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_error_call,q)(proj1 Mq) eq_refl _ _ Call).
Qed.
End Qz2691.

Module Qz2692.
Import Qz8e9 Qz927.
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

Import Qz21de Qz266b Qz2671 Qz2673 Qz2674 Qz2512 Qz2338 Qz2545 Qz267b Qz25e6 Qz267f Qz2672 Qz23c6 Qz1736 Qz21ae Qz21ab Qz21ad Qz268d Qz205f Qz182c Qz2540 Qz2515 Qz184b Qz2677 Qz21f7 Qz1f39 Qz266e Qz2691 Qz267a Qzd4 Qz46c Qz3 Qz325 Qz464 Qz44f Qz1bc Qz1a9 Qz4a Qz1b3 Qz31b Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz1631 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The child catch and opcode catch differ only in the name of the
   local passed to frame_exception. A discarded return restores locals. *)
Lemma child_catch_as_handler (h u:S):
evaluate(child_catch,h)=(None,u) ->
exists z v exn,state_frame z=state_frame h /\FLOOKUP(locals z)(strlit "err")=Some exn /\
evaluate(frame_error_call,z)=(None,v) /\state_frame v=state_frame u.
Proof.
intros Run.
destruct(ordinary_call_exit _ _ h u None Run Logic.I)as(vs & p & ls & rt & rv & last & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval h)[Var Local(strlit "err2")]=Some vs)in Args.
pose proof Args as Original.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
set(z:=set_locals(FUPDATE(locals h)(strlit "err",ex))h).
assert(Arg:FLOOKUP(locals z)(strlit "err")=Some ex).
{ unfold z;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]. }
exists z,(set_locals(locals z)last),ex;split;[reflexivity|split;[exact Arg|split;[|reflexivity]]].
assert(V:extra.OPT_MMAP(eval z)[Var Local(strlit "err")]=Some[ex])by(cbn[extra.OPT_MMAP eval];rewrite Arg;reflexivity).
unfold frame_error_call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
change(code z)with(code h);change(clock z)with(clock h).
unfold child_catch in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Original,Look in Run;rewrite Look.
destruct(clock h=?0);[discriminate Run|].
rewrite fix_clock_evaluate in Run|-*.
change(set_locals ls(dec_clock z))with(set_locals ls(dec_clock h)).
rewrite Body in Run|-*.
destruct(negb _);[discriminate Run|reflexivity].
Qed.

Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Definition scan_child_exit (x y:S) (Q:S->S->Prop):Prop:=
exists mid ep en z result,
reached frame_iteration x frame_finish_select mid /\
state_frame mid=state_frame x /\evaluate(epilogue_call,mid)=(None,ep) /\
eval ep kind_test=Some(ValWord(n2w 0)) /\state_frame en=state_frame ep /\
reached frame_iteration x Qz325.finish_body en /\
evaluate(Qz325.finish_body,en)=(Some result,z) /\
((exists rv,result=panSem.Return rv /\state_frame y=state_frame z) \/
exists exn,result=Exception(strlit "EvmErr")exn) /\
(forall a,w2n a+8<=scratchStart ->memory y a=memory z a) /\
Q en z.

Lemma scan_cleanup (start x y:S) bs pl rows n bo arr tx log buf address msg fence first lo:
mapped x ->child_cleanup x y ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo y ->

scan_child_exit x y (fun _ _=>True).
Proof.
intros M (mid & fin & ep & en & z & At & X & Done & End & Go & Y & Epi & Test & Arm & Eval & Same & Visit & Exit)
Post.
assert(Fy:state_frame y=state_frame fin)by(rewrite Y;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
exists mid,ep,en,z.
destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & Hz & Catch & U)].
- pose proof(eq_trans Fy Frame)as F.
exists(panSem.Return rv);do 5(split;[assumption|]);refine(conj Hit(conj Return(conj (or_introl(ex_intro _ rv(conj eq_refl F))) _))).
split;[intros a _;rewrite(f_equal memory F:memory y=memory z);reflexivity|].
exact Logic.I.
- exists(Exception(strlit "EvmErr")exn);do 5(split;[assumption|]);refine(conj Hit(conj Throw(conj (or_intror(ex_intro _ exn eq_refl)) _))).
destruct(child_catch_as_handler h u Catch)as(q & v & err & Q & Arg & Call & V).
pose proof(eq_trans Q Hz)as Z.
pose proof(eq_trans (eq_trans Fy U)(eq_sym V))as F.
pose proof(mapped_preserved _ _ _ _ Throw (path_mapped _ _ _ _ M Hit))as Mz.
destruct(catch_refund start z y q v err bs pl rows n bo arr tx log buf address msg fence first lo
Mz Z Arg Call F Post)as(ev & rec & A & C & W).
split;[exact(proj2(proj2(proj2(proj2(proj2(proj2 W))))))|].
exact Logic.I.
Qed.

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qz325.finish_body).

Theorem scan_creation_only x y:
mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->
readable_launcher bs tx msg fence first x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->
scan_child_exit (dec_clock x)y (fun _ _=>True) ->
scan_child_exit (dec_clock x)y (fun en z=>
cache_header_write en z pl bs /\
exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\gas_cell en ptr 16=panSem.Word(n2w 2)).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache
(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & _).
exists mid,ep,en,z,result;do 9(split;[assumption|]);
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x (dec_clock x) eq_refl GoodX)as Old.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
assert(Write:cache_header_write en z pl bs).
{ refine(pop_header_write start x y en z bs pl rows n bo arr tx log buf address msg fence first lo kb Mx Iter Cx Cy Cache _ NoCache).
intros q End;apply Tail.
destruct(proj1(proj1(proj1(proj2(proj2 Bx)))))as(hp & _ & _ & _ & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Cap;lia. }
split;[exact Write|].
destruct Rows as(child & rec & parent & prev & kind & message & rest & Chain & Link & Nk & Ahead & Cur & Tag & JointRows).
destruct(classic(kind=n2w 2))as[->|Kind];[exists rec;auto|].
destruct(protected_continuation start bs pl rows n bo arr tx log buf msg fence first packet address
x en child rec _ parent prev kind message Bx H Chain Link)as(Act & LinkEn).
exfalso;refine(ordinary_descriptor_safe bs pl rows n bo arr tx log buf address msg fence first lo
start head x en z child rec parent prev kind message rest result cell dir floor packet stop kb
Bx Chain H Before After Me Ge _ Act Cur LinkEn Ahead Fence Pl Bo Ce Kind _ Run Write).
2:{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) mid X).
destruct Old as((_ & Active) & _).
destruct(Active child (proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(path_clock_bound _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
destruct(cleanup_entry start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en (path_mapped _ (dec_clock x) _ _ Mx At)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same)
as[(Entry & Live)|(ptr & Rc & Two)].
- exact Entry.
- rewrite Cur in Rc;injection Rc as <-;rewrite Tag in Two;exfalso;apply Kind;now injection Two.
Qed.
End Cleanup.

Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qz325.finish_body).

Definition scan_successful_pop x en z:Prop:=
cache_header_write en z pl bs /\
exists child rec parent prev message result rest,
return_parent x en child rec parent prev (n2w 2) message rest /\
parked_return_entry bs pl rows n bo arr tx log buf msg fence first en /\
evaluate(body,en)=(Some result,z) /\
normal_creation head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en z child rec parent prev message result.

Theorem scan_success_only x y:
mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->
readable_launcher bs tx msg fence first x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->
scan_child_exit (dec_clock x)y (fun _ _=>True) ->
scan_child_exit (dec_clock x)y (scan_successful_pop x).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost.
destruct(scan_creation_only start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x y Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost)
as(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & (Write & ptr & Rc & Two)).
exists mid,ep,en,z,result;do 9(split;[assumption|]);
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x (dec_clock x) eq_refl GoodX)as Old.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
split;[exact Write|].
destruct(selected_parent start x ep en (proj1(proj2 Bx)) Test Same H)
as(child & rec & parent & prev & kind & message & rest & Target).
pose proof Target as(Chain & Link & Nk & Fc & Rlo & Rhi & Ahead & Fr & Gap & Act & Cur & Lk).
rewrite Cur in Rc;injection Rc as <-;rewrite(proj1(proj2(proj2 Lk)))in Two;injection Two as ->.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
pose proof(switched_return_bank start x en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain H eq_refl Fr)as Bank0.
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo (dec_clock x) mid X).
destruct Old as((_ & Active) & _).
destruct(Active child (proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(path_clock_bound _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
pose proof(cleanup_parked start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en (path_mapped _ (dec_clock x) _ _ Mx At)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia) Sep Bank Joint Ready Epi Test Same)
as Entry.
exists child,rec,parent,prev,message,result,rest;refine(conj Target(conj Entry(conj Run _))).
apply NNPP;intro Fail.
assert(Le:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(w & t & ls & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor).
exists prior;split;[now exists rn,ls|exact Floor]. }
pose proof(failed_creation_early x en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest Me Ge Le Fit Before After Low Addr Bank0 Entry Target Flow Run Fail)as Keep.
destruct Write as(ws & item & (hp & _ & _ & _ & Base & _) & Early & Tab & EndTab & Bad).
unfold sourceBase in Base.
destruct Bad as[Change|(i & I & Change)];apply Change;unfold gas_cell;apply Keep;
try (cbn in I);rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Cleanup.

Theorem no_scan_pop_write input ctxt s0 k lower sys head pre t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let lo:=w2n packet+96 in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start main sys ->
reached main sys frame_iteration (dec_clock pre) ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->storage_key_order bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start pre ->
readable_launcher bs tx msg fence first pre ->
log_packet_head pre bs pl rows n bo arr tx log buf address msg fence first lo ->
~scan_child_exit (dec_clock pre) t
(scan_successful_pop head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre).
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder
Fit Low Addr Pl Bo G Layout Bx Ready GoodX
(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & Q).
destruct Q as(Write & child & rec & parent & prev & message & ret & rest & Target & Entry & Finish & Normal).
rewrite Run in Finish;injection Finish as <-.
pose proof Target as(Chain & Link & Nk & Fc & Rlo & Rhi & Ahead & Fr & Gap & Act & Cur & Lk).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M0 Sys) SysIter)as Mp.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo pre (dec_clock pre) eq_refl GoodX)as Old.
destruct(cleanup_epilogue start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
pre mid ep en Mp G Layout Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
pose proof(switched_return_bank start pre en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain H eq_refl Fr)as Bank0.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
destruct Layout as(w & t0 & items & Work0 & _ & _ & _ & _ & _ & prior & (rn & Data) & Base0).
assert(L:beacon_live bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[now exists rn,items|exact Base0]. }
pose proof(beacon_epilogue_records bs pl rows n bo arr tx log buf msg fence first address lo mid ep (path_mapped _ _ _ _ Mp At)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo pre mid X L)
Before After Low Addr Epi)as Restore.
pose proof(call_records_trans pre mid en tx msg (call_records_frame pre mid tx msg X)
(call_records_trans mid ep en tx msg Restore(call_records_frame ep en tx msg Same)))as Calls.
assert(Matched:gas_cell pre child 112=panSem.Word message).
{ apply NNPP;intro Bad;apply(creation_matches pre (proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct Write as(ws & item & C & Early & Tab & EndTab & Bad).
destruct Ce as(w1 & t1 & ls & Work & _ & _ & _ & Pref & _).
destruct(live_cache_unique en ws item w1 t1 C (proj1 Pref))as(-> & ->).
assert(BaseWs:88<=w2n ws).
{ destruct C as(_ & _ & _ & _ & Bound & _);unfold sourceBase in Bound;lia. }
pose proof(normal_at_selection_band ws input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Work BaseWs ltac:(lia) ltac:(lia) M0 Base Sys (reached_trans _ _ _ _ _ _ SysIter Hit)
U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder (proj1(proj2 Bx)) H Calls R
(proj1 Ready child (proj1 Chain)) Matched Entry Target Normal Bank0 Pl Bo Flow)as Keep.
destruct Bad as[Change|(i & I & Change)];apply Change;unfold gas_cell;apply Keep;
try (cbn in I);rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Qz2692.

Module Qz2693.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1af8 Qz2176 Qz1ef9 Qz1c09 Qz22c6 Qz258e Qz22e0 Qz22e5 Qz1f31 Qz1f39 Qz266e Qz268e Qz17c Qz189e Qz1899 Qz1a9 Qz1b3 Qz1b0 Qz18 Qz1374 Qz2c Qz15af Qz81 Qz54 Qz55 Qz1be6 Qze3 Qz5 Qz670 Qzd2a Qz1e Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Lemma cursor_cache_step (s t:S) hp ws item pl bs msg:
w2n pl<=w2n msg ->w2n pl<=w2n ws ->live_cache s ws item ->cache_locations pl bs msg item ->
heap_ptr_at s hp ->heap_ptr_at t hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
cache_step s t pl bs msg.
Proof.
intros PM PW Cache Loc Ptr Top W D B Words.
exists hp,ws,item,item;split;[exact Ptr|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|]]]].
destruct Cache as(h & H & Al & Max & Low & Ready).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists hp;refine(conj Top(conj Al(conj Max(conj Low _)))).
refine(cache_regions_frame s t hp hp ws item Ready (N.le_refl _) W D B _).
intros base bytes a Region Fit.
pose proof(cache_regions_fit s hp ws item Low Ready base bytes Region).
change(w2n heap_limit)with scratchStart in Max.
unfold contained_word in Fit;apply Words;[|lia].
destruct Region as[(-> & _)|I];[lia|destruct(Loc base bytes I);lia].
Qed.

Lemma interval_cache_step (s t:S) hp ws item pl bs msg:
w2n pl<=w2n msg ->w2n pl<=w2n ws ->live_cache s ws item ->cache_locations pl bs msg item ->
heap_ptr_at s hp ->heap_ptr_at t hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->
cache_step s t pl bs msg.
Proof.
intros PM PW Cache Loc H Top W D B Keep.
refine(cursor_cache_step s t hp ws item pl bs msg PM PW Cache Loc H Top W D B _).
destruct Cache as(h & Ptr & _ & Max & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
change(w2n hp<=scratchStart)in Max;intros a L R;apply Keep;lia.
Qed.

Theorem suspended_after_arith input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->mapped x ->reached Qz1e.entry_call start frame_iteration (dec_clock x) ->
digit_workspace_before start pl ->w2n pl+64<=w2n bs ->
reserved_full_head start x bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
parked_edge t r p ->suspended_writer x t pl bs msg r p ->
saved_pending (dec_clock x) t j after_load_filter ->saved_pending (dec_clock x) t j after_arith_filter.
Proof.
intros D start M Mx At Digits PL (((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & Chain)
(ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _) Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Ar.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Chain ev rec tail(conj Ev(conj Cur Spill)))as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(log_arith_checks op Ar)as(Check & Price).
pose proof(arithmetic_frame_banks input ctxt s0 k en u ev rec (w2w op) D Hit Price Fetch Mx Fr Gap Live Call)as Bank.
assert(Bt:bank_words x t ev rec).
{ refine(bank_words_data x u t ev rec _ Bank).
change(memory_globals(state_frame t)=memory_globals(state_frame u));now rewrite End. }
refine(observed_safe x t ev rec tail root stack r p pl bs msg (conj Ev(conj Cur Spill)) Nest
(proj1(proj1 Bt))(proj2 Bt) _ Edge Bad).
change(cache_step x (state_frame t) pl bs msg);rewrite End.
assert(Placed:driver_stack_placed en)by(exists ev,rec;exact(conj Fr(conj Low(conj Gap(proj1 Live))))).
destruct(arithmetic_interval input ctxt s0 k en u op pl D M Hit Ar Fetch Call Digits Placed)as(_ & Keys & _ & _ & Mem).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Cache as(hp & H & _).
refine(interval_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be Mem).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 Mx) eq_refl _ _ Call).
Qed.
End Qz2693.

Module Qz2694.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz209b Qz2176 Qz1ef9 Qz22c6 Qz258e Qz258f Qz2592 Qz21ab Qz2593 Qz20c4 Qz2092 Qz205f Qz205b Qz22e5 Qz1f39 Qz21a8 Qz2693 Qz266e Qz268e Qz1f4d Qz17c Qz450 Qz138d Qz189e Qz1899 Qz44f Qz1a9 Qz1b9 Qz1b3 Qz1b0 Qz8b1 Qzd52 Qz1582 Qz2065 Qz18 Qz1b0f Qz1b11 Qz1374 Qz2c Qz1b1e Qz10 Qz15af Qz1afe Qz1afa Qz81 Qz54 Qz1be6 Qze3 Qz5 Qzd2a Qz1e Qzc Qz159 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem scan_after_load input ctxt s0 clock0 (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock clock0 s0 in
let s:=dec_clock x in
reached Qz1e.entry_call start frame_iteration s ->
mapped x ->reserved_full_head start x bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
~cache_step x t pl bs msg ->saved_pending s t k after_load_filter.
Proof.
intros D start s At M (((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _)
(ws & item & _ & _ & _ & _ & Loc & (Cache & _) & _) Run Work Bad.
pose proof(proj1 Live)as(Ev & Cur & _).
pose proof Cache as(hp & H & A & Max & _).
destruct(classic(cleanup_step s t k))as[Finish|Go];[now left|right].
destruct(frame_iteration_split s t k(proj1 M)Run Work)as[Finish|(pc & u & op & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
set(en:=frame_call_state(before_selection s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(reached_iteration_dispatch frame_iteration s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc)
(conj Call(conj End _))))).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
assert(Fail:~priced_stack_at en op).
{ intro Price;apply Bad.
change(cache_step x (state_frame t) pl bs msg);rewrite End.
exact(priced_cache_step en u ev rec hp ws item pl bs msg op Cache Loc H Price Fetch M Fr Low Gap(proj1 Live) Call). }
split.
- destruct(extended_bank_byte(w2n op))eqn:C;[|exact(outside_bank op C)].
exfalso;exact(Fail(or_introl(bank_priced op C))).
- split;[intro E;exact(Fail(or_intror(or_introl E)))|].
split;[intro E;exact(Fail(or_intror(or_intror E)))|].
assert(No:~(w2n op=53 \/exists c,w2n op=jump_byte c)).
{ intro Test;apply Fail;left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]. }
exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))).
Qed.

Theorem scan_after_arith input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->mapped x ->reached Qz1e.entry_call start frame_iteration (dec_clock x) ->
digit_workspace_before start pl ->w2n pl+64<=w2n bs ->
reserved_full_head start x bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending (dec_clock x) t j after_load_filter ->saved_pending (dec_clock x) t j after_arith_filter.
Proof.
intros D start M Mx At Digits PL (((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & Chain)
(ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _) Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Ar.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Chain ev rec tail(conj Ev(conj Cur Spill)))as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(log_arith_checks op Ar)as(Check & Price).
apply Bad.
change(cache_step x (state_frame t) pl bs msg);rewrite End.
assert(Placed:driver_stack_placed en)by(exists ev,rec;exact(conj Fr(conj Low(conj Gap(proj1 Live))))).
destruct(arithmetic_interval input ctxt s0 k en u op pl D M Hit Ar Fetch Call Digits Placed)as(_ & Keys & _ & _ & Mem).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Cache as(hp & H & _).
refine(interval_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be Mem).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 Mx) eq_refl _ _ Call).
Qed.

Theorem scan_after_memory input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped x ->reached Qz1e.entry_call start frame_iteration (dec_clock x) ->
FLOOKUP(globals x)evm_key_name=Some(ValWord kb) ->guest_arenas x ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n pl+64<=w2n bs ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->banked_buffer_head start x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending (dec_clock x) t j after_arith_filter ->saved_pending (dec_clock x) t j after_memory_filter.
Proof.
intros D start M At Key Arena Before After PL ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _) & Pre & _)
BufHead Layout Bad [Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj (conj Other _) _)))))).
all: pose proof(proj1 Live)as(Ev & Cur & _);
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _);
pose proof(executing_stack_floor x ev rec Live)as Low;
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit;
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;
intro Test.
all: apply Bad;change(cache_step x (state_frame t) pl bs msg);rewrite End.
- destruct(lookup_keeps_cache input ctxt s0 k en u ev rec (w2n op) bs pl rows n bo arr tx log buf address msg fence first lo kb
D Hit Test Fetch M Fr Gap Live (owned_packet_frame x en _ _ _ _ _ eq_refl Pre)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) Key Call)
as(ws & item & Cache & Late).
destruct Layout as(w & q & _ & _ & _ & _ & Loc & (Old & _) & _).
destruct(live_cache_unique en ws item w q Cache Old)as(-> & ->).
pose proof Cache as(h & H & _).
exists h,ws,item,item;split;[exact H|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|exact Late]]]].
- destruct BufHead as(e & a0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
destruct Pre as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
destruct Layout as(ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _).
pose proof Cache as(hp & H & _).
pose proof Hit as HitSite;clear Hit.
assert(Facts:bank_words en u ev rec /\
(forall key,List.In key [strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\
forall a,w2n a+8<=scratchStart ->memory u a=memory en a).
{ destruct Test as[Hit|(rev & Hit)];rewrite Hit in Fetch.
- exact(conj(mload_dispatch_bank en u ev rec Fetch M Fr Gap Live Buf Arena Call)
(proj2(mload_low_dispatch en u ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Call))).
- exact(conj(output_dispatch_bank input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Gap Live Buf Arena Call)
(proj2(output_low_dispatch input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Low Gap Live Buf Arena Call))). }
destruct Facts as(Bank & Keys & Keep).

destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(interval_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be _).
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 M) eq_refl _ _ Call).
+ intros a _;apply Keep.
Qed.

Theorem scan_after_range input ctxt s0 k (x t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->mapped x ->reached Qz1e.entry_call start frame_iteration (dec_clock x) ->
guest_arenas x ->metered_head x ->w2n sponge_frontier<=w2n pl ->w2n pl+64<=w2n bs ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->banked_buffer_head start x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending (dec_clock x) t j after_memory_filter ->saved_pending (dec_clock x) t j log_writer_filter.
Proof.
intros D start M Mx At Arena Meter Sponge PL ((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _) & Pre & _)
BufHead (ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _) Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=frame_call_state(before_selection(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(read_memory_code en (w2n op)))as[Test|No].
2:{ destruct(memory_partition en (w2n op) No (log_read_case _ _ Other))as[In|(_ & Fail)];[exact In|].
exfalso;exact(proj2(proj2(meter_ranges x en Meter eq_refl)) _ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct BufHead as(e & r0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold active_child in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
pose proof Cache as(hp & H & _ & Max & _).
pose proof(keccak_ready_at_dispatch start en M (declaration_base guestAst _ s0 D) Hit)as KR.
destruct(memory_read_interval input ctxt s0 k en u (w2n op) ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap H Max Call)
as(_ & Keys & Keep).
apply Bad.
change(cache_step x (state_frame t) pl bs msg);rewrite End.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(cursor_cache_step en u hp ws item pl bs msg ltac:(lia) ltac:(lia) Cache Loc H _ _ Dom Be _).
- unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H.
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en) (proj1 Mx) eq_refl _ _ Call).
- intros a A Bound;apply Keep;lia.
Qed.
End Qz2694.

Module Qz2695.
Import Qz8e9 Qz927.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1ef9 Qz20fb Qz1c09 Qz2572 Qz25fc Qz25fe Qz260f Qz2611 Qz227b Qz20ab Qz20ae Qz21ae Qz20fc Qz21ac Qz21ab Qz21ad Qz235a Qz2092 Qz1bf4 Qz2060 Qz205f Qz21c2 Qz182c Qz22ec Qz2515 Qz25f4 Qz25ff Qz184b Qz1f50 Qz25a4 Qz259f Qz22e5 Qz25a1 Qz25a3 Qz266f Qz20c8 Qz22a7 Qz2273 Qz1f1e Qz1f39 Qz21a8 Qz266e Qz1f3a Qz1f4d Qz8b7 Qz3 Qz17c Qz138d Qz189f Qz44f Qz1684 Qz200f Qz1f4a Qzfb0 Qzd7b Qz1a9 Qz4a Qz1b3 Qz3d1 Qz8b1 Qz127b Qzd52 Qz133e Qz18 Qz1374 Qz2ac Qz5d5 Qz81 Qz129a Qz54 Qz1981 Qze3 Qz5 Qz1e Qz8f2 Qz159 Qz1631 Qz63.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import SourceSemantics Parameters.
Import Ast.
Import Parameters.
Import SourceSemantics.

Theorem scan_sload_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo s ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first s ->

storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time (((Bank & Xs) & Chain) & _) Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct Bank as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
destruct(readable_sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath (or_intror Early) PL KeyGap After O BA Low
Fr Gap Align L Key (or_introl SlotSafe) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(_ & _ & RowsT & Pt & next & Ct & GapT & LocT & Carry).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(initialized_sload_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)
as((Xt & Obs) & _).
exists hp,ws,cache,next;exact(conj Hp(conj (proj1 Prefix)(conj Loc(conj (Carry hp Hp)(proj1 Ct))))).
Qed.

Theorem scan_after_sload input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending s t j saved_self_left ->saved_pending s t j saved_sload_left.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib HeadPath PL B After O BA Low KeyGap Early Before Key Ready Layout Bad Pending.
refine(scan_exclude x t j pl bs msg saved_self_left (fun v=>v=84) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(scan_sload_dispatch input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys (reached_trans _ _ _ _ _ _ At Site) Time
(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)
(proj1(meter_ranges x en Fuel Eq))
(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)
SP Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before) _
(readable_same bs tx msg fence first x en Eq Ready)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.

Theorem located_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->target_location s ev msg bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
destruct(storage_target_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) Target)
as(cm & target & Ptr & Cell & SlotSafe & Lookup).
destruct Target as(pm & addr & Ep & Ec & K0 & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(located_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as(Stt & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
destruct(located_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exists hp,ws,cache,next;exact(conj Hp(conj (proj1 Prefix)(conj Loc(conj (Carry hp Hp)(proj1 Ct))))).
Qed.

Theorem created_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->remaining_links s tx ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->created_target s ev bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout ((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:aligned_stack s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold copy_range_check in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(load_cell_word s ev 32)A). }
pose proof Target as(pm0 & addr0 & P0 & C0 & K0 & Linit).
destruct(storage_readable_slot s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))
as(cm & target & Ptr & Cell & SlotSafe & Account).
rewrite Ptr in P0;injection P0 as <-;rewrite Cell in C0;injection C0 as <-.
destruct(creation_site s ev rec 112 Fr Gap (proj1 X) eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:sstore_word ev (ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(packet_live_rows s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo (Pack ev E))as(L0 & Live0 & Safe).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:storage_cache_gap bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit)) S). }
pose proof(reserve_active_packet s bs tx msg fence first ev rec tail C (Res ev E))as RX.
destruct(created_reserved_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target (packet_allocations s ev) items ws cache (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX (fun q I=>Safe q(proj2(Both q I))) Off112 ltac:(lia) Lev)
as(Stt & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
destruct(created_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial (ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia) Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
exists hp,ws,cache,next;exact(conj Hp(conj (proj1 Prefix)(conj Loc(conj (Carry hp Hp)(proj1 Ct))))).
Qed.

Theorem readable_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
copy_ready s ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->readable_launcher bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E & _).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm & addr & Ptr & Cell & [K|K] & Place).

- refine(located_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.

- refine(created_sstore_scan_cache input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved)) Reads Older Above Packet _).
exists pm,addr;auto.
Qed.

Theorem scan_after_sstore input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_iteration s ->
lower<=clock(snd(evaluate(main,sys))) ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
readable_launcher bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~cache_step x t pl bs msg ->
saved_pending s t j saved_sload_left ->saved_pending s t j saved_sstore_left.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Good Ready Layout Bad Pending.
refine(scan_exclude x t j pl bs msg saved_sload_left (fun v=>v=85) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(selected_buffer start x en Eq Le Bank) Sep)as(((H & Xs) & C) & _).
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l & X) & _).
refine(readable_sstore_scan_cache input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys (reached_trans _ _ _ _ _ _ At Site) Time Chain N X (C ev rec tail Chain)
(proj1(meter_ranges x en Fuel Eq))
(joint_frame bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)
SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before) _ Older Above Stop
(readable_same bs tx msg fence first x en Eq Ready)
(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.

Theorem scan_after_log (start x t:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf address msg fence first lo kb j:
let s:=dec_clock x in
mapped start ->reached Qz1e.entry_call start frame_iteration s ->
guest_arenas x ->log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
separated_head start bs pl rows n bo arr tx log buf address msg fence first lo x ->
banked_buffer_head start x ->metered_head x ->
~cache_step x t pl bs msg ->
saved_pending s t j saved_sstore_left ->saved_pending s t j saved_log_left.
Proof.
intros s M At Ax Good La Before After Sep Bank Fuel Bad Pending.
refine(scan_exclude x t j pl bs msg saved_sstore_left (fun v=>160<=v<=164) Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
pose proof(storage_layout_frame start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq La)as Layout.
assert(Arena:guest_arenas en)by(change(guest_arenas(state_frame en));rewrite Eq;exact Ax).
pose proof(proj1(meter_ranges x en Fuel Eq))as Copy.
assert(Ready:log_layout_ready en bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(log_layout_ready en bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(active_packet_clear en bs pl rows n bo arr tx log buf address msg fence first lo (proj1 Head)(proj1(proj2 Head))).
refine(log_layout_obstruction start en bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(scratch_log_layout en bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(selected_buffer start x en Eq Le Bank)as Bn.
destruct(separated_selection start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)
as(((B & Xs) & _) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:placed_frame_buffer en ev).
{ destruct Bn as(e & rr & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold active_child in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(copy_cells en ev Buf Arena (Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(load_cell_word en ev 16)as H16.
pose proof(ex_intro _ _ (conj H32 Align):len_aligned en ev)as Al.
destruct(log_meter_dispatch start en u root stack ev rec tail l (w2n op) _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St & Obs) & _).
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Rows).
destruct Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep0).
pose proof X as(_ & (Act & _) & _ & L88).
pose proof(log_cache_storage en ev rec l bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ws item Act L88 Ev (proj1 Ready) Cache Lay)as Storage.
destruct(log_protected_dispatch start en u root stack ev rec tail l (w2n op) _ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & Bs & Ts & Keep & _ & stop & Ptr & A & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Be & _).
exists hp,ws,item,item;split;[exact(proj1 Lay)|split;[exact Cache|split;[exact Loc|split;[intros F Away _;exact Away|]]]].
destruct Cache as(h & H & _ & _ & Low & C).
pose proof(proj1 Lay)as H0;unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact A|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(cache_regions_frame en u hp stop ws item C (proj1 Bounds) _ D Be _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,en)(proj1 Men) eq_refl _ _ Call).
- intros base len a Region Fit;apply Keep;right;exists base,len;auto.
Qed.
End Qz2695.

Module Qz2696.
Import Qze2e.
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
Import Qz266b Qz2512 Qz21ae Qz21ad Qz2092 Qz2060 Qz205f Qz182c Qz2515 Qz22de Qz25a8 Qz266f Qz2692 Qz2694 Qz2695 Qz1f39 Qz21a8 Qz266e Qz8b7 Qz3 Qz450 Qz138d Qz325 Qz44f Qz1b9 Qz1b3 Qz1b4 Qz189a Qzd52 Qz133e Qzf46 Qzf Qz18 Qz1da Qzdf7 Qz2e5 Qz2ac Qz5d5 Qz10 Qz81 Qze3 Qz5 Qzd2a Qz1e Qzc Qz8f2 Qz1631 Qz63.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qz325.finish_body).

Local Abbreviation Valid:=(fun x:S=>Layout x /\G x /\Good x /\Boundary x /\
readable_launcher bs tx msg fence first x /\guest_arenas x /\metered_head x /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb)).

Lemma scan_boundary input ctxt s0 k sys lower (a b:S) j:
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(block_key_address bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1e.entry_call start driver head ->mapped head ->mapped start ->digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n pl ->w2n kb+128<=w2n pl ->
input_nibble_order start pl ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->lo<=w2n stop ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->
Qzf46.driver_prefix head a ->enters_loop frame_guard a=true ->
evaluate(frame_iteration,dec_clock a)=(None,b) ->source_work statement_steps frame_iteration(dec_clock a)=Some j ->
Valid a ->joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock b) ->
~cache_step a b pl bs msg ->cleanup_step (dec_clock a) b j \/record_launch (dec_clock a) b.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Fit Before After Addr P O I W Va Post Writer.
apply saved_boundary.
pose proof Va as(La & Ga & GoodA & (Sep & Bank & Joint) & Ready & Arena & Fuel & Key).
pose proof(proj1(proj2(proj2 Ready)))as Read.
pose proof(proj2(proj1(proj2 Ga)))as Fields.
pose proof(proj1 Sep)as ReservedHead.
destruct(frame_loop_enter a O)as(w & Enter & Pos & Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(buffer_prefix_reached head a P))as Loop.
assert(AtA:reached Qz1e.entry_call start frame_iteration(dec_clock a))
by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl)).
pose proof(path_mapped _ _ _ _ Mh (buffer_prefix_reached head a P))as Ma.
rewrite Start in AtA,ReservedHead,La,Sep,Bank,Mstart,Digits,Sys,Unpaired,Pairs,Nib.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
refine(scan_after_destruct input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)
(readable_same bs tx msg fence first a (dec_clock a) eq_refl Ready)
(proj1(proj2 Ga))
(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo a (dec_clock a) eq_refl GoodA)
Before After (storage_layout_frame _ a (dec_clock a) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)
Post
(separated_tick (set_clock k s0) bs pl rows n bo arr tx log buf address msg fence first lo a Sep)
(selected_buffer _ a (dec_clock a) eq_refl ltac:(change(clock a-1<=clock a);lia) Bank) Joint Writer _).
refine(scan_after_log (set_clock k s0) a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
Mstart AtA Arena GoodA La Before After Sep Bank Fuel Writer _).
refine(scan_after_sstore input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D Mstart (declaration_base guestAst _ s0 D) Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path) PL Before After
OutOrder BA Limit KeyGap Kpl Ga Key Addr ltac:(lia) Len GoodA Ready La Writer _).
refine(scan_after_sload input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D Mstart (declaration_base guestAst _ s0 D) Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib (ex_intro _ driver Path) PL Before After
ltac:(lia) BA ltac:(lia) KeyGap Kpl Ga Key Ready La Writer _).
refine(scan_after_self input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) Fields Before After La Sep Bank Joint Ready Writer _).
refine(scan_after_tstore input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys MainIter Unpaired Pairs TimeSys Before After Fields Key Kpl PL La Sep Bank Joint Fuel Writer _).
refine(scan_after_accounts input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Sys (reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))
Unpaired Pairs TimeSys ltac:(lia) Before After KeyGap Sep Bank Joint La Fuel Writer _).
refine(scan_after_range input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Mstart Ma AtA Arena Fuel SP PL Sep Bank La Writer _).
refine(scan_after_memory input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Ma AtA Key Arena Before After PL Sep Bank La Writer _).
refine(scan_after_arith input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j
D Mstart Ma AtA Digits PL ReservedHead La Writer _).
exact(scan_after_load input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D AtA
(path_mapped _ _ _ _ Mh (buffer_prefix_reached head a P)) ReservedHead La I W Writer).
Qed.
Lemma scan_launch_only input ctxt s0 k sys lower (a b:S):
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(block_key_address bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1e.entry_call start driver head ->mapped head ->mapped start ->digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n pl ->w2n kb+128<=w2n pl ->
input_nibble_order start pl ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->lo<=w2n stop ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->
Qzf46.driver_prefix head a ->enters_loop frame_guard a=true ->
evaluate(frame_iteration,dec_clock a)=(None,b) ->enters_loop frame_guard b=true ->
Valid a ->Layout b ->Boundary b ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
~cache_step a b pl bs msg ->record_launch (dec_clock a) b.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Fit Before After Addr P O I N Va Lb PostB Low Pl Bo NoCache.
destruct(source_work_total statement_steps frame_iteration(dec_clock a))as(j & W).
destruct(scan_boundary input ctxt s0 k sys lower a b j Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits
PL SP Kpl Nib OutOrder BA Limit OrderK Len Fit Before After Addr P O I W Va (proj2(proj2 PostB)) NoCache)
as[Finish|Launch];[|exact Launch].
pose proof Va as(La & Ga & GoodA & (Sep & Bank & Joint) & Ready & Arena & Fuel & Key).
destruct(frame_loop_enter a O)as(w & Enter & Pos & Cl).
pose proof(path_mapped _ _ _ _ Mh (buffer_prefix_reached head a P))as Ma.
pose proof(reached_trans _ _ _ _ _ _ Path(buffer_prefix_reached head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
exfalso;pose proof(Qz2512.continuing_cleanup (dec_clock a) b j Ma I N Finish)as Clean.
assert(Fence:w2n bs<=w2n fence).
{ destruct(proj1(proj1 Ga))as(_ & _ & _ & _ & _ & _ & _ & BT & TF & _);lia. }
subst start.
apply(no_scan_pop_write input ctxt s0 k lower sys head a b
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb
D Mstart (declaration_base guestAst _ s0 D) Sys MainIter Unpaired Pairs TimeSys
PL Before After OutOrder BA Limit SP Nib (initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path) OrderK Fit Low Addr Pl Bo Ga La
(conj Sep(conj Bank Joint)) Ready GoodA).
refine(scan_success_only (set_clock k s0) head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
a b Ma Ga (proj1 Va) Lb GoodA (proj1(proj2(proj2(proj2 Va)))) Ready
Fit Before After Low Addr Fence Pl Bo I NoCache _).
exact(scan_cleanup (set_clock k s0) (dec_clock a) b bs pl rows n bo arr tx log buf address msg fence first lo
Ma Clean (proj1 PostB)).
Qed.
End Cleanup.
End Qz2696.

Module Qz2697.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz1c12 Qz1c09 Qz1c13 Qz1f31 Qz8b7 Qz1b0b Qzd62 Qzdf7 Qzf0d Qz670 Qzc08 Qz8f2 Qz159 Qzc06 Qzc0d.
Open Scope N_scope.
Import alignment.

Import Parameters.

(* Only the relocated segments need dynamic separation. The original
   storage cache and the ws record lie in the protected input prefix. *)
Definition scan_high_arrays (msg:word 64) item p k:=
instance_segments item p k /\w2n msg+176<=w2n p.

Lemma scan_cache_from_high {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop ws item h:
let base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=add_interval base packet stop in
sourceBase<=w2n ws ->w2n ws+40<=w2n bs ->storage_key_order bs tx ->
heap_ptr_at s h ->witness_storage_cache s h ws item ->cache_locations pl bs msg item ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item) ->
cache_prefix s ws item (block_key_address bs) bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros base owns Low End (L & U) H Ready Loc Base High.
destruct(combine_runtime_regions s bs tx msg fence first _ _ Base High)
as(hp & os & fs & ws0 & Ptr & Al & Max & Bt & Tf & Fm & Mf & Fh & Bs & Ts & Bl & Tx & Warm & Gr & ND & Bounds).
assert(hp=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
assert(Band:forall b k,cache_regions ws item b k ->
(88<=w2n b /\w2n b+k<=w2n bs) \/scan_high_arrays msg item b k).
{ intros b k [(-> & ->)|J];[left;unfold sourceBase in Low;lia|].
destruct(Loc b k J)as[(_ & E)|After];[|right;exact(conj J After)].
destruct Ready as(_ & _ & _ & _ & Start & _ & Wide & Live).
pose proof(table_contents_segments s h _ _ _ _ Live Start Wide b k J);left;lia. }
assert(Key:cache_key_apart ws item bs).
{ intros b k I;specialize(Band b k I);unfold scan_high_arrays,segment_apart in *;lia. }
refine(conj(ex_intro _ h(conj H(conj Al(conj Max(conj Low Ready)))))(conj Key(conj _ _))).
- intros b k J;specialize(Key b k J);unfold segment_apart in *;lia.
- exists h,os,fs,ws0;split.
+ do 13(split;[assumption|]);split;[|split;[exact ND|intros b k J;exact(Bounds b k(or_introl(or_introl J)))]].
split;[|exact(proj2 Gr)];intros q I;split;[exact(proj1(proj1 Gr q I))|].
intros b k p len J;exact(proj2(proj1 Gr q I)b k p len(or_introl(or_introl J))).
+ intros q I b k p len J S.
destruct(Band b k J)as[(B & E)|A];[|exact(proj2(proj1 Gr q I)b k p len(or_intror A)S)].
assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
pose proof(proj2(proj1 Gr q I)_ _ p len(or_introl Q)S)as Apart.
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.
End Qz2697.

Module Qz2698.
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
Import extra.
Import HostMemory.
Import Qz1ef9 Qz1c09 Qz21ab Qz1f39 Qz266e Qzd4 Qz17c Qz4a Qz1b3 Qz18 Qzed2 Qze96 Qz5 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz267a Qz2697 Qz20f6 Qzc0d Qz1b4 Qzf46 Qz2e5 Qzf Qz54 Qz1c13 Qz159 Qz1 Qzc Qzf0d Qzd62 Qz670.

Definition packet_clear (s:S) (packet:word 64):Prop:=
forall ws item,live_cache s ws item ->forall b len,instance_segments item b len ->segment_apart b len packet 96.

Lemma packet_clear_initial (s:S) bs packet ws item:
witness_storage_cache s bs ws item ->w2n bs<=w2n packet ->packet_clear s packet.
Proof.
intros C Bound w next (hp & _ & _ & _ & Low & K & (_ & Slot) & _ & _ & B & W & St & T).
pose proof C as(Key & (_ & At) & _ & _ & B' & W' & S' & T').
rewrite K in Key;injection Key as <-.
rewrite Slot in At;injection At as Same.
pose proof(read_reusable_instance s bs item
(conj B'(conj W'(conj S'(fresh_contents_reusable _ _ _ _ _ _ T')))))as X.
pose proof(read_reusable_instance s hp next
(conj B(conj W(conj St(fresh_contents_reusable _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;rewrite X in Y;subst next.
intros b len Seg;left;pose proof(cache_regions_fit s bs _ item Low C b len(or_intror Seg));lia.
Qed.

Lemma packet_clear_step (s t:S) bs tx msg fence first owns packet stop pl:
runtime_tables_owning s bs tx msg fence first (add_interval owns packet stop) ->
w2n packet+96<=w2n stop ->packet_clear s packet ->cache_step s t pl bs msg ->packet_clear t packet.
Proof.
intros(h & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
Size Old (hp & ws & item & next & Ptr & C & Loc & Carry & New) w q Live b len Seg.
destruct(live_cache_unique t ws next w q New Live)as(-> & ->).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl))).
assert(A:apart_from(fun c k=>c=packet /\k=96)item).
{ intros c k d j (-> & ->) Sg;specialize(Old ws item C d j Sg);unfold segment_apart in *;lia. }
destruct(Carry _ A ltac:(intros c k (-> & ->);lia) packet 96 b len(conj eq_refl eq_refl)Seg);unfold segment_apart;auto.
Qed.

Lemma packet_clear_prefix (start head:S) bs pl rows n bo arr tx log buf address msg fence first owns packet stop lower:
packet_clear head packet ->w2n packet+96<=w2n stop ->
(forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
mapped x /\runtime_tables_owning x bs tx msg fence first (add_interval owns packet stop) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb) ->
(forall x y,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<clock y ->
packet_clear x packet ->cache_header_write x y pl bs ->~cache_step x y pl bs msg ->packet_clear y packet) ->
forall x,Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->packet_clear x packet.
Proof.
intros Seed Size Ready Write x Pr;induction Pr as[|a b P IH On Step];intros Again Lt.
- exact Seed.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(M & Tables & kb & A).
destruct(classic(cache_step a b pl bs msg))as[Keep|Fail].
+ exact(packet_clear_step a b bs tx msg fence first owns packet stop pl Tables Size IH Keep).
+ apply(Write a b P On Step Again Lt IH);[|exact Fail].
destruct(Ready b (prefix_next _ _ _ P On Step) Again Lt)as(_ & _ & kb' & B).
destruct A as(ws & item & L & W & PW & Placed & Loc & C & Rest).
destruct B as(w & next & _ & _ & _ & _ & _ & (New & _) & _).
pose proof(proj1 C)as Cache.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & (_ & At) & _ & Base & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_iteration,dec_clock a) (proj1 M) eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Id & End & _).
unfold gas_cell in At;rewrite Id in At;injection At as ->.
exists ws,item;refine(conj Cache(conj PW(conj Base(conj End _)))).
apply NNPP;intro Same;apply Fail.
pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away.
Qed.
End Qz2698.

Module Qz2699.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz1280 Qz1cfc Qz217b Qz1f0b Qz2221 Qz218c Qz2191 Qz223c Qz1f39 Qz8b7 Qz3 Qz1 Qz188a Qz1d01 Qz44f Qz23 Qz1299 Qz1296 Qzd52 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz129a Qzf19 Qz54 Qze3 Qze97 Qz5 Qz1e Qz8f2 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_lookup_placed input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->placed_prefix ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
placed_prefix ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr Mode Run.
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
assert(Key:lookup_key en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(heap_account_read_frame true ex en tx target eq_refl A)(heap_block_read_frame ex en bs target eq_refl B)). }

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
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qze3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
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

Theorem setup_lookup_storage address lo kb input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64) buf msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
executing_stack_state ex ev rec ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
storage_layout start ex bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start ef bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start builder Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run
(ws & row & items & Work & PW & Placed & Loc & Cache & Sep & Rows).
destruct(setup_lookup_frames input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run)as(_ & _ & R & _).
destruct(ext_code_lookup_placed input ctxt s0 k sys ex ef v lower ws row kb bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P Time Sponge Work (conj Placed Cache) RM C Idx Order Addr Mode Run)as(Pt & Ct).
exists ws,row,items;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Sep (R _ _ _ _ _ Rows))))))).
Qed.
End Qz2699.

Module Qz269a.
Import Qz21ab.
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
Import HostMemory.
Import asm.
Import Ast HostMemory.
Import extra.
Import alignment.
Import lemmas.
Import SourceSemantics Parameters.
Import Qzd65 Qz1c09 Qz1f0d Qz1c13 Qz262a Qz1f38 Qz20f7 Qz223e Qz25ee Qz2698 Qz2680 Qz222b Qz223c Qz2699 Qz1f31 Qz1c32 Qz1f1e Qz1f39 Qz2151 Qz8b7 Qz3 Qz1 Qz188a Qz1386 Qz44f Qz184e Qzd52 Qz12bc Qz1ba Qz127e Qz1c74 Qz1321 Qzdf7 Qz5d5 Qz1390 Qz81 Qz11c8 Qz129a Qz54 Qze99 Qze97 Qz5 Qz670 Qzc08 Qz1e Qz8f2 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition scan_storage_layout {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb :=
exists ws item L,witness_cache_after_workspaces start ws /\w2n pl+64<=w2n ws /\
cache_placed s ws bs /\(cache_locations pl bs msg item /\forall b len,instance_segments item b len ->w2n b+len<=lo-96 \/lo<=w2n b) /\
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L.

Lemma scan_layout_base {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros(ws & item & L & Work & PW & Placed & (Loc & _) & Rest).
exists ws,item,L;exact(conj Work(conj PW(conj Placed(conj Loc Rest)))).
Qed.
Section ScanStorageLayoutPrefix.
Lemma scan_storage_layout_frame {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->state_frame y=state_frame x ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Eq (ws & item & L & Work & PW & Placed & Loc & C & Sep & Rows).
exists ws,item,L;refine(conj Work(conj PW(conj (cache_placed_eq x y ws bs Eq Placed)(conj Loc(conj _(conj Sep _)))))).
- exact(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Eq C).
- exact(rows_frame_step x y bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo L Before After Eq Rows).
Qed.
End ScanStorageLayoutPrefix.

Section ScanFreshStorage.
Lemma scan_fresh_storage {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fresh_step x y ->scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After (hp & stop & Frame & Keys & Hi) (ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof Cache as(_ & _ & _ & top & _ & _ & _ & (Ht & _ & _ & BT & TF & FM & MF & FH & _) & _).
unfold heap_ptr_at in H,Ht;rewrite H in Ht;injection Ht as <-.
apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
intros q _ Bound;apply Keep;lia.
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
exact(cache_prefix_heap_only x y ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp stop Cache H Ptr Al Bounds Keys D B Keep).
- refine(rows_heap_step x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Frame _ Before After).
intros k [<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
End ScanFreshStorage.

Section ScanSetupStorage.
Lemma scan_setup_storage (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
setup_data s bs pl rows n bo arr tx log buf address msg fence first lo t ->
(forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band s t ws bs) ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros (ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (R & C) Band.
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj (C ws item kb Cache)(conj Gap (R items Rows))))))).
destruct(cache_slot_below_block s ws bs item (proj1 Cache) Placed)as(Low & Top).
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
intros q Bound;apply(Band ws Low Top q);lia.
Qed.
End ScanSetupStorage.

Section ScanSetupLookupStorage.
Theorem scan_setup_lookup_storage address lo kb input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64) buf msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
executing_stack_state ex ev rec ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
scan_storage_layout start ex bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start ef bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start builder Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run
(ws & row & items & Work & PW & Placed & Loc & Cache & Sep & Rows).
destruct(setup_lookup_frames input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run)as(_ & _ & R & _).
destruct(ext_code_lookup_placed input ctxt s0 k sys ex ef v lower ws row kb bs pl rows n bo arr tx log builder msg fence first target
D Sys Visit U P Time Sponge Work (conj Placed Cache) RM C Idx Order Addr Mode Run)as(Pt & Ct).
exists ws,row,items;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Sep (R _ _ _ _ _ Rows))))))).
Qed.
End ScanSetupLookupStorage.

Section ScanWorldStorage.
Lemma scan_world_storage {F}(start x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall ws item,live_cache x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows).
pose proof(Keep ws item (proj1 Cache))as Mem.
destruct(cache_slot_below_block x ws bs item (proj1 Cache) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
pose proof(heap_fold x hp h P H)as E;subst h.
split.
+ exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(cache_regions_frame x z hp stop ws item Ready (proj1 Span) (Keys (strlit "ws")ltac:(cbn;tauto)) D B0 _).
intros b len a R C.
destruct(cache_regions_fit x hp ws item Base Ready b len R)as(_ & _ & End).
unfold contained_word in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(instance_segment_after_header x hp item Re b len Seg);lia.
+ refine(conj Clear(conj Buf _)).
destruct Cache as (_ & _ & _ & q & o & f & w & L & Sep).
pose proof(heap_fold x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)].
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(fresh_row_frame x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm items
Rows Lay After D B0 _ Bs Ts _ (ex_intro _ stop(conj T(conj Al Span)))).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[Tx|[M|(r & b & len & I & Seg & Cell)]]]|J];apply Mem;
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End ScanWorldStorage.

Lemma scan_layout_intro (start s:S)bs pl rows n bo arr tx log buf address msg fence first packet kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
packet_clear s packet ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb.
Proof.
intros (ws & item & L & Work & PW & Placed & Loc & C & Rest) Clear.
exists ws,item,L;refine(conj Work(conj PW(conj Placed(conj (conj Loc _) (conj C Rest))))).
intros b len Seg;destruct(Clear ws item(proj1 C)b len Seg);lia.
Qed.

Lemma scan_layout_clear (start s:S)bs pl rows n bo arr tx log buf address msg fence first packet kb:
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb ->
packet_clear s packet.
Proof.
intros (ws & item & L & Work & PW & Placed & (Loc & Gap) & C & Rest) w q Live b len Seg.
destruct(live_cache_unique s ws item w q(proj1 C) Live)as(-> & ->).
unfold segment_apart;destruct(Gap b len Seg);lia.
Qed.
End Qz269a.

Module Qz269b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1b65 BBCopy Qz20b0 Qz20f9 Qz20f8 Qz2092 Qz3 Qz1c1f Qz189f Qz1a9 Qz1b4 Qz3d1 Qz127b Qz189a Qz18 Qz1da Qz1374 Qz2c Qz5d5 Qz5f7 Qz81 Qz54 Qz1981 Qze3 Qz5 Qz1e Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qz20fa Qz133e Qz8b7 Qz208f Qz2064.

(* A dispatch only spends the facts from its own preceding loop head. *)
Lemma dispatch_layout_at start head x y lower cut bs pl rows n bo arr tx log buf address msg fence first lo:
lower<=cut ->cut<=clock y ->read_origin head x y ->
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
past_meter head cut ->
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Le Time (pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict) Prior Credit.
exists cut,pre;exact(conj Le(conj Prefix(conj On(conj (N.le_lt_trans _ _ _ Time Strict)(conj Frame(conj Prior Credit)))))).
Qed.

Lemma layout_dispatch_inputs start head x lower bs pl rows n bo arr tx log buf address msg fence first lo:
layout_funding start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->
joint_live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first x /\
copy_ready x /\(forall op,~packet_range_failure x op).
Proof.
intros (cut & pre & _ & Prefix & On & Cut & Eq & Pre & Meter).
destruct(Pre pre Prefix On Cut)as(_ & _ & Joint).
pose proof(Meter pre Prefix On Cut)as Bound.
split;[exact(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock pre) x Eq Joint)|].
change(state_frame x=state_frame pre)in Eq.
destruct(meter_ranges pre x Bound Eq)as(Copy & _ & Safe);exact(conj Copy Safe).
Qed.

Theorem layout_funded_chain start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call a ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head a lower bs pl rows n bo arr tx log buf address msg fence first lo ->
guest_arenas a /\copy_ready a /\
exists root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) /\xinv ev rec tail l a /\
reserved_chain a bs tx msg fence first ((ev,rec)::tail) /\placed_frame_buffer a ev /\current_chain a ev rec tail.
Proof.
intros main M Base U P Sys Path At Time (cut & pre & Le & Prefix & On & Strict & Frame & Before & Past).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full & C) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buffer & _) & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buffer).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Frame;exact Arena).
pose proof(proj1(meter_ranges pre a (Past pre Prefix On ltac:(lia)) Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;refine(conj N(conj Xa(conj Ca(conj Buf _)))).
exact(conj(proj1(proj1(proj1 Xa)))(conj(proj1(proj2(proj1(proj1 Xa))))
(spill_chain_memory pre a ev rec _ (f_equal memory Frame) Spill))).
Qed.
End Qz269b.

Module Qz269c.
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
Import Qz327 Qz328 Qz8c Qzef Qze1 Qz1.
Import Qz329 Qz51 Qz50 Qz4a Qz1af Qzd0 Qz8f.
Local Opaque evaluate guest_table guestAst.
Import Qzd4 Qz17c Qze78 Qz3e4 Qzfcf Qz3dc Qz55.
Import Qz18a1 Qz18a8 Qz3db Qz3dd Qz54.
Import Qz18a9 Qze5f.
Theorem quiet_transfer_journal_count {F}(s t:state 64 F) ev msg r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->
evaluate(prologue,s)=(r,t) ->r<>Some Error ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C E Ptr Q Run Good.
destruct(quiet_prologue_dispatch s t ev msg r C E Ptr Q Good Run)as[(_ & Same)|(mid & last & Prefix & _ & Same & Dispatch & End)].
{ now rewrite(f_equal snd Same:globals t=globals s). }
rewrite(f_equal snd End:globals t=globals last),<-(f_equal snd Same:globals mid=globals s).
exact(run_keeps_key _ _ (proj1 dispatch_journal_check)(prologue_dispatch,mid)
(eq_trans(evaluate_code_invariant _ _ _ _ Prefix) C)(proj2 dispatch_journal_check) r last Dispatch).
Qed.
Theorem quiet_transfer_start_count {F}(s t:state 64 F) ev msg ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 112=panSem.Word msg ->quiet_transfer s msg ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run.
destruct(frame_start_bound_result _ _ _ C Run)as(en & z & before & last & Entry & Code & Inside & Path & Tail & End).
set(J:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "journal_n")).
assert(Same:forall u v,state_frame u=state_frame v ->J u=J v)by(intros u v E;exact(f_equal J E)).
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->r<>Some Error ->J z=J s).
{ intros r B Good;rewrite <-(Same _ _ Entry);apply(quiet_transfer_journal_count en z ev msg r Code);try assumption.
- rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- unfold gas_cell;rewrite(f_equal memory Entry:memory en=memory s);exact Ptr.
- change(quiet_transfer(state_frame en)msg);rewrite Entry;exact NoTransfer. }
assert(Cb:code before=guest_table).
{ rewrite <-(evaluate_code_invariant _ _ _ _ Tail),<-(f_equal code End:code t=code last),(evaluate_code_invariant _ _ _ _ Run);exact C. }
change(J t=J s);rewrite(Same _ _ End).
unfold J at 1;rewrite(run_keeps_key _ _ (proj1 catch_journal_checked)(startup_tail,before) Cb (proj2(proj2 catch_journal_checked)) _ _ Tail).
change(J before=J s).
destruct Path as[(v & B & _ & S)|(err & handler & B & _ & S & Ch & H)].
- rewrite(Same _ _ S);apply(Body _ B);discriminate.
- unfold J at 1;rewrite(run_keeps_key _ _ (proj1 catch_journal_checked)(startup_catch,handler) Ch (proj1(proj2 catch_journal_checked)) _ _ H).
change(J handler=J s);rewrite(Same _ _ S);apply(Body _ B);discriminate.
Qed.
End Qz269c.

Module Qz269d.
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
Import Qz2358 Qz2353 Qz236d Qzd4 Qz3 Qz17c Qz2b5 Qz188a Qz156d Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz3d1 Qz8b1 Qz18a0 Qz4e7 Qz1ba Qz18 Qz1374 Qz2c4 Qze91 Qz2ac Qz54 Qz55 Qz49e Qze43 Qz5 Qz86c Qzf56 Qz63 Qz269c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Definition stable:= [strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"].
Local Example stable_keys:forallb(fun key=>forallb(Qz17c.entry_ok key no_fresh_tx)(functions guestAst) &&
keeps_key key no_fresh_tx begin_generic)stable=true.
Proof. vm_compute;reflexivity. Qed.

Lemma quiet_launch_keys (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site s t ev rec ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
forall key,List.In key (journal_key::stable) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _) Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len) Run key [<-|Other].
2:{ pose proof(proj1(forallb_forall _ _)stable_keys key Other)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed(begin_generic,s)(proj1 Ms)Checked _ _ Run). }
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(output_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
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
destruct(resume_output_marks begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & (Parent & OldRec & Tag & _)).
rewrite Cur in Cr;injection Cr as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }

pose proof(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell Qt)as Q.
pose proof(quiet_transfer_start_count entry final child msg out (proj1 Men) Ev' Ptr Q Body)as Count.
assert(Check:call_global_check (strlit "journal_n")(preserves_key (strlit "journal_n") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
unfold journal_key;rewrite(f_equal snd Final:globals t=globals final),Count,Gentry,
(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz269d.

Module Qz269e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz20f7 Qz21c0 Qz1f39 Qz8b7 Qzd52 Qz5 Qz1577.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table guestAst.

Import panLang.

Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma refund_below_scratch (s t:S):
refund_path s t ->forall q,w2n q+8<=scratchStart ->memory t q=memory s q.
Proof.
intro Path;induction Path as[x y (_ & _ & _ & Keep)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact Keep.
- exact(proj2(proj2(stack_phrase_catalog_footprint stmt x y ev rec fuel r Check M Fr St Run Flow))).
- exact Low.
- intros q Bound;exact(eq_trans(J q Bound)(IH q Bound)).
Qed.

Lemma refund_storage start (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->refund_path s t ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Path (ws & item & L & Work & PW & Placed & Loc & Prefix & Gap & Rows).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(refund_below_scratch s t Path);lia.
- exact(refund_cache s t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Path Prefix).
- exact(refund_rows s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End Transport.
End Qz269e.

Module Qz269f.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qze0b Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3 Qz149.
Definition warm_mark_args:list(exp 64):=[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
End Qz269f.

Module Qz26a0.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz5ff Qz382 Qze1 Qz1 Qz5d5 Qz330 Qz316 Qz323 Qz6ce Qzd4 Qz378 Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd Qz628.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import finite_map.
Import panLang.
Import Qz6fe Qz873 Qz874 Qz64a Qz648 Qz4f Qz4a Qz159 Qz875 Qze3 Qz890.
Import SourceSemantics.
Import Qz895 Qz897 Qz898 Qz381 Qz1da Qz3b5 Qz3b1 Qz64e Qz54 Qz23 Qz450 Qzde.
Import Qzd74 Qzd75 Qzd77 Qz8b2 Qz4a2 Qz899 Qz3b4.
Local Opaque guestAst.
Import Qz2ac Qz899 Qzcf0.
Import Qzd78 Qzdbd Qzdbe Qzdbf Qzdc0 Qz3d2 Qz4e8 Qz618 Qz17a Qz31e Qz8b1 Qzdc1 Qz321 Qz55 Qzdc2 Qz8b5 Qz8b4 Qz1b3 Qz3dc Qz8af Qz36d Qz54 Qz3de Qzaa2 Qz621.
Import Qzac9 Qz8e5.
Import Qzace Qz6a5 Qz6a4 Qz184 Qz159 Qz63 Qz8c9 Qzdc3 Qz4a.
Import alignment.
Import Qzdc4.
Import Qzdc5 Qzdc6 Qz621 Qzd77 Qzc0 Qzc3.
Import lemmas.
Import asm.
Import panLang.
Import Qzdc7 Qz323 Qzef Qz173 Qz44a Qz318 Qz31e Qz149.
Import Qz4d Qz67 Qzdc8 Qz8c4 Qz8cc.
Local Opaque guestAst guest_table evaluate.
Import Qz906.
Import Qze0 Qzb6 Qz54.
Import Qze09 Qzaa3 Qz9a6 Qz679 Qz1c Qz4f Qz159 Qzfd Qz9d Qz16a.
Import Qze0a Qz184 Qz158 Qz18e Qz4f5 Qz8c Qz55.

Import Qz515 Qze0b Qz6a5 Qz676 Qz5b2 Qz5b0 Qz1c6 Qzd3 Qz149.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz5ae Qzed4.
Import Qzcd5 Qze99 Qze9c.
Import Qzef9.
Import Qzefd Qzefa.


Import Qze98 Qz1431 Qz269f Qz1a1f Qz670 Qz1a1e Qze97 Qz1273 Qz1272.


Lemma instance_same_frame {F}(s t:state 64 F)hp r:state_frame t=state_frame s ->reusable_instance_ready s hp r ->reusable_instance_ready t hp r.
Proof.
intros Frame(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl
(f_equal (@memaddrs 64 F) Frame)(f_equal (@be 64 F) Frame)).
intros b n a _ _;exact(f_equal(fun z=>memory z a) Frame).
Qed.

(* warm_address with a reusable warm table: every word of a packet below the heap pointer and outside the warm table's
   segments is kept (the registered setter frame applied at the concrete warm_address body). *)
Theorem warm_address_keeps_segment {F}(s t:state 64 F) child hp r key ret base bytes:
let a:=table_arrays_at r in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->leaf_table_slot s child 168(table_address r) ->
has_word s(strlit "addr")key ->reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qzc08.table_stride r) ->
forall cell,contained_word base bytes cell ->memory t cell=memory s cell.
Proof.
intros a M Ev(D & Slot) K Ready Hp Lim Run LowBase Len Top Apart cell Own.
change(evaluate(Seq warm_mark (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 _ Ev D Slot)in Read.
cbn[eval]in Read;unfold has_word in K;rewrite K in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
change(memory(state_frame t)cell=memory s cell);rewrite EndFrame,Inner;change(memory fin cell=memory setter_entry cell).
assert(Ready':reusable_instance_ready setter_entry hp r)by exact(instance_same_frame s setter_entry hp r eq_refl Ready).
assert(Hp':heap_ptr_at setter_entry hp)by exact Hp.
assert(M':mapped setter_entry)by exact M.
refine(reusable_set_packet setter_entry fin hp r key(n2w 1)rv Ready' Hp' Lim M' eq_refl eq_refl eq_refl SetCall base bytes cell LowBase _ Top Apart Own).
destruct(segment_packet base bytes cell hp LowBase Len Top Own)as(out & P1 & P2 & P3);exists out;auto.
Qed.

(* A1: the deletion table's heap-resident nodes array, owned apart from the warm table and below the heap pointer,
   is kept by warm_address. *)



(* Growth update for the owned interval: the deletion table's fresh nodes block from a growth crossing lies at or above
   the heap pointer of the crossing's start state, so every segment owned below that pointer stays outside it, and the
   new interval ends at or below the new heap pointer. *)
End Qz26a0.

Module Qz26a1.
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
Import Qz20f7 Qz2680 Qz222b Qz1f39 Qz2151 Qz8b7 Qzd4 Qz3 Qz1 Qzd7b Qzde Qz8b1 Qzf45 Qz18 Qz3d2 Qzed2 Qz1cfb Qz5 Qz670 Qzc08 Qz26a0.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Lemma setup_storage (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
setup_data s bs pl rows n bo arr tx log buf address msg fence first lo t ->
(forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band s t ws bs) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros (ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows) (R & C) Band.
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj (C ws item kb Cache)(conj Gap (R items Rows))))))).
destruct(cache_slot_below_block s ws bs item (proj1 Cache) Placed)as(Low & Top).
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
intros q Bound;apply(Band ws Low Top q);lia.
Qed.

Lemma setup_warm_band {F}(y z:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first addr v ws:
mapped y ->active_child y ev ->frame_record ev ->
root_driver_memory y bs pl rows n bo arr tx log builder msg fence first ev ->
has_word y(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,y)=(Some(panSem.Return v),z) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band y z ws bs.
Proof.
intros Mx Act Fr (a & b & RM & (fl & Rows) & Links) Key Run Low End.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).

pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(gas_cell y msg 152=Word(table_address peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(reusable_address_unique y hp hp a peer (proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:apart_from (fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0 (-> & ->) Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(warm_address_keeps_segment y z ev hp a addr v (n2w 88)(w2n bs+80-88) Mx Act
(conj (scalar_frame_access y ev 168 Mx Fr ltac:(lia) eq_refl) S168) Key(proj1 Row)Hp Lim Run
ltac:(now change(w2n(n2w 88:word 64))with 88)
ltac:(lia) ltac:(change(w2n(n2w 88:word 64))with 88;lia)
(proj1(apart_as_segments _ _)Away _ _ (conj eq_refl eq_refl)) q _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz26a1.

Module Qz26a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import panLang.
Import asm.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import Parameters SourceSemantics.
Import SourceSemantics Parameters.
Import Qz1ef9 Qz1f0c Qz21bf Qz20f7 Qz2243 Qz2387 Qz2351 Qz2360 Qz269e Qz21c0 Qz1f0e Qz269a Qz222b Qz222c Qz2238 Qz26a1 Qz165e Qz8b7 Qz1b56 Qz3 Qz17c Qz1 Qz1c21 Qz1197 Qz2ee Qz188a Qzf98 Qz44f Qz1a9 Qzde Qzfc Qz480 Qz127b Qz23 Qz1abc Qzd52 Qz473 Qz1aff Qz1c1a Qz1f22 Qzf45 Qz1300 Qz18 Qzdf7 Qz12fe Qz1b1e Qz2ac Qz5d5 Qz10 Qz15af Qze93 Qz31e Qz81 Qz8b8 Qz54 Qz55 Qz1576 Qz1cc Qz165f Qze3 Qz5 Qz1e Qzc Qz8f2 Qz173 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanRefundStorage.
Lemma scan_refund_storage start (s t:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->refund_path s t ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Path (ws & item & L & Work & PW & Placed & Loc & Prefix & Gap & Rows).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(refund_below_scratch s t Path);lia.
- exact(refund_cache s t ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Path Prefix).
- exact(refund_rows s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End ScanRefundStorage.

Section ScanSetupWriterStorage.
Section Writers.
Context (start:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Layout:=(fun x:S=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma scan_expand_storage (x t:S) ev rec addr site args p ls rt r:
panSem.code start=guest_table ->reached Qz1e.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec addr ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz81.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev ->
cellP x ev rec addr(memory x addr) ->Layout x ->Layout t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Cell LayoutX.
assert(Seed:setup_live x bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x).
{ split;[split;[intros owns T;exists owns;auto|exact Cell]|split;auto]. }
destruct(setup_expand start x t x ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r
Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Seed)as(_ & _ & Data).
apply(scan_setup_storage start x t bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
pose proof(proj1 Cell)as Sx.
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
pose proof LayoutX as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _) & _).
intros ws _ _ q _ Bound;apply Low;change(w2n hp<=scratchStart)in Max;lia.
Qed.

Lemma scan_warm_storage (x z:S) ev rec a args p ls rt r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
root_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev ->
placed_frame_buffer x ev ->guest_arenas x ->cellP x ev rec a(memory x a) ->
Qz81.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
setup_key (set_locals ls(dec_clock x)) ev ->Layout x ->Layout z.
Proof.
intros M Fr Gap Clear Before After Root Bf Ga Cell Enter Body Fl Key LayoutX.
assert(Seed:setup_context x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(setup_warm_call x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as((_ & Data & _) & _).
apply(scan_setup_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
destruct Key as(addr & Arg & Rel).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
intros ws Low Top.
exact(setup_warm_band en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws
M (proj1(proj1(proj1 Cell))) Fr (root_driver_memory_frame x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root) Arg Body Low Top).
Qed.
End Writers.
End ScanSetupWriterStorage.

Section ScanRecordStorage.
Lemma scan_record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\
(scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
split;[exact(record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run Key)|].
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(scan_setup_lookup_storage address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After (executing_stack_data x en ev rec eq_refl St) RM C Idx Order Addr Mode Run
(scan_storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End ScanRecordStorage.

Section ScanFundsRecordStorage.
Lemma scan_funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(before_mark funds_mark(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\
(scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key.
split;[exact(proj1(funds_record_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run Key))|].
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(scan_setup_lookup_storage address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target
D Sys Path U P ltac:(lia) Sponge KeyGap After (executing_stack_data x en ev rec eq_refl St) RM C Idx Order Addr Mode Run
(scan_storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End ScanFundsRecordStorage.

Section ScanLaunchStorage.
Lemma scan_launch_storage_dispatch (start s u:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let Q:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,u) ->
(forall h t r,reached frame_dispatch_call s(function_body(opcode_decl op))h ->
state_frame h=state_frame s ->evaluate(function_body(opcode_decl op),h)=(r,t) ->
finish_or_error r ->(forall v,r=Some(panSem.Return v) ->state_frame u=state_frame t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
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
exact(scan_storage_layout_frame start t (set_locals (locals s) z) bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin (proj1(Step h t _ At En Hr I (fun _ _=>Fin)))).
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
destruct(scan_storage_layout_frame start t entry bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin Layout)
as(ws & item & items & Work & PW & Placed & Loc & Cache & Sep & Rows).
destruct(startup_stack_data t entry ev rec (f_equal (@memory_globals _) Fin) St)as(Ev & Cur & Empty & _).
destruct(exception_catalog_footprint entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(scan_storage_layout_frame start last u bs pl rows n bo arr tx log buf address msg fence first lo kb Before After End).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Sep _)))))).
+ apply(cache_placed_slab entry last ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n heap_limit)with scratchStart in Max;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,entry)(proj1 Mz) eq_refl _ _ Exec).
* intros q Bound;apply Words;lia.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo items Before After entry last (function_body guestFn_frame_exception) _ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),entry)(proj1 Mz) _ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.
End ScanLaunchStorage.
End Qz26a2.

Module Qz26a3.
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
Import list.
Import extra.
Import Parameters.
Import Qz76 Qz1ef9 Qz3ae Qz44c Qz17c Qz318 Qz1cb1 Qz138f Qz44a Qz18 Qz31e Qz81 Qz3ab Qz138e Qz8e8 Qz5 Qz1e Qz44d Qz120d Qz63.
Open Scope N_scope.
Local Example header_kept:keeps_key header_key(sallow header_key)after_key_startup=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Theorem evm_header_before_world {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->allocates_ws p=true ->
exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\allocated_through(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_header_global s t M A Run)as(key & hp & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;split.
- rewrite(proj2(reached_keeps_key _ _ (stat_closed_g header_key 96 (or_intror(or_intror(or_introl eq_refl)))) _ _ _ _ Ct header_kept At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+96)Ct _ allocates_ws (proj2 ws_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma world_header_spine {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site allocates_ws key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->allocates_ws p=true ->reached(key_spine xs)e p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(ws_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
exact(evm_header_before_world e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(ws_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
exact(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem world_allocation_header {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->allocates_ws p=true ->reached Qz1e.entry_call start p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(ws_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
exact(world_header_spine key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest).
Qed.
End Qz26a3.

Module Qz26a4.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1ef9 Qz4 Qz3ae Qz3 Qz17c Qz1c82 Qz318 Qz44f Qz319 Qz2db Qz332 Qz1c84 Qz18 Qz5be Qz7c1 Qz5bd Qz1c Qze1 Qz31e Qz81 Qz3ab Qz44e Qz5 Qz44d Qz120d Qz8b9 Qz159.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.

Import alignment.
Local Definition before_ripe:=fst(split_sequence 6 after_sponge_startup).
Local Definition from_ripe:=snd(split_sequence 6 after_sponge_startup).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(excluded_entry allocates_ws fork_startup)(functions guestAst)=true /\
init_spine allocates_ws fork_startup 6 after_sponge_startup=true /\
init_spine allocates_ws fork_startup 2 from_ripe=true /\
forallb(excluded_entry ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)late_sizes=true /\
excludes_site mem_init_mark after_memory_init after_blake=true /\
check_marks [] after_blake=true /\writes_other_heap after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 main_body)) &&
(snd gc<=?w2n sponge_frontier))late_sizes=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem late_at_world {F}(s u:state 64 F) p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)late_sizes ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
allocates_ws p=true ->reached main_body s p u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(function_body guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(ws_key_action_before first_initializer _ s u p (proj1 M) eq_refl Mark Path)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(ws_key_action_before sha_start _ a u p (proj1 Ma) eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(ws_key_action_before sponge_start _ b u p (proj1 Mb) eq_refl Mark T2)as(c & Sponge & T3).
pose proof(post_sponge_cursor s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(mapped_preserved _ _ _ _ Sponge Mb))as Cc.
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(split_sequence_tail 6 after_sponge_startup c d Before)as ToD.
pose proof(path_code _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:allocated_through(w2n sponge_frontier)(globals d)).
{ refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)late_sizes ->In(key,span)statT).
{ unfold late_sizes,statT;cbn[In];tauto. }
assert(Initial:late_rooms d (w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 main_body),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem (join_none _ _ _ _ _ Sha (join_none _ _ _ _ _ Sponge Before))).
rewrite(run_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) (fst(split_sequence 9 main_body),s) (proj1 M) K _ _ Run)in G;cbn[snd]in G;rewrite (Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq ripe_start(Seq blake_start panLang.Skip),d)=(None,e))in Both.
destruct(seq_done _ _ _ _ Both)as(mid & R & Rest).
destruct(seq_done _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(late_init_install d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(path_code from_ripe d CodeD _ _ (split_sequence_tail 2 from_ripe d last Both))as Ce.
assert(End:allocated_through(w2n he)(globals u)).
{ refine(runtime_heap_floor after_blake last (w2n he) Ce _ allocates_ws
(proj2 ws_key_marks) Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I) Tail))in G.
exact(N.le_trans _ _ _ (Rooms key span v I G) Le).
Qed.
End Qz26a4.

Module Qz26a5.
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
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qz1ef9 Qz26a3 Qz26a4 Qz3 Qz17c Qz121a Qz1c82 Qz450 Qz23 Qz1cb1 Qz6ad Qz44a Qz625 Qz1210 Qz7 Qz41a Qz1c84 Qz453 Qz18 Qz2ac Qze1 Qz11c7 Qz81 Qz88f Qz330 Qz32b Qz5 Qz1e Qz120d Qz890 Qz159 Qz173 Qz8f Qz11c6.
Open Scope N_scope.
Local Opaque evaluate.
Theorem initialized_world_late input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) (allocate_global_bytes(strlit "ws")40) u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(declaration_base _ _ _ D).

destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)late_sizes ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold late_sizes in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(declared_literal_sound key (n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad)) D (proj1(proj1(andb_true_iff _ _ )Check))). }
destruct(late_at_world entry u (allocate_global_bytes(strlit "ws")40) M Base Zero eq_refl Tail)as(q & Hq & Room).

exists q;auto.
Qed.

Example workspace_world_checks:
digit_observer_checked allocates_ws=true /\
keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))(function_body guestFn_state_init)=true /\
root_keeps(function_body guestFn_state_init)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem world_workspace_order input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->
exists ws digits hdr,FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws) /\
FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n ws /\
FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n ws /\
late_rooms st (w2n ws).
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
assert(At:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Returned). }
destruct(state_init_witness_cache_at_frontier (set_locals ls(dec_clock pre)) last v
(path_mapped _ _ _ _ M At) (installed_initializer_arenas input ctxt s0 k D _ At) Run)
as(hp & ws & bs & item & Ptr & Bound & Low & Named & Older & Incoming & Own).

assert(Alloc:reached Qz1e.entry_call start (allocate_global_bytes(strlit "ws")40)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[exact At|apply seq_left_run]. }

destruct workspace_world_checks as(Check & Digit & Stat).
destruct(reached_digit_workspace start _ allocates_ws (allocate_global_bytes(strlit "ws")40) M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) Check eq_refl Alloc)as(dg & _ & GD & base & H & DigitBound & _).
destruct(world_allocation_header start _ (allocate_global_bytes(strlit "ws")40) M (declaration_base _ _ _ D) eq_refl Alloc)
as(hdr & GH & base2 & H2 & Bound2 & _).
destruct(initialized_world_late input ctxt s0 k _ D Alloc)as(base3 & H3 & Rooms).
unfold heap_ptr_at in Incoming,H3;rewrite Incoming in H,H2,H3;injection H as <-;injection H2 as <-;injection H3 as <-.
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
assert(Keep:forall key span,List.In(key,span)statT ->
FLOOKUP(globals last)key=FLOOKUP(globals(set_locals ls(dec_clock pre)))key).
{ intros key span Member.
unfold root_keeps in Stat;rewrite forallb_forall in Stat.
exact(run_keeps_key _ _ (stat_closed_g _ _ Member) (function_body guestFn_state_init,set_locals ls(dec_clock pre)) Code (Stat _ Member) _ _ Run). }
exists ws,dg,hdr;change(globals(set_locals(locals pre)last))with(globals last).
refine(conj(proj1 Own)(conj _(conj DigitBound(conj _(conj Bound2 _))))).
- rewrite(run_keeps_key _ _ ws_closed(function_body guestFn_state_init,set_locals ls(dec_clock pre)) Code Digit _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- intros key span value I G;apply(Rooms key span value I).
rewrite <-Keep with (span:=span);[exact G|unfold statT;cbn[List.In]in I|-*;tauto].
Qed.
End Qz26a5.

Module Qz26a6.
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
Import Qz1ef9 Qz26a5 Qz1c8b Qz1c9b Qz1c96 Qz1968 Qz3 Qz1c8e Qz17c Qz121a Qz1c82 Qz44f Qzde Qz17b Qz32a Qz8b1 Qz1cb1 Qz1214 Qz1c87 Qz876 Qz1210 Qz1c95 Qz1c94 Qz1cb0 Qz1c9c Qz1c9e Qz1ca8 Qz1ca9 Qz1cb3 Qz1c81 Qz1c7d Qz1212 Qz1960 Qz122e Qz1024 Qz1c8f Qz1c78 Qze1 Qz31e Qz81 Qz1c9f Qz1ca2 Qz1244 Qz1245 Qze3 Qz5 Qz1c88 Qz1e Qz120d Qz159 Qz17a Qz121d.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name: List.In name after_bls ->
name=kzg_root \/ List.In name bn_roots \/ name=p256_root \/ name=recovery_root \/ name=pR \/ name=mR.
Proof.
unfold after_bls,kzg_root,bn_roots,p256_root,recovery_root,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.

(* This proof uses only the opcode's initialized prefix. The protected
   word may belong to any of the live tables, including their arrays. *)
Theorem world_interval_word input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body f) s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) s (function_body guestFn_frame_start) head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->FLOOKUP(globals head)(strlit "ws")=Some(ValWord bs) ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->precompile_word_at head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Name Ptr High Above Bound.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1c87.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:before_cut tail_marker ProofBatch0084.Qz1c87.gas_pop ProofBatch0084.Qz1c87.before_gas (function_body f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(world_workspace_order input ctxt s0 k st D InitAt)as(base & ws & hdr & Bs & Dig & Fit & Header & Limit & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ _ _ _ Cs
(proj2 ws_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as <-.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(portable_interval_word head hp a (path_code _ _ C _ _ Root)
(ex_intro _ hp (conj Ptr (conj (N.le_refl _) High))) _).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:active_child entry child)by(unfold active_child;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by(unfold late_rooms;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached Qz1e.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch)) At). }
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p entry D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz1212.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older entry actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1e.entry_call start (function_body guestFn_frame_start) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals entry h x pad)by(unfold rmd_globals;rewrite G;exact RG).
assert(B:Qz1212.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older entry actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz1212.bodyof b2R) handler a).
{ refine(blake_separated entry actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in entry actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart entry name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older entry actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p entry D Caller Mark)as(_ & Layout).
exact(recovery_older entry actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p entry)
(call_child p entry _ actual _ als art Called Enter)) VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz1212.bodyof name) handler a).
{ refine(closed_above entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz26a6.

Module Qz26a7.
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
Import Qz1ef9 Qz236f Qz26a6 Qzd4 Qz3 Qz17c Qz44f Qz4a Qz480 Qz23 Qz3de Qz18 Qz2ac Qz1c78 Qze1 Qz81 Qz6f5 Qze3 Qz5 Qz1e Qz86c Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma world_startup input ctxt s0 k op h en t ev rec tail root stack ws hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->
reached (function_body(opcode_decl op)) h begin_generic en ->
child_entry en t ev rec tail root stack ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->w2n sponge_frontier<=w2n ws ->
heap_ptr_at en hp ->w2n hp<=scratchStart ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path (entry & last & child & cr & cm & out & At & Run & Back & Active & Cur &
Fr & Lo & Gap & _ & _ & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low)
World Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Root (or_introl eq_refl))as Empty.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).

assert(Hp:heap_ptr_at entry hp)by(unfold heap_ptr_at;rewrite Keys;[exact Heap|left;reflexivity]).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) begin_generic en _ _
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Site Path)) eq_refl At));exact World. }
pose proof(world_interval_word input ctxt s0 k (opcode_decl op) h entry child ws hp a
D Site Kind Reach Active Fr Front Name Hp Hi Above Below)as Keep.
assert(Link:load_table(memory entry)child 112=cm).
{ unfold load_table;unfold gas_cell in Ptr;rewrite Ptr;reflexivity. }
refine(quiet_start_word_at entry last child cr out a (path_mapped _ _ _ _ M Root)
Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz26a7.

Module Qz26a8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import extra.
Import Ast.
Import alignment.
Import Qz236f Qz2358 Qz21bf Qz181e Qz2231 Qz269b Qz20fa Qz21ab Qz2359 Qz222d Qz235a Qz2353 Qz21c2 Qz2243 Qz2362 Qz21bb Qz223a Qz223f Qz235c Qz223e Qz235f Qz269d Qz2363 Qz2515 Qz2351 Qz2360 Qz2234 Qz21c0 Qz222a Qz2229 Qz269a Qz26a2 Qz222b Qz222c Qz2238 Qz21c1 Qz23d8 Qz236b Qz2230 Qz2237 Qz26a7 Qz8b7 Qzd4 Qz3 Qz1197 Qzf94 Qzf90 Qz1899 Qz188a Qz44f Qz1a9 Qzde Qz2c8 Qze50 Qz3d1 Qz8b1 Qz480 Qz127b Qz23 Qz1b4b Qz1b44 Qz1aac Qzd52 Qz3de Qz473 Qz133e Qz1aff Qz1b4d Qz477 Qz1bee Qzf21 Qzf45 Qze0 Qz18 Qz186f Qz1da Qz872 Qzdf7 Qze89 Qz12fe Qz2ac Qz1b65 Qz5d5 Qz15af Qzf57 Qz31e Qz81 Qz8b8 Qz54 Qz55 Qz1cc Qze3 Qz5 Qz1e Qz8f2 Qz86c Qz159 Qzf73 Qz173 Qz2072 Qz2070 Qz63 Qz4f Qz68.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanQuietStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_quiet_storage start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached Qz1e.entry_call start(function_body f0)h ->state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
priced_sites bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let Layout:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall site args x p ls rt v z,
executing_stack_state x ev rec ->lookup_handles x bs pl rows n bo arr tx log builder msg fence first ->
calls_here site(strlit "ext_code_of")args ->reached(started_prefix(function_body f0))h site x ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
lookup_arg bs tx (set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path (R & C);split.
- intros L Input;exact(refund_rows x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(refund_cache x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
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

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(scan_refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(scan_expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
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

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply member_name_in in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(started_prefix(function_body f0))h q y ->
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(quiet_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\launch_fn opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(remaining_warm_site opcode h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(setup_masked_argument opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(scan_warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(started_prefix(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\Layout y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E D B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(scan_refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(scan_fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (scan_storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(scan_storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun k _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End ScanQuietStorage.

Section ScanQuietStoragePrefix.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_quiet_storage_prefix input ctxt s0 k sys lower h pre f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(started_prefix(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))as Safe.
pose proof(quiet_priced_sites s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init (proj1 Seed))as Pricing.
refine(scan_quiet_storage s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre f0 r ev rec kb Kind (reached_trans _ _ _ _ _ _ Sys Hit) H Exec Flow
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
exact(scan_record_storage address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap).
Qed.
End Loss.
End ScanQuietStoragePrefix.

Section ScanQuietStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_quiet_storage_exit input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre en mid,evaluate(started_prefix(function_body f0),h)=(None,pre) ->
memory_globals pre=memory_globals en ->reached(function_body f0)h begin_generic en ->
quiet_generic_arguments en ->evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->state_frame t=state_frame mid ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(scan_quiet_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(started_prefix(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->Layout pre ->rejection_tail pre t ev ->
Layout t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(scan_refund_storage start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1b4b.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(checked_call_post op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(scan_storage_layout_frame start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reject_depth en mid ev empty flag (proj1(path_mapped _ _ _ _ Mh R)) A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L (rejection_tail_sound h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t /\driver_stack_placed t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(checked_throw op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP L(rejection_tail_same t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D ReachG (or_introl eq_refl))as(empty & Empty).
assert(A:active_child en ev)by(unfold active_child;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L (throw_generic_tail h pre en mid t f0 ev exn Mh Run Data R A (ex_intro _ empty Empty) Ga E F)).
Qed.
End Loss.
End ScanQuietStorageExit.

Section ScanQuietStoragePush.
Theorem scan_quiet_storage_closed op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=244 \/op=250) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n sponge_frontier<=w2n pl ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit) ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (_ & Marks & _)
Layout SP (stop & Hstop & Al & Lim).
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
refine(scan_launch_storage_dispatch start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(scan_quiet_storage_exit s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y (opcode_decl op) r ev rec kb D Root
(reached_trans _ _ _ _ _ _ Site Hit) U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X) Layout (ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) _).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre (value & Result) ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(lookup_failure_impossible input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(reduce_lookup s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)).
apply(reduce_price s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(quiet_setup_failure s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
(ex_intro _ aa(ex_intro _ ak L)) h (opcode_decl op) pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(generic_arenas input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(executing_stack_data pre en ev rec (eq_sym Data) Stack)as St.
assert(Log:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X))))). }
pose proof(reached_message_site en mid ev rec (proj1 Men) Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (eq_sym(f_equal fst Data))
(upper_spill s pre ev rec tail root stack Chain N Up)))). }
pose proof(child_entry_at en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(quiet_launch_keys en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:heap_ptr_at en top)by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:heap_ptr_at mid stop).
{ change(heap_ptr_at(state_frame mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(child_heap_growth en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
refine(scan_world_storage start pre mid top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al (conj Growth Lim) _ _ _ Before After _ LayoutPre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache) Live)as(-> & ->).
destruct Live as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(world_startup input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia) He HighTop a0 Above Below).
Qed.
End ScanQuietStoragePush.
End Qz26a8.

Module Qz26a9.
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
Import Qz1c5b Qz2258 Qz229a Qz2685 Qz2680 Qz3 Qz1 Qz44f Qz1ebf Qz12bc Qz18 Qz5d5 Qz81 Qz11c8 Qz129a Qze97 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem transfer_read_band input ctxt s0 k lower sys s t bs pl rows n bo arr tx log builder msg fence first ws key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
read_indexes s bs tx ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
(separated_block_account_key bs key \/created_key s bs tx msg fence first key) ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->setter_band s t ws bs.
Proof.
intros D start main Map Sys Path U P RM Reads Low End Work [Sep|Held] Addr Body Time;
assert(SB:w2n sponge_frontier<=w2n bs)by(pose proof(proj1 Work);lia).
- pose proof Reads as Idx.
assert(Mode:lookup_key s bs tx key).
{ destruct Sep as[L|H];[exact(Qz2258.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM Idx L)|now left]. }
destruct(key_facts_of_lookup s bs tx key Idx Mode)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Body Time Work SB key Kp Kb Addr Low End RM).
- destruct(created_key_reads s bs tx msg fence first key Held Reads)as(Tk & Bk).
exact(resident_getter_band input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret
D Map Sys Path U P Low End RM Work SB Tk Bk Addr Body Time).
Qed.
End Qz26a9.

Module Qz26aa.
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
Import Qz1c5b Qzd65 Qz4f5 Qz1cfc Qz1f09 Qz2617 Qz221f Qz24c5 Qz24c9 Qz22eb Qz182f Qz2680 Qz1f39 Qz26a9 Qz105f Qz8d7 Qz8b7 Qz3 Qz1 Qz44f Qz4a Qz23 Qzd52 Qz12bc Qze2e Qz1c50 Qz18 Qz186f Qzdf7 Qz1374 Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz11c8 Qz54 Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1010 Qz1e Qz159 Qz1c58 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_read_band input ctxt initial k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\setter_band s t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Low End RM.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose (O:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz23.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qze3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(q' & oo & ff & ww & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Hh,Hq;rewrite Hq in Hh;injection Hh as <-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
destruct(Qz1c50.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nb & B & Nb & Prior).
rewrite Bs in B;injection B as <-.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia) Hq Aq ltac:(lia) Sponge Nb Prior Read)
as(other & Hother & _ & _ & _ & _ & _ & _ & BK).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & _ & Keep).
split;[exact Post|].
intros q L H;apply Keep;split;[exact L|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Theorem destruct_getter_band ws input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
state_frame h=state_frame o ->readable_target bs tx msg fence first o ev ->storage_key_order bs tx ->
lreach opcode h site x ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->setter_band x z ws bs.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Low End Work.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(readable_getter_inputs input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D (reached_trans _ _ _ _ _ _ Sys Hit) U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:has_word y(strlit "addr")key)by reflexivity.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(transfer_read_band input ctxt s0 k lower sys y z bs pl rows n bo arr tx log builder msg fence first ws key v
D M0 Sys Path U P (proj1 I) (proj2(proj2 I)) Low End Work
(readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y _ _ _ _ _ eq_refl) Key)
A Run Bound).
Qed.

Theorem alive_band ws input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->setter_band en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Low End Work Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(key_facts_of_lookup x bs tx target (proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
pose proof(proj2(optional_read_band input ctxt s0 k sys x y _ lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Work Sponge target Kp Kb eq_refl Low End (proj1 I)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
intros q Lq Hq;refine(eq_trans (f_equal (fun mem=>mem q) (f_equal fst Data:memory last=memory u)) _).
exact(Keep q Lq Hq).
Qed.

Theorem destruct_alive_band ws input ctxt s0 k sys (h x z o:S) root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>destruct_layout_step o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call start main sys ->reached main sys opcode h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "is_account_alive")args ->
Qz81.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->setter_band x z ws bs.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Low End Work.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Into.
destruct(destruct_alive_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(alive_band ws input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) U P Time Sponge Before After Layout
(lookup_indexes_data x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl (conj Hi Fit) Low End Work Run).
Qed.
End Qz26aa.

Module Qz26ab.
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
Import Qz1f3e Qz1ef9 Qz26a5 Qz1c8b Qz1c9b Qz1968 Qz3 Qz1c8e Qz17c Qz121a Qz1218 Qz1c82 Qz44f Qzde Qz17b Qz32a Qz8b1 Qz1cb1 Qz378 Qz1cb4 Qz1214 Qz1c87 Qz876 Qz1210 Qz473 Qz1c95 Qz1c94 Qz1cb0 Qz1c9e Qz1ca9 Qz1c79 Qz1c81 Qz1c7d Qz1212 Qz1960 Qz195f Qz616 Qz1213 Qz3dc Qz1024 Qz1c8f Qze1 Qz31e Qz1d56 Qz81 Qz1ca2 Qz1244 Qz1245 Qze3 Qz5 Qz1c88 Qz1e Qz120d Qz159 Qz17a Qz121d.
Open Scope N_scope.
Local Opaque evaluate.
(* A paid prologue may have moved ether before calling the precompile.
   Take the allocation frontier at the dispatch itself. *)
Theorem world_dispatch_word input ctxt s0 k s head child bs hp a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue s ->
reached prologue s precompile_dispatch head ->
active_child head child -> frame_record child ->
w2n sponge_frontier<=w2n bs ->FLOOKUP(globals head)(strlit "ws")=Some(ValWord bs) ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->
evaluate(precompile_dispatch,head)=(r,t) ->finish_or_error r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Name Ptr High Above Bound Run Flow.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0084.Qz1c87.quiet_after_init as(_ & _ & _ & _ & K).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Init).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Qz1f3e.prologue_requires_initialization Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(world_workspace_order input ctxt s0 k st D InitAt)as(base & ws & hdr & Bs & Dig & Fit & Header & Limit & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ _ _ _ Cs
(proj2 ws_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as <-.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(path_code _ _ C _ _ Root)as Code.
refine(dispatch_keeps_assertion head t r (word_points_to a(memory head a)) Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(portable_call_origin head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qz1218.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qz1218.bodyof name=Qz1212.bodyof name)by(unfold Qz1218.bodyof,Qz1212.bodyof;reflexivity).
rewrite Alias in Enter |- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp',heap_ptr_at z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(reached_precompile_heap_fits handler z name (w2n hp) y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by exact HeadRooms.
assert(Caller:reached Qz1e.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p head D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz1212.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older head actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1e.entry_call start (precompile_dispatch) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals head h x pad)by exact RG.
assert(B:Qz1212.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older head actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz1212.bodyof b2R) handler a).
{ refine(blake_separated head actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof b2R,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ ws_closed _ _ _ _ Cs (proj2(proj2(proj2 ws_order_checks))) ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0084.Qz1cb4.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in head actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart head name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older head actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p head D Caller Mark)as(_ & Layout).
exact(recovery_older head actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p head)
(call_child p head _ actual _ als art Called Enter)) VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older head actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz1212.bodyof name) handler a).
{ refine(closed_above head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee head _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz26ab.

Module Qz26ac.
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
Import Qz1ef9 Qz2373 Qz23ec Qz23e6 Qz2680 Qz26ab Qz8b7 Qz17c Qz1218 Qz150a Qz44f Qzde Qz8b1 Qz23 Qz18 Qz616 Qz3dc Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma paid_dispatch_band input ctxt s0 k (p:S) child ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n ws ->
FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun x=>Ready x /\setter_band pre x ws bs) site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Name site args Here x b ls rt r y At (Init & Band) Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).

split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- assert(World:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) prologue p precompile_dispatch en Cp eq_refl Visit));exact Name. }
intros a Above Below.
exact(eq_trans(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim
Above ltac:(lia) Run Flow)(Band a Above Below)).
Qed.
End Prologue.
End Qz26ac.

Module Qz26ad.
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
Import Qz2373 Qz21fe Qz23e7 Qz23e6 Qz2680 Qz8b7 Qz3 Qz172e Qz4a Qzde Qz8b1 Qz18 Qz81 Qz5 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma paid_emit_band input ctxt s0 k (x y:S) child floor rv ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
Ready x ->setter_band pre x ws bs ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y /\setter_band pre y ws bs.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Prior Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & _).

split;[exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k x y child floor rv D M Reach Fr Ev Lo Fresh Init Run)|].
intros a Above Below.
rewrite <-(Prior a Above Below).
assert(Low:w2n a+8<=w2n hp)by lia.
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End Qz26ad.

Module Qz26ae.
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
Import Qz2373 Qz26ad Qz23e6 Qz23e9 Qz2680 Qz8b7 Qze68 Qz3 Qz17c Qz1218 Qz150a Qz172e Qzde Qz172f Qz8b1 Qz23 Qz473 Qz18 Qz2ac Qz123e Qz18bd Qz60d Qz3dc Qz197f Qze1 Qz31e Qz81 Qz479 Qz55 Qz1b5b Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Variable ws:word 64.
Local Abbreviation Both:=(fun x:S=>Ready x /\setter_band pre x ws bs).
Lemma paid_band_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- intros a L U;rewrite(f_equal fst E:memory y=memory x);exact(Old a L U).
Qed.

Lemma paid_prologue_band input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
refine(checked_effects_sound prologue p Both paid_band_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(paid_emit_band pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv ws D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F
(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl (proj1 Prev)) (proj2 Prev) Body).
Qed.
End Prologue.
End Qz26ae.

Module Qz26af.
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
Import Qz2373 Qz23e6 Qz23e8 Qz2680 Qz8b7 Qz3 Qz17c Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz4a Qz2c2 Qzde Qz8b1 Qz3de Qz473 Qz18 Qz3dc Qz81 Qz54 Qz5 Qz12ab Qz18a1 Qz18ac Qz3db Qze63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Variable ws:word 64.
Local Abbreviation Both:=(fun x:S=>Ready x /\setter_band pre x ws bs).
Lemma paid_both_frame (x y:S):state_frame y=state_frame x ->Both x ->Both y.
Proof.
intros E (R & W);split.
- exact(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- intros a L U;rewrite(f_equal memory E:memory y=memory x);exact(W a L U).
Qed.
Lemma paid_scratch_band (x y:S) ev rec:
Both x ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k startup_table_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,handler_outside ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros (R & Old) Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & MF & FH & _).
split;[exact(paid_scratch_post pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)|].
intros a L Bound;rewrite <-(Old a L Bound).
apply Keep;destruct Fr as(_ & Top & _);change(w2n ev+280<=2965299200)in Top.
change(w2n heap_limit)with scratchStart in Lim;split.
+ intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma paid_start_band (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Both z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(paid_both_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S0.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(paid_both_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
exact(paid_scratch_band st u ev rec (paid_both_frame z st Hst
(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R & Prev).
apply(paid_both_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
refine(paid_scratch_band before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qz26af.

Module Qz26b0.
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
Import Qz16b Qz1c09 Qz236f Qz21ab Qz267a Qz26a7 Qzd4 Qz3 Qz44f Qz4a Qz189 Qz480 Qz81 Qze94 Qze96 Qz5 Qzc08 Qz1e Qz86c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma shared_cache_descriptor (s t:S) ws item:
live_cache s ws item ->live_cache t ws item ->
~descriptor_change s t ws (table_address item).
Proof.
destruct item as[tab size lanes [ks ns ord half]].
intros(hp & _ & _ & _ & _ & _ & (_ & Ptr) & _ & _ & _ & _ & _ & Old)
(stop & _ & _ & _ & _ & _ & (_ & Slot) & _ & _ & _ & _ & _ & New).
destruct(fresh_contents_reusable _ _ _ _ _ _ Old)as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _).
destruct(fresh_contents_reusable _ _ _ _ _ _ New)as(_ & _ & _ & _ & _ & pos' & next' & live' & slots' & Lay' & Head' & _).
change(insertion_table_layout s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
change(insertion_table_layout t tab ks ns ord pos' size(8*lanes)(2*half))in Lay'.
destruct Lay as(_ & _ & _ & _ & _ & (_ & Len) & (_ & Str) & (_ & Keys) & (_ & Nodes) & _ & (_ & Order)).
destruct Lay' as(_ & _ & _ & _ & _ & (_ & Len') & (_ & Str') & (_ & Keys') & (_ & Nodes') & _ & (_ & Order')).
change(node_header s tab(pool_head slots)next(2*half)(8*lanes))in Head.
change(node_header t tab(pool_head slots')next'(2*half)(8*lanes))in Head'.
pose proof(proj2(Head 80 (n2w(2*half))ltac:(auto)))as Cap.
pose proof(proj2(Head' 80 (n2w(2*half))ltac:(auto)))as Cap'.
intros[Diff|(i & I & Diff)].
- apply Diff;exact(eq_trans Slot(eq_sym Ptr)).
- apply Diff;cbn[table_address];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];congruence.
Qed.

Lemma quiet_cache_stable input ctxt s0 k op h en t ev rec tail root stack ws item (s:S) pl bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) (function_body(opcode_decl op)) h ->
(op=244 \/op=250) ->reached (function_body(opcode_decl op)) h begin_generic en ->
child_entry en t ev rec tail root stack ->w2n sponge_frontier<=w2n ws ->
live_cache s ws item ->live_cache en ws item ->~cache_header_write s t pl bs.
Proof.
intros D Site Op Path Entry Front Old Live (w & q & Other & _ & Base & _ & Change).
destruct(live_cache_unique s ws item w q Old Other)as(-> & ->).
pose proof Live as(hp & Ptr & _ & Hi & Low & Ready).
pose proof(cache_regions_fit en hp ws item Low Ready (table_address item) 88
(or_intror(or_introl(conj eq_refl eq_refl))))as(_ & _ & Fit).
change(w2n hp<=scratchStart)in Hi.
pose proof(world_startup input ctxt s0 k op h en t ev rec tail root stack ws hp D Site Op Path Entry
(proj1 Ready) Front Ptr Hi)as Keep.
apply(shared_cache_descriptor s en ws item Old Live).
assert(Cell:forall b i,w2n ws<=w2n b ->w2n b+i+8<=w2n hp ->gas_cell t b i=gas_cell en b i).
{ intros b i Lo End;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Change as[Slot|(i & I & Diff)].
- left;rewrite <-Cell by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite <-Cell by(cbn in I;lia);exact Diff.
Qed.
End Qz26b0.

Module Qz26b1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz16e2 Qz16e8 Qzd52 Qz18 Qz2ac Qzd5d Qz81 Qz54 Qze9a Qzefe Qz16de Qze97 Qze9b Qz129c Qz670 Qzc08 Qz6a5 Qz159 Qz8c5.
Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Local Lemma early_interval (bs a:word 64):
88<=w2n a /\w2n a+8<=w2n bs ->
contained_word (n2w 88) (w2n bs+80-88) a.
Proof. unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. Qed.

Theorem returning_clear_storage_mark_keeps_early_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n a /\w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Low:88<=w2n(n2w 88:word 64))
by(exact(proj1(Bounds _ _ Own))).
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run (n2w 88)(w2n bs+80-88)a
Low ltac:(unfold contained_word in *;lia)ltac:(change(w2n(n2w 88:word 64))with 88;lia)((proj1(apart_as_segments _ _))Apart _ _ Own)
(early_interval bs a Cell)).
Qed.

Theorem returning_clear_storage_delete_keeps_early_cell {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret a:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
88<=w2n a /\w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & Domain & Byte & Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Disjoint:apart_from(fun b len=>b=n2w 88 /\len=w2n bs+80-88)row).
{ intros b len b' len' [-> ->] Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(state_frame t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(runtime_delete_writes inside last row next v Ready (proj1(path_mapped _ _ _ _ Map Seen))Table Eval a
(apart_cell row (n2w 88) (w2n bs+80-88)a Disjoint(early_interval bs a Cell))).
apply Writes;[left;lia|lia].
Qed.
End Qz26b1.

Module Qz26b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzd65 Qzdef Qz4f5 Qz26b1 Qzd4 Qz3 Qz1eb2 Qz1ea6 Qz1eaa Qz16e8 Qz1 Qz318 Qz16a Qz12a4 Qzd52 Qz18 Qzdf7 Qze78 Qze89 Qz129e Qz2ac Qz123e Qz12a3 Qze1 Qz31e Qze38 Qz81 Qz1eab Qz129a Qz54 Qz55 Qzed2 Qze97 Qz129c Qz1eac Qz5 Qzc08 Qz8f2 Qz1eb3 Qz6ac Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qz173 Qz129d Qz8c5 Qz1e69 Qzebc.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem indexed_storage_clear_reached_call_with_early {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
R caller /\read_indexes caller bs tx /\transaction_fields_after_record caller tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field caller tx spec) /\
(forall off,off+8<=72 ->gas_cell caller tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & EarlyCells);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(EarlyCells a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & EarlyCells).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(returning_indexed_clear_storage_mark en z t bs pl rows n bo arr tx log builder msg fence first
ret Map Tables Indexes Entered Supported Run)as(Next & ReadNext).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(returning_transaction_set_keeps_linked_fields z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query
(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & RecordCell & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
* split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(returning_clear_storage_mark_keeps_high_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(returning_clear_storage_mark_keeps_early_cell en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run Cell).
exact(EarlyCells a Cell).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables & Indexes & Ordered & Links & Cells & Scratch & EarlyCells).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(old_owned_region_keeps_transaction_fields z t bs pl rows n bo arr tx log builder msg fence first
hp hp (block_key_address bs)64 Tables Ptr Stop (N.le_refl _)Buffer (proj2 Order)Domain Byte Writes)as(Keep & RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(transaction_field_floor_frame z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
* intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
* split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(EarlyCells a Cell)|left].
pose proof(proj1 Order);lia.
Qed.

Local Abbreviation journal_del:=(function_body guestFn_jdel).
Theorem returning_indexed_storage_clear_with_early {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live & Indexes & Ordered & Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked
(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(indexed_storage_clear_reached_call_with_early en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & EarlyCells).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)
(returning_indexed_storage_delete_keeps_fields en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))
as(Live & IndexesLast & OrderedLast & LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+ intros a High;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_high_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(Scratch a High).
+ intros a Cell;change(memory(state_frame t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(returning_clear_storage_delete_keeps_early_cell en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(state_frame z)a=memory en a);rewrite Entry;exact(EarlyCells a Cell).
Qed.
End Qz26b2.

Module Qz26b3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qzd65 Qzd4 Qz3 Qz1e66 Qzd52 Qz18 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz54 Qzdd3 Qz1eae Qze97 Qz129c Qz670 Qz10bf Qzc08 Qz6a5 Qz159 Qz8c5.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Theorem transfer_jset_early {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Before After Log Cap Visit Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
intros a Low High.
assert(E:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
change(memory(state_frame t)a=memory s a);rewrite End;change(memory last a=memory s a).
transitivity(memory z a).
- apply(separated_row_set_word z last stop row key value rv a Ready Stop Hi MapZ Tab Key Value Eval).
exists (n2w 88),(w2n bs+80-88).
refine(conj _ (conj _ (conj _ (conj (proj1(apart_as_segments _ row)Apart (n2w 88) (w2n bs+80-88) E) _))));
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- apply Write;[left;lia|lia].
Qed.
End Qz26b3.

Module Qz26b4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz229a Qz2430 Qz225c Qz182f Qz26b2 Qz26b3 Qz225b Qzd4 Qz3 Qz1e67 Qz1e6a Qz1eaf Qz1eb6 Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qze97 Qz152e Qz5 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz233a Qz2623.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.

Theorem transfer_early_commit_reserved {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->(separated_account_commit_key tx ca \/reserved_address_key en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
preserves_reservations en st bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory st a=memory en a)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Pass & Scratch & Message);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* split.
{ intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(transfer_data u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Pass & Scratch & Message).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(Step:R v /\read_indexes v bs tx /\transaction_fields_after_record v tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field v tx spec) /\
preserves_reservations u v bs tx msg fence first).
{ destruct CK as[Bounds|CK].
- assert(Supported:(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key)).
{ intros from z hp row k At ArgKey _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en from ca (proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord ca))in Exact.
assert(Eq:k=ca)by(unfold has_word in ArgKey;rewrite Exact in ArgKey;now injection ArgKey).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High. }
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & Ix & Ord & Lk & _).
refine(conj New(conj Ix(conj Ord(conj Lk _)))).
intros X H;exact(proj1(relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval X H)).
- destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr (reserved_address_key_keep en u _ _ _ _ _ _ Pass CK) Eval)
as(New & Ix & Ord & Lk & Rs & _).
exact(conj New(conj Ix(conj Ord(conj Lk Rs)))). }
destruct Step as(New & NewIndexes & NewOrder & NewLinks & Own).
pose proof(transfer_jset_early en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Before After J C Visit Eval)as Early.
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
split.
{ intros a High.
rewrite(returning_commit_jset_keeps_high_cell en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(Early a (proj1 Cell)(proj2 Cell));exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_early u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(returning_indexed_commit_frame en t ret P Code Same Writers Run (conj Ready(conj Reads(conj Floor(conj Links(conj (fun _ H=>H)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))).
Qed.

Theorem transfer_early_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word en(strlit "addr")ca ->(separated_account_commit_key tx ca \/created_key en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
R t /\read_indexes t bs tx /\transaction_fields_after_record t tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field t tx spec) /\
preserves_reservations en t bs tx msg fence first /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,(88<=w2n a /\w2n a+8<=w2n bs) ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
refine(transfer_early_commit_reserved en t bs pl rows n bo arr tx log builder msg fence first ret ca
Map Ready Reads Floor Links Order Key Before After Log Cap Addr _ Run).
destruct CK as[K|(Al & _ & O)];[now left|right;exact(conj Al O)].
Qed.
End Qz26b4.

Module Qz26b5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz229a Qz2434 Qz2453 Qz2454 Qz220e Qz182f Qz2680 Qz26a9 Qz3 Qz1eb6 Qz1 Qz150a Qz1386 Qz44f Qz23 Qz12a0 Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz1ec6 Qz2ac Qz5d5 Qz123e Qze1 Qz81 Qz11c8 Qze3 Qz5 Qz670 Qz12ab Qz1e Qz8f2 Qz6ac Qzddd Qz173 Qz1eb8 Qz1ec3.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (function_body guestFn_get_account).

Local Example get_declaration:
FLOOKUP guest_table get=Some([(strlit "addr",One)],(account,One)) /\evm_quiet_fn get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table guestAst.

Import Parameters.
Theorem transfer_move_band ws sys input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys move en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall z t v key,reached move en (function_body guestFn_modify_state_commit) z ->R z ->
has_word z(strlit "addr")key ->
(separated_account_commit_key tx key \/created_key z bs tx msg fence first key) ->
evaluate(function_body guestFn_modify_state_commit,z)=(Some(panSem.Return v),t) ->setter_band z t ws bs) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\setter_band en fin ws bs.
Proof.
intros D start R main Sys Path Floor End Work Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Commit.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x /\preserves_reservations en x bs tx msg fence first /\setter_band en x ws bs).
assert(Range:forall addr,separated_block_account_key bs addr ->separated_account_commit_key tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr [Older|Upper];[left;lia|right;exact Upper]. }
apply(returning_transfer_observed en fin P value M (conj Live(conj(fun _ V=>V)(fun _ _ _=>eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte (Tables & Own & Word);split.
+ exact(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ split;[intros X V;exact(proj1(relocation_data x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
intros a L U;rewrite(f_equal fst Same:memory y=memory x);exact(Word a L U).
- intros x ((Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My ((Tables & Idx & Fields & Links) & Own & Word) Frame Upper _ _;split.
+ exact(indexed_table_heap_frame x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+ split;[intros X V;exact(proj1(relocation_heap x y bs tx msg fence first hp top Frame X(Own X V)))|].
intros a L U;destruct Tables as(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & Top & Limit & _).
pose proof(heap_fold x hp h (table_heap_before _ _ _ _ Frame) Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact(Word a L U)|lia].
- intros site args Here x body ls rt r y At (Tables & Own & Word) Enter Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y get args body ls rt r C (proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C (proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(indexed_transfer_tables_same_data x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:preserves_reservations en z bs tx msg fence first).
{ intros X V;exact(preserve_reservations_frame x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,has_word z(strlit "addr")key /\
(separated_block_account_key bs key \/created_key z bs tx msg fence first key)).
{ destruct(transfer_getter_address en z sender recipient (proj1 M) Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(created_key_keep en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\preserves_reservations z y bs tx msg fence first /\
forall a,contained_word msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(separated_creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(creation_account input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New & Keep & Words).
split;[exact New|split;[exact(preserve_reservations_trans en z y _ _ _ _ _ Oz Keep)|]].

pose proof(transfer_read_band input ctxt initial k lower sys z y bs pl rows n bo arr tx log builder msg fence first ws key v
D Map Sys (reached_trans _ _ _ _ _ _ Path Seen) Releases Saved (proj1 Tz)(proj1(proj2 Tz)) Floor End Work Safe Addr Run Time)as Band.
intros a L U;exact(eq_trans(Band a L U)(Word a L U)).
- intros u last rv Seen (Ready & Own & Word) Run.
assert(Lift:forall key,separated_block_account_key bs key \/created_key en bs tx msg fence first key ->
separated_account_commit_key tx key \/created_key u bs tx msg fence first key).
{ intros key [K|K];[left;exact(Range key K)|right;exact(created_key_keep en u _ _ _ _ _ _ Own K)]. }
destruct(creation_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient (Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Keep & Upper & Words).
split;[exact New|split;[exact(preserve_reservations_trans en u last _ _ _ _ _ Own Keep)|]].

intros a L U;refine(eq_trans _ (Word a L U)).
destruct(Qz1eb8.transfer_commit_reads_its_address en u sender recipient (proj1 M) Sender Recipient Seen)as[From|To].
+ exact(Commit u last rv sender Seen Ready From (Lift _ SenderRange) Run a L U).
+ exact(Commit u last rv recipient Seen Ready To (Lift _ RecipientRange) Run a L U).
Qed.
End Qz26b5.

Module Qz26b6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz229a Qz182f Qz2680 Qz26b4 Qz26b5 Qz3 Qz1 Qz44f Qz23 Qz1ebf Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qze3 Qz12ab Qz1e Qz8f2 Qz6ac Qz1e69.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).
Import Parameters.
Theorem transfer_move_protected ws sys input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let R:=fun s=>indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys move en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->R en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n sponge_frontier<=w2n bs ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
(separated_block_account_key bs sender \/created_key en bs tx msg fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx msg fence first recipient) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
R fin /\preserves_reservations en fin bs tx msg fence first /\setter_band en fin ws bs.
Proof.
intros D start R main Sys Path Floor End Work Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
refine(transfer_move_band ws sys input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first
sender recipient D Sys Path Floor End Work Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap _).
intros z t v key Entered (Layout & Indexes & Ord & Links) Addr Kind Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(transfer_table_bindings_at_reached en z move (function_body guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(transfer_early_commit z t bs pl rows n bo arr tx log builder msg fence first v key
(path_mapped _ _ _ _ M Entered) Layout Indexes Ord Links Order B Before After J C Addr Kind Run)
as(_ & _ & _ & _ & _ & _ & Early).
intros a L U;apply Early;lia.
Qed.
End Qz26b6.

Module Qz26b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e51 Qz1f3e Qz229a Qz1f3f Qz182f Qz2680 Qz26b6 Qz225b Qz10d5 Qzd54 Qzd4 Qz3 Qz17c Qz450 Qz150a Qzde Qze50 Qz32a Qz8b1 Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz473 Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz3d2 Qz8eb Qz123e Qz3dc Qz1ec8 Qze1 Qz31e Qz1d56 Qz81 Qz11c8 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem transfer_switch_band ws sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log builder anchor fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys prologue en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
setter_band en t ws bs.
Proof.
intros D start U P Sys ProSite Low Top Work Whole Cut Ev Fr Msg Live Journal From To SR RR.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f3e.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f3f.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,separated_block_account_key block key \/created_key en block tx anchor fence first key ->
separated_block_account_key block key \/created_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(created_key_keep en m _ _ _ _ _ _ Preserve K)]. }
destruct(transfer_move_protected ws sys input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first
sender recipient D Sys (reached_trans _ _ _ _ _ _ ProSite Move) Low Top Work Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0))as(_ & _ & Band).
intros a L U0;rewrite(Band a L U0);exact(f_equal(fun mem=>mem a)(f_equal fst Same)).
Qed.
End Qz26b7.

Module Qz26b8.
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
Import Qz2373 Qz24c5 Qz21b6 Qz23e6 Qz2527 Qz182f Qz2680 Qz26b7 Qz8b7 Qzd4 Qz3 Qzde Qz8b1 Qz23 Qz473 Qz18 Qz2ac Qz5d5 Qz3dc Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz170f Qze3 Qz5 Qz12ab Qz1e Qz86c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma readable_paid_move_band ws sys input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->readable_paid_keys pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word cm ->
reached(function_body guestFn_frame_start)entry prologue p ->state_frame p=state_frame entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
setter_band p t ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root) Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp & R & K & Links).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(transfer_switch_band ws sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main (reached_trans _ _ _ _ _ _ At Pro)) Floor Top Work Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qz26b8.

Module Qz26b9.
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
Import Qzd65 Qz1c09 Qz262a Qz20f7 Qz1f39 Qz2151 Qz8b7 Qz1386 Qzd52 Qz1ba Qz1c74 Qz1321 Qz1390 Qze99 Qz5 Qz670 Qz159 Qz4f.
Import Qz2617.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ListNotations.

Lemma world_step {F}(origin x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
heap_ptr_at x hp ->heap_ptr_at z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall ws item,live_cache origin ws item ->live_cache x ws item ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
destruct_layout_step origin z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep Old ws item items Placed Gap Seed Prefix.
destruct(Old ws item items Placed Gap Seed Prefix)as(Rows & Cache).
pose proof(Keep ws item (proj1 Prefix)(proj1 Cache))as Mem.
destruct(cache_slot_below_block origin ws bs item (proj1 Prefix) Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(heap_fold x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
2:{ pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
pose proof(heap_fold x hp h P H)as E;subst h.
split.
+ exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(cache_regions_frame x z hp stop ws item Ready (proj1 Span) (Keys (strlit "ws")ltac:(cbn;tauto)) D B0 _).
intros b len a R C.
destruct(cache_regions_fit x hp ws item Base Ready b len R)as(_ & _ & End).
unfold contained_word in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(instance_segment_after_header x hp item Re b len Seg);lia.
+ refine(conj Clear(conj Buf _)).
destruct Cache as (_ & _ & _ & q & o & f & w & L & Sep).
pose proof(heap_fold x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(runtime_lookup_layout_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(lookup_layout_above_block x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(lookup_layout_below x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)].
}
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(fresh_row_frame x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm items
Rows Lay After D B0 _ Bs Ts _ (ex_intro _ stop(conj T(conj Al Span)))).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a [[B|[Tx|[M|(r & b & len & I & Seg & Cell)]]]|J];apply Mem;
try solve[unfold contained_word in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(reusable_table_contents_segments x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold contained_word in Cell;unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qz26b9.

Module Qz26ba.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz26b9 Qz2617 Qz1675 Qz1ba Qzd52.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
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

Definition storage_globals:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"].
Example storage_global_check:
forallb(fun k=>forallb(Qz17c.entry_ok k jn_family)(functions guestAst) &&
keeps_key k jn_family (function_body guestFn_emit_transfer_log) &&
keeps_key k jn_family (function_body guestFn_run_precompile))storage_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma paid_emit_layout input ctxt s0 k (x y:S) child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start (function_body guestFn_emit_transfer_log)x ->
frame_record child ->active_child x child ->scratchStart<=w2n floor ->fresh_logs_above x child floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
Ready x ->Step x ->evaluate(function_body guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & _).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(transfer_log_frontier x y _ hp rv (or_introl eq_refl) Mx Ptr Al Lim Run)as(top & Stop & Align & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(world_step origin x y hp top bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr Stop Align Span Dom Byte _ Before After _ Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(run_keeps_key _ _ C (function_body guestFn_emit_transfer_log,x)(proj1 Mx) B _ _ Run).
- intros ws item _ _ a _ Low.
refine(emitter_older_word input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l & data & L & Fit & Hi & Slot & Data & Count & Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap)) _)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i & I & ->)|Band];[rewrite frame_slot_offset by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End Qz26ba.

Module Qz26bb.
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
Import Qz236f Qz2358 Qz229a Qz21b6 Qz2353 Qz236e Qz236c Qz251e Qz22eb Qz220e Qz236d Qz2352 Qz236b Qzd4 Qz3 Qz60f Qz2b5 Qz188a Qz172e Qzd7b Qzf2 Qz4a Qz2c2 Qzde Qz172f Qze50 Qz3d1 Qz8b1 Qz378 Qz12a0 Qz4e7 Qz18 Qz1374 Qzdbc Qz2c4 Qz4eb Qze91 Qz2ac Qz1b65 Qz81 Qz54 Qz55 Qz170f Qz49e Qze43 Qz5 Qz12ab Qz3b9 Qz1b62 Qz86c Qz1349 Qz159 Qzddd Qz63.
Import Qz2520 Qz26ba Qz17c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition paid_layout_entry (s t:S) (rec:word 64):Prop:=
exists entry final child cr msg out,
reached begin_generic s(function_body guestFn_frame_start)entry /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
memory_globals t=memory_globals final /\
active_child entry child /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
w2n child+280<=w2n msg /\w2n msg+176<=w2n rec /\
gas_cell entry child 112=panSem.Word msg /\readable_start_mode entry child cr msg /\
transfer_arguments s entry msg /\
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a) /\
(forall key,List.In key storage_globals ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).

Theorem paid_layout_entry_at (s t:S) ev rec tail root stack:
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->log_between s ev rec ->message_site_mode false s t ev rec ->
readable_launch_rows s ->
paid_layout_entry s t rec.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0 ((Ev & Old & Emp0 & _) & _) Between
(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & SpRec & G & Addr & Stor & Outer & Up & Older & Qt & Args & Zero & Mark & Keys & Len) Rows.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S0;injection S0 as <-.
destruct(output_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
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
destruct(resume_output_marks begin_generic s ready endcall cr rv
After Mr CurR Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Saved & OffArg & Sz & Marks & Keep & Body & Fin).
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
{ intros a H;rewrite (Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i & I & ->);rewrite frame_slot_offset in H by lia;lia. }
pose proof(opening_keeps_registered en opened entry s msg (proj1 Me) Gen Gentry _ Open)as Registered.
assert(Q:readable_start_mode entry child cr msg).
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
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- refine(conj Registered(conj OlderEntry _)).
intros key I0.
assert(Check:forallb(fun k=>forallb(Qz17c.entry_ok k opening_calls)(functions guestAst) &&
Qz17c.keeps_key k opening_calls (function_body guestFn_frame_open))storage_globals=true)
by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite Gentry,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,en) (proj1 Me) B _ _ Open).
cbn[snd];rewrite Gen,FLOOKUP_UPDATE.
destruct I0 as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity.
Qed.

Lemma paid_layout_opening (pre en mid:S) ev rec tail root stack:
mapped en ->guest_arenas en ->memory_globals en=memory_globals pre ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state pre ev rec ->
current_chain pre ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
log_between pre ev rec ->readable_launch_rows en ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
paid_layout_entry en mid rec.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(executing_stack_data pre en ev rec Data Stack)as St.
assert(L:log_between en ev rec).
{ unfold log_between,gas_cell;rewrite (f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:current_chain en ev rec tail).
{ exact(conj (proj1(proj1 St))(conj (proj1(proj2(proj1 St)))
(spill_chain_memory pre en ev rec _ (f_equal fst Data) (proj2(proj2 Chain))))). }
exact(paid_layout_entry_at en mid ev rec tail root stack C Nest M Arena Fr Sep St L
(reached_message_site_mode false en mid ev rec (proj1 M) Arena Fr Sep St L Logic.I Gen) Rows).
Qed.
End Qz26bb.

Module Qz26bc.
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
Import Qz2373 Qz23e6 Qz23e8 Qz2680 Qz8b7 Qz3 Qz17c Qz2ee Qz3c9 Qz3c8 Qz3e4 Qz4a Qz2c2 Qzde Qz8b1 Qz3de Qz473 Qz18 Qz3dc Qz81 Qz54 Qz5 Qz12ab Qz18a1 Qz18ac Qz3db Qze63 Qz4f.
Import Qz1ef9 Qz1f0c Qz1f0e Qz2617 Qz2618 Qz1576 Qzd52 Qz55.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (origin:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma paid_start_frame (x y:S):state_frame y=state_frame x ->Step x ->Step y.
Proof. exact(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y). Qed.

Lemma paid_start_layout (s t:S) ev rec ret:
mapped s ->empty_word s ->active_child s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
evaluate(prologue,en)=(r,z) ->finish_or_error r ->Step z) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(frame_start_bound_result _ _ _ (proj1 M) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v & B & _ & S0)|(v & handler & B & Err & S0 & Ch & Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(paid_start_frame z before S0 (Keep en z _ Site Entry B Logic.I)).
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S0.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).

destruct(exception_catalog_footprint st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys & Words).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(paid_start_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D & _ & Byte & _).
intros ws item labels Placed Clear Seed Pfx.
destruct(paid_start_frame z st Hst (Keep en z _ Site Entry B eq_refl) ws item labels Placed Clear Seed Pfx)as(Rows & Cache).
split.
+ apply(rows_dispatch_words bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo labels Before After st u (function_body guestFn_frame_exception) _ Rows Hand).
* intros key I0;apply Keys;apply in_or_app;now left.
* intros key I0;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ ((function_body guestFn_frame_exception),st)(proj1 Mst) _ _ _ Hand);
destruct I0 as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
+ refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first st u _ _ D Byte _ Cache).
* intros key I0;apply Keys;apply in_or_app;now left.
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_frame_exception,st)(proj1 Mst) eq_refl _ _ Hand).
* intros q Bound;apply Words;lia. }
destruct Pre as(R & Prev).
apply(paid_start_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & Byte & _).
destruct(startup_tail_writes _ _ _ _ R Tail)as(G & W).
apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After before last);[|exact Prev].
refine(conj G(conj D(conj Byte _))).
intros a Bound;destruct W as[->|(_ & Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite frame_slot_offset in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Prologue.
End Qz26bc.

Module Qz26bd.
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
Import Qz2373 Qz26ad Qz23e6 Qz23e9 Qz2680 Qz8b7 Qze68 Qz3 Qz17c Qz1218 Qz150a Qz172e Qzde Qz172f Qz8b1 Qz23 Qz473 Qz18 Qz2ac Qz123e Qz18bd Qz60d Qz3dc Qz197f Qze1 Qz31e Qz81 Qz479 Qz55 Qz1b5b Qze3 Qz5 Qz12ab Qz1e Qz8b3.
Import Qz26ba Qz23e7 Qz2617 Qz2618 Qzd52.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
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

Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x /\Step x).
Lemma paid_layout_data (x y:S):
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B (Init & Old);split.
- exact(paid_heap_data pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.

Lemma paid_prologue_layout input ctxt s0 k (p z:S) child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->
active_child p child ->frame_record child ->scratchStart<=w2n floor ->fresh_logs_above p child floor ->
(forall w,w2n floor<w2n w ->transfer_call_frame p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->finish_or_error r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->Both t) ->
(forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p Both site(strlit "run_precompile")args) ->
Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof prologue_effect_shared as Check.
refine(checked_effects_sound prologue p Both paid_layout_data prologue_mutates _ Mp _ Check p r z (reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(mutates_names f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:fresh_logs_above x child floor).
{ apply(fresh_log_fields_memory_frame p x child floor Fr Fresh).
intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At (ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(path_code _ _ (proj1 Mp) _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ (proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(quiet_call_finishes_as_return x y (strlit "emit_transfer_log") args b ls rt v C ltac:(vm_compute;reflexivity) Enter Body Good)as(rv & ->).
assert(B:b=function_body guestFn_emit_transfer_log)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first x (set_locals ls(dec_clock x)) eq_refl (proj1 Prev))as TablesX.
split.
+ exact(paid_emit_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F TablesX Body).
+ exact(paid_emit_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k
(set_locals ls(dec_clock x)) y child floor rv D M (reached_trans _ _ _ _ _ _ Root Visit) Fr A Lo F Before After TablesX
(proj2(paid_layout_data x (set_locals ls(dec_clock x)) eq_refl eq_refl eq_refl Prev)) Body).
Qed.
End Prologue.
End Qz26bd.

Module Qz26be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1e51 Qz1f3e Qz229a Qz1f3f Qz182f Qz2680 Qz26b6 Qz225b Qz10d5 Qzd54 Qzd4 Qz3 Qz17c Qz450 Qz150a Qzde Qze50 Qz32a Qz8b1 Qz23 Qz6ad Qz1ebf Qzd52 Qzce7 Qzcca Qz876 Qz473 Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz3d2 Qz8eb Qz123e Qz3dc Qz1ec8 Qze1 Qz31e Qz1d56 Qz81 Qz11c8 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac.
Import Qz8b7 Qz262e Qz2618 Qz1f39 Qz2617.
Open Scope N_scope.

Local Abbreviation move := (function_body guestFn_move_ether).

Import Parameters.
Local Opaque evaluate guest_table guestAst.
Import extra.

(* Track the concrete root message, even though the transfer arguments
   are loaded from the nested message on the scratch stack. *)
Theorem transfer_switch_layout origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys prologue en ->
storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/created_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/created_key en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
Step t.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f3e.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f3f.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(quiet_call_finishes_as_return s t (strlit "move_ether") args move ls rt outcome (proj1 Ms)
ltac:(vm_compute;reflexivity) Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,separated_block_account_key block key \/created_key en block tx anchor fence first key ->
separated_block_account_key block key \/created_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(created_key_keep en m _ _ _ _ _ _ Preserve K)]. }

refine(transfer_layout input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient
D Sys (reached_trans _ _ _ _ _ _ ProSite Move) Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0)).
apply(layout_move origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
Qed.
End Qz26be.

Module Qz26bf.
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
Import Qz2373 Qz24c5 Qz21b6 Qz23e6 Qz2527 Qz182f Qz2680 Qz26b7 Qzd4 Qz3 Qzde Qz8b1 Qz23 Qz473 Qz18 Qz2ac Qz5d5 Qz3dc Qz31e Qz81 Qz11c8 Qz54 Qz55 Qz170f Qze3 Qz5 Qz12ab Qz1e Qz86c.
Import Qz26be Qz1f39 Qz2617 Qz8b7.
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

Lemma paid_move_layout sys input ctxt s0 k lower (en entry p:S) child cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->
memory_globals en=memory_globals pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
transfer_arguments en entry cm ->readable_paid_keys pre en bs tx msg fence first ->Tables pre ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
active_child entry child ->frame_record child ->gas_cell entry child 112=panSem.Word cm ->
reached(function_body guestFn_frame_start)entry prologue p ->state_frame p=state_frame entry ->
lower<=clock(snd(evaluate(prologue,p))) ->
forall site s args body ls rt,reached prologue p site s ->calls_here site(strlit "move_ether")args ->
Qz81.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->finish_or_error outcome ->
Step t.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(readable_paid_entry_tables pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
(path_mapped _ _ _ _ M Root) Data Dom Byte At Keys Low Args Rows T J)
as(H & Te & Je & sender & recipient & From & To & A & C).
pose proof(paid_heap_frame pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.

destruct Seed as(Tp & R & K & Links).
pose proof(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,gas_cell p q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(transfer_switch_layout origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main (reached_trans _ _ _ _ _ _ At Pro)) Layout Old Whole Time ltac:(unfold active_child;rewrite G;exact Ev) Fr (eq_trans(Cells _ _)Ptr)
Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A)
(readable_key_keep entry p _ _ _ _ _ recipient (preserve_reservations_frame entry p _ _ _ _ _ E) C) site s args body ls rt
Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qz26bf.

Module Qz26c0.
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
Import Qz2373 Qz21b8 Qz21b6 Qzd54 Qzd4 Qz3 Qz17c Qz12a0 Qz6ad Qz1ebf Qz18 Qz81 Qz55 Qz170f Qz1828 Qz5 Qz12ab Qz86c Qz159 Qz8c5.
Import Qz2ac Qz23 Qz8b7 Qz23e4 Qz23e5 Qz182f Qzde Qz473 Qz5d5 Qz3dc Qz54 Qz31e Qze3 Qz1e Qze50 Qz8b1.
Import Qz23e6 Qz21fc Qz21fe Qz172e Qz2b5 Qz1c51 Qz1350 Qzddd Qz4a.
Import Qz23e7 Qze68 Qz60d Qz197f Qz18bd Qz1b5b Qz8b3 Qz172f Qze1 Qz150a Qz123e Qze89 Qz1218 Qz479.
Import Qz23ea Qz23eb Qz1956 Qz616 Qz2f2 Qz319 Qz450 Qz455 Qz8eb Qzad2 Qz4f.
Import Qz26ab Qz26ba Qz23ec Qz26b9 Qz2617 Qz1f39 Qz1c09 Qz21ab Qzd52 Qz1675 Qz44f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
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

Lemma paid_dispatch_layout input ctxt s0 k (p:S) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start prologue p ->active_child p child ->frame_record child ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall site args,calls_here site(strlit "run_precompile")args ->
preserves_invocation prologue p (fun u=>Ready u /\Step u) site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Layout Before After site args Here x b ls rt r y At (Init & Old) Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as C.
assert(A:active_child x child).
{ unfold active_child;rewrite(proj2(reached_keeps_key _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=precompile_dispatch)by(rewrite(Qz1218.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp & old & fresh & warm & Ptr & Al & Lim & BT & TF & FM & Top & FH & Bs & _).
destruct(prologue_writer_heap_floor x y (strlit "run_precompile") args precompile_dispatch ls rt r (w2n hp) C (or_intror(or_introl eq_refl))
Enter (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim))) Run Flow)as(stop & End & Span).
assert(Range:heap_in_range en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(declaration_base _ _ _ D)as Base.
assert(Pure:writes_other_heap precompile_dispatch=true)by(vm_compute;reflexivity).
destruct(heap_run_post Qz1e.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)
(precompile_dispatch,en)Hit Pure _ _ Run (finish_resumes r Flow)(N.le_0_l _)Range)as(other & Ptr' & _ & _ & Align).
rewrite End in Ptr';injection Ptr' as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

split.
- exact(paid_dispatch_tables pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x precompile_dispatch ls rt r y At Init Enter Run Flow).
- refine(world_step origin x y hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr End Align Span Dom Byte _ Before After _ Old).
+ intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(run_keeps_key _ _ Cl (precompile_dispatch,en) C B _ _ Run).
+ intros ws item Orig Current a Above Below.
destruct Layout as(w & q & rows0 & _ & PW & _ & _ & Cache & _).
destruct(live_cache_unique origin ws item w q Orig (proj1 Cache))as(-> & ->).
destruct Current as(_ & _ & _ & _ & _ & World & _).
exact(world_dispatch_word input ctxt s0 k p en child ws hp a r y D Root Visit A Fr ltac:(lia) World Ptr Lim Above Below Run Flow).
Qed.
End Prologue.
End Qz26c0.

Module Qz26c1.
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
Import Qz1ef9 Qz1c09 Qz2373 Qz21ab Qz26ac Qz26ae Qz23e6 Qz26af Qz26b0 Qz2528 Qz2527 Qz2521 Qz26b8 Qz2520 Qz2680 Qz267a Qzd4 Qz3 Qz17c Qz172e Qz44f Qz4a Qze50 Qz8b1 Qz23 Qz3de Qz18 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz86c.
Import Qz26bb Qz26bc Qz26bd Qz26bf Qz26c0 Qz26b9 Qz1f39 Qz2617 Qz2618 Qz8b7 Qzd52 Qz159 Qz4f.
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

Lemma paid_child_layout sys input ctxt s0 k lower (en t:S) rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->paid_layout_entry en t rec ->
memaddrs t=memaddrs en ->be t=be en ->Step t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals) Dt Bt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

apply(layout_move origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final t).
{ refine(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi))) _))).
intros;now rewrite(f_equal fst End:memory t=memory final). }
refine(paid_start_layout origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).

assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
assert(H:heap_ptr_at entry hp).
{ unfold heap_ptr_at;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(world_step origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte) _ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(paid_move_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(proj2(paid_prologue_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first Before After input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow TimeP _
(paid_dispatch_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k p child D Visit A Fr Low Front Layout Before After))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(Frame site x args body ls rt Seen Here Enter v y Call Good).
Qed.
End Prologue.
End Qz26c1.

Module Qz26c2.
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
Import Qz1ef9 Qz1c09 Qz2373 Qz21ab Qz26ac Qz26ae Qz23e6 Qz26af Qz26b0 Qz2528 Qz2527 Qz2521 Qz26b8 Qz2520 Qz2680 Qz267a Qz8b7 Qzd4 Qz3 Qz17c Qz172e Qz44f Qz4a Qze50 Qz8b1 Qz23 Qz3de Qz18 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz86c.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma readable_paid_child_band ws sys input ctxt s0 k lower (en t:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys begin_generic en ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
w2n sponge_frontier<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
memory_globals en=memory_globals pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(begin_generic,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
readable_paid_keys pre en bs tx msg fence first ->readable_child_entry_mode en t ev rec tail root stack ->
memaddrs t=memaddrs en ->be t=be en ->Ready t /\setter_band pre t ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Front World Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Older) Dt Bt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
apply(paid_band_data pre bs pl rows n bo arr tx log builder msg fence first ws final t End
(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(paid_start_band pre bs pl rows n bo arr tx log builder msg fence first ws entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
assert(Name:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals E:globals p=globals entry).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) begin_generic en _ _
(proj1 Me) eq_refl At));exact World. }
assert(Initial:setter_band pre p ws bs).
{ intros a L U0;rewrite(f_equal memory E:memory p=memory entry).
rewrite Older by (pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & BT & TF & FM & MF & FH & _);
change(w2n hp<=scratchStart)in Lim;lia).
now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(readable_paid_move_band pre bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Floor Top Work Data (eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(paid_prologue_band pre bs pl rows n bo arr tx log builder msg fence first ws input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow TimeP _
(paid_dispatch_band pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child ws D Visit A Fr Low Front Name)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
intros a L U0;rewrite(Frame site x args body ls rt Seen Here Enter v y Call Good a L U0);exact(Initial a L U0).
Qed.
End Prologue.

Lemma band_cache_stable (s pre t:S) ws item pl bs:
live_cache s ws item ->live_cache pre ws item ->setter_band pre t ws bs ->~cache_header_write s t pl bs.
Proof.
intros Old Live Keep (w & q & Other & _ & Base & Fit & Change).
destruct(live_cache_unique s ws item w q Old Other)as(-> & ->).
apply(shared_cache_descriptor s pre ws item Old Live).
assert(Cell:forall b i,w2n ws<=w2n b ->w2n b+i+8<=w2n bs ->gas_cell t b i=gas_cell pre b i).
{ intros b i Lo End;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia. }
destruct Change as[Slot|(i & I & Diff)].
- left;rewrite <-Cell by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite <-Cell by(cbn in I;lia);exact Diff.
Qed.
End Qz26c2.

Module Qz26c3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import extra.
Import Ast.
Import Qz1c5b Qz2377 Qz1c09 Qz236f Qz21bf Qz229a Qz2617 Qz26aa Qz223b Qz23cc Qz23ce Qz1f38 Qz181e Qz2231 Qz269b Qz20fa Qz21ab Qz21ad Qz235a Qz2353 Qz2395 Qz20f7 Qz1f3c Qz26c1 Qz2244 Qz2393 Qz21c2 Qz26bb Qz2243 Qz2362 Qz2374 Qz2387 Qz21bb Qz223a Qz2392 Qz235c Qz223e Qz2517 Qz251e Qz2515 Qz26c2 Qz2527 Qz2520 Qz2523 Qz2522 Qz22eb Qz2351 Qz2360 Qz2234 Qz21c0 Qz222a Qz2685 Qz269a Qz26a2 Qz2240 Qz2680 Qz222b Qz222c Qz2238 Qz21c1 Qz236b Qz2230 Qz1f3a Qz2151 Qz8b7 Qz1b56 Qzd4 Qz3 Qz1 Qz1197 Qzf94 Qzf90 Qz1899 Qz188a Qz44f Qz1a9 Qz4a Qzde Qz2c8 Qze50 Qz3d1 Qzfc Qz8b1 Qz480 Qz127b Qz23 Qz1b44 Qz1aac Qzd52 Qz12bc Qz473 Qz133e Qz1aff Qz477 Qz1bee Qzf21 Qzf45 Qze0 Qz18 Qz1da Qzdf7 Qze89 Qz1c4d Qz2ac Qz5d5 Qz15af Qz31e Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz5 Qz1e Qz8f2 Qz86c Qzf73 Qz173 Qz2070 Qz63 Qz4f Qz68.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanPaidAccountStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_paid_account_storage input ctxt s0 k sys h op ev rec a lower kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->active_child h ev ->state_frame h=state_frame s ->
guest_arenas s ->root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->cellP s ev rec a(memory s a) ->
forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->
calls_here site f args ->reached(before_mark funds_mark(function_body f0))h site x ->Live ev rec a x ->
Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX.
pose proof(proj1(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender))as((_ & ((Rz & Cz) & _) & _) & _).
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof LiveX as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique x ws item w q (proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
enough(Band:setter_band x z ws bs)by(intros q0 Lo Hi;apply Band;lia).
destruct Names as[->| ->].
- destruct(readable_argument bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At (Sender eq_refl) Here Enter
(located_readable_current_key s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc
(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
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
exact(get_account_band input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
- assert(Addr:has_word(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(funds_alive_operand op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga (proj1 Cell) Root)
site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in *.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Handler At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(function_body guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[calls_here]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}

destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(alive_band ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo (ev+n2w 240)%w
D Sys Path U P Time Floor Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) (proj1 Ix) Addr KeyArg Low End Work Run).
Qed.
End Loss.
End ScanPaidAccountStorage.

Section ScanPaidStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_paid_storage input ctxt s0 k sys lower h pre op r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in let f0:=opcode_decl op in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
(op=241 \/op=242) ->state_frame h=state_frame s ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
paid_lookup_safe s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(paid_sites_at s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init (proj1 Seed) Fr Stack)as Price.

pose proof(fun site args x p ls rt v z=>scan_funds_record_storage address lo kb buf input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(state_frame s));rewrite <-H;exact Mh).
assert(Ev:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(readable_paid_account_site s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec (ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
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

destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>LayoutAt x /\Links ev x /\Tables x /\target_cells s x ev msg).
assert(Shift:forall x z,setup_plain x z ev ->Extra x ->Extra z).
{ intros x z D0 (Lx & T);exact(conj(scan_refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(paid_record_watch s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit (((WaX & Lx0 & Other) & BgX) & Rx) Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z ->
((copy_watch s z bs tx msg fence first ev rec a /\Extra z) /\placed_frame_buffer z ev /\guest_arenas z) /\record_words s z rec).
{ intros ((W & T) & Bg) R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(scan_expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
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

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/
f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply member_name_in in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:evm_quiet_fn f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
calls_here q(strlit "ext_code_of")args' ->reached(before_mark funds_mark(function_body f0))h q y ->
Live ev rec a y ->Qz81.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(lookup_arg bs tx (set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[calls_here]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _ (fun _ _=>Miss))));discriminate. }

destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz & W & Len).
apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
exact(scan_paid_account_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell
site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+ assert(Key:setup_key (set_locals ls(dec_clock x)) ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ refine(funds_other_warm op h x site args Op Mh Visit Here _).
destruct(wmark(masked_operand_name op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(setup_masked_key x ev ls Fr (proj2(proj2 I0))).
exact(funds_masked_argument op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(setup_message bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init) site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj (fun _=>Cold) _)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(setup_warm_call s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga)) Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(paid_warm_call x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr (proj1(proj1(proj1(proj2 Wa)))) Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ exact(scan_warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(record_trans s x z rec Rx (record_scratch x z ev rec (proj1(proj2 Wa)) Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz) _)) Bg).
refine(conj TableZ(target_trans s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(before_mark funds_mark(function_body f0))h cost_program en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(price_suffix en z val (fun y=>Live ev rec a y /\record_words s y rec /\LayoutAt y) Mx Body
_ (fun u I=>proj2(proj2(proj1 I))) _ _).
* intros u y E Dom B (Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(scan_refund_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory u y _) Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold gas_cell;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Fresh (Lu & Ru & Su);split.
-- exact(paid_fresh s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(scan_fresh_storage start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(record_trans s u y rec Ru (record_scratch u y ev rec (proj1(proj2(proj1(proj1 Lu)))) Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext cost_program en [Var Local(strlit "addr")] b ls0 ty val0 y (conj eq_refl eq_refl) Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0) Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(record_trans s x y rec Rx Kp)(Pass (scan_storage_layout_frame start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(record_trans s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold gas_cell;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec (f_equal (@memory_globals _) H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(scan_storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold gas_cell|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(paid_tables_heap _ _ _ _ _ _ _ _ _ _ _ _ s h Seed (fun key0 _=>_) (f_equal (@memaddrs 64 _)H)(f_equal (@be 64 _)H) _).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(refund_same s h H));split;auto|].
exact(root_driver_memory_frame s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End ScanPaidStorage.

Section ScanPaidStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_paid_storage_exit input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=opcode_decl op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->
storage_key_order bs tx ->
(op=241 \/op=242) ->
state_frame h=state_frame s ->
evaluate(function_body f0,h)=(r,t) ->finish_or_error r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz188a.executing_stack_state s ev rec ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
let Layout:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre u en mid val,
evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
(exists target,caller_path funds_mark target u(function_body f0)h) ->
memory_globals pre=memory_globals u ->r=Some(panSem.Return val) ->
reached(function_body f0)h begin_generic en ->active_child en ev ->memory_globals en=memory_globals u ->
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->state_frame t=state_frame mid ->
paid_addresses u en ->Live ev rec (ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Push.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Mx).
pose proof(executing_stack_floor s ev rec St)as Lo.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LayoutS))as Safe.
assert(Prefix:forall pre result,evaluate(before_mark funds_mark(function_body f0),h)=(result,pre) ->launch_flow result ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(scan_paid_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Reject:forall pre,Live ev rec (ev+n2w 112)%w pre ->Layout pre ->rejection_tail pre t ev ->
Layout t /\driver_stack_placed t).
{ intros pre ((Watch & _) & _) L Tail.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i refund_frame_fields ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(scan_refund_storage start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }

assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(funds_run h t f0 r ev (fun _=>True) Kind Shape Exec (fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L).
destruct(Reject t LiveP L(rejection_tail_same t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(rejection_tail pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(function_body f0)h begin_generic en ->guest_arenas en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(generic_arenas input ctxt s0 k lower en D U P (reached_trans _ _ _ _ _ _ Sys A) _).
pose proof(reached_return_time _ _ _ _ A)as T.
destruct(evaluate(begin_generic,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(funds_success f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(scan_storage_layout_frame start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L)).
Qed.
End Loss.
End ScanPaidStorageExit.

Section ScanPaidStoragePush.
Theorem scan_paid_storage_closed op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=241 \/op=242) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) (Target0 & Marks & _)
Layout Good SP.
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
refine(scan_launch_storage_dispatch start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:opcode_decl op=guestFn_op_call \/opcode_decl op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(scan_paid_storage_exit s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X) Layout Init Seed Target _).
intros pre u en mid value Exec (target & PaidPath) Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:active_child h ev)by(change(active_child(state_frame h)ev);rewrite H;exact E).
assert(Flow:launch_flow (@None (result 64)))by exact Logic.I.
pose proof(paid_lookup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor KeyGap After Order (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))as Safe.
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(no_paid_alive s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)).
apply(readable_sender s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Op Mh Eh H Arena Init Seed Target).
apply(reduce_paid_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h (opcode_decl op) ev lower kb D Root Hit U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)).
apply(paid_accounts_only s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(reduce_paid_price s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(paid_loss s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ AtEn))as Clock.
assert(Aen:guest_arenas en).
{ refine(generic_arenas input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:memory_globals en=memory_globals pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(executing_stack_data pre en ev rec Same Stack)as St.
pose proof(log_between_switch _ _ _ _ Up(log_between_packet _ _ _ (proj1(proj1(proj2 X)))))as Log.

assert(PreChain:current_chain pre ev rec tail).
{ exact(conj (proj1(proj1 Stack))(conj (proj1(proj2(proj1 Stack)))
(upper_spill s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(row_transfer_tables pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions (proj1 IxPre) OrderPre MarkPre)as(Tables & Journal).
pose proof(located_readable_current_key s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target (conj Msg High) Pres)as Input.
assert(Rows:readable_launch_rows en).
{ refine(handler_readable_launch_rows _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(readable_input_rows h pre u ev (opcode_decl op) target bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(readable_paid_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(paid_keys_from_path h pre u en ev (opcode_decl op) target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(proj1 Prefix)as PreCache.
destruct(cache_slot_below_block pre ws bs item PreCache Placed)as(Bottom & Ceiling).
pose proof(live_cache_same pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & BaseWs & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by lia.
destruct(readable_paid_child_band pre bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws sys
input ctxt s0 k lower en mid ev rec tail root stack D U P Root AtEn Bottom Ceiling
Work (proj1 Work) Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(Ready & Band).
assert(PlacedMid:cache_placed mid ws bs).
{ apply(cache_placed_slab pre mid ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Low Top;apply Band;lia. }
assert(Initial:destruct_layout_step s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(paid_layout_opening pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(paid_child_layout pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)as Last.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Good E)
as(w & q & list0 & P0 & G0 & F0 & C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid & CacheMid).
destruct(live_cache_unique pre ws item w q PreCache (proj1(proj2(Initial w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;exact(conj Work(conj PW(conj PlacedMid(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
Qed.
End ScanPaidStoragePush.
End Qz26c3.

Module Qz26c4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qz21bf Qz2375 Qz229a Qz2244 Qz2243 Qz2362 Qz21bb Qz2518 Qz2517 Qz22eb Qz2685 Qz2680 Qz222b Qz2238 Qz1f39 Qz8b7 Qzd4 Qz3 Qz1 Qz1197 Qz44f Qzde Qz23 Qzd52 Qz12bc Qz1c1d Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz31e Qz81 Qz8b8 Qz11c8 Qz54 Qze3 Qz5 Qz1e Qz173.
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

Theorem create_account_band ws input ctxt s0 k sys h ev rec lower kb a:
let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys(function_body f0)h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->state_frame h=state_frame s ->
paid_tables bs pl rows n bo arr tx log buf msg fence first s ->readable_target bs tx msg fence first s ev ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
forall site args x p ls rt val z,calls_here site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->gas_cell x ev 112=gas_cell s ev 112 ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->setter_band x z ws bs.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work.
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
exact(get_account_band input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Held:created_key en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(owning_state_frame x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(created_key_reads en bs tx msg fence first target Held (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).

Qed.
End Loss.
End Qz26c4.

Module Qz26c5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import extra.
Import Ast.
Import Qz23b8 Qz21bf Qz23be Qz26c4 Qz23bd Qz238a Qz2375 Qz2376 Qz262a Qz23bf Qz23b7 Qz23b0 Qz181e Qz269b Qz20fa Qz21ab Qz21ad Qz235a Qz2353 Qz20f7 Qz21c2 Qz2243 Qz21bb Qz23b1 Qz2389 Qz252a Qz2518 Qz2515 Qz22eb Qz2351 Qz2360 Qz2234 Qz21c0 Qz236a Qz269a Qz26a2 Qz222b Qz222c Qz2238 Qz21c1 Qz1f39 Qz2352 Qz236b Qz2151 Qz1649 Qz8b7 Qzd4 Qz3 Qz17c Qz1c1f Qz1197 Qz450 Qz3c9 Qz188a Qz189f Qz1386 Qz44f Qz1a9 Qz2c2 Qzde Qz3d1 Qz8b1 Qz480 Qz127b Qz23 Qz1aac Qzd52 Qz473 Qz133e Qz1aff Qz1be1 Qz41a Qz1c1d Qz477 Qz1bee Qzf21 Qzf45 Qze0 Qz18 Qz1da Qzdf7 Qz1374 Qze89 Qz2ac Qz5d5 Qz15af Qze93 Qz31e Qz81 Qz54 Qz55 Qze3 Qz44e Qz5 Qz1e Qz8f2 Qz159 Qz63 Qz4f Qz68.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context (ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x /\record_words s x rec).

Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n sponge_frontier<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+journal_bytes<=w2n tx).
Context (start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation Has:=(fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma scan_fresh_creation_layout x z hp top:
fresh_output x z hp top ->Has x ->Has z.
Proof.
intros Out (ws & item & labels & Work & PW & Placed & Loc & Cache & Gap0 & Rows).
destruct(fresh_layout x z hp top bs pl rows n bo arr tx log buf msg fence first address lo labels ws item kb
Out Floor (proj1 Work) Before After Rows Cache)as(NewRows & NewCache).
exists ws,item,labels;refine(conj Work(conj PW(conj _(conj Loc(conj NewCache(conj Gap0 NewRows)))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & q & _ & _ & _ & (H & _ & _ & BT & TF & FM & MF & FH & _) & _).
pose proof(heap_fold x hp q (fresh_old _ _ _ _ Out) H)as Eq;subst q.
pose proof(proj1 Work);intros a L U;apply(fresh_low _ _ _ _ Out);lia.
Qed.

Theorem scan_creation_storage_buffers h early second:
mapped h ->output_footprints s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->
pair_rule (creation_cut early second) h (fun x=>
((copy_watch s x bs tx msg fence first ev rec watch /\
Has x /\setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo ev x /\
paid_tables bs pl rows n bo arr tx log buf msg fence first x /\target_cells s x ev msg) /\
placed_frame_buffer x ev /\guest_arenas x) /\record_words s x rec).
Proof.
intros M Steps;apply(pair_from_output _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit (((W & Lx & Rest) & Bg) & Rx) H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp (heap_next hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill (cut_discard_origin early second _ _ _ _ Visit) I H Max (Room _) Mem Gl D B Key Enter Run).
destruct I as((_ & _ & q & fp & sp & (Q & _) & _ & Bound & _) & _).
pose proof(heap_fold x hp q H Q)as ->;exact Bound. }
destruct(fresh_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout
x z hp _ Out I)as(((Wz & RestZ) & BgZ) & Rz).
exact(conj(conj(conj Wz(conj(scan_fresh_creation_layout _ _ _ _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.

Section ScanCreateStoragePrefix.
Section Loss.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_creation_storage_prefix input ctxt s0 k sys d lower h pre early second r ev rec kb watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(Qz2389.creation_cut early second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
copy_clear ev rec watch ->handler_outside ev rec watch ->cellP s ev rec watch(memory s watch) ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_target bs tx msg fence first s ev ->
Live ev rec watch pre /\record_words s pre rec /\
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell
Layout Init Seed Target.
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
pose proof(scan_creation_storage_buffers s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch
(proj1(proj2(proj2 Cls))) Fr Gap Floor Before After start kb (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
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
{ intros x z D0 (Lx & T);exact(conj(scan_refund_storage start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After (refund_memory x z (proj1 D0)) Lx)(Move x z D0 T)). }
enough(Result:((copy_watch s pre bs tx msg fence first ev rec a /\Extra pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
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
+ split;[exact(scan_storage_layout_frame start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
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
D Sys Handler0 U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body)as(Lz & W & _).

apply Join;[exact Lz|exact(record_trans s x z rec Rx W)|].
destruct Lx0 as(ws & item & items & Work & PW & Placed & Loc & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof I0 as((_ & ((_ & CC) & _) & _) & _).
pose proof Lz as((_ & ((Rz & Cz) & _) & _) & _).
destruct(live_cache_unique x ws item w q (proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a
D Sys Handler0 U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Mh H Seed Target Fr Gap Cls site args x p ls rt val z
Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(scan_expand_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0) Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After (proj2 Lx) CellX Lx0). }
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
End ScanCreateStoragePrefix.

Section ScanCreateStorageSetup.
Section Setup.

Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(setup_live s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(setup_context s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(setup_linked s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(paid_tables bs pl rows n bo arr tx log buf msg fence first (F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_creation_storage_setup input ctxt s0 k sys d lower h pre second r ev rec kb tail root stack l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->
reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
state_frame h=state_frame s ->
evaluate(creation_prefix second,h)=(r,pre) ->launch_flow r ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer s ev ->guest_arenas s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->current_chain s ev rec tail ->
heap_ptr_at s hp ->w2n hp<=scratchStart ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->readable_launcher bs tx msg fence first s ->
Live ev rec (ev+n2w 112)%w pre /\record_words s pre rec /\upper_switch s pre ev rec /\
readable_launcher bs tx msg fence first pre /\
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap St
Nest Xs Chain Hp Hi LayoutTick Init Seed Old.
pose proof(proj1 Old ev (proj1 Chain))as Target.
destruct Init as(a0 & b0 & Linked).
pose proof(ex_intro _ a0(ex_intro _ b0 Linked):root_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev)as Init.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->copy_clear ev rec' watch ->
handler_outside ev rec' watch ->cellP s ev rec' watch(memory s watch) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre /\
Qz2351.record_words s pre rec' /\scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros rec' watch Gap' Cls Hand Cell.
exact(scan_creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow
Before After Buf Arena Fr Gap' (proj1 Cell) Cls Hand Cell LayoutTick Init Seed Target). }
destruct(creation_site s ev rec 112 Fr Gap (proj1 Xs) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre & Keep & LayoutPre).
pose proof LivePre as(((Pres & Stack & _ & Slot) & (Data & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _).
assert(Ok:quiet_prefix_ok s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
pose proof(setup_upper s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i [32;152;160] ->gas_cell pre msg i=gas_cell s msg i).
{ intros i [<-|I];[exact Msg|].
refine(saved_handles s pre ev msg (proj2(proj2 Linked)) (proj2(proj2 New)) _ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up)) j ltac:(cbn;lia)). }
refine(conj LivePre(conj Keep(conj Up(conj _ LayoutPre)))).
refine(readable_local s pre ev rec tail root stack bs tx msg fence first
Chain Nest (proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack) _
(regions_to_reserved _ _ _ _ _ _ _ Pres) Handles (fun i I=>Keep i ltac:(lia)) Slot (fun _=>Marks) Old).
intros q ([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
Qed.
End Setup.
End ScanCreateStorageSetup.

Section ScanCreateStorageDispatch.
Definition scan_creation_storage_case (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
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
Qz81.entry_call u(strlit "generic_create")(creation_args second)gc_body ls rt ->
reached(creation_body second)h gc_body en ->creation_outcome u en mid y r ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w pre ->
record_words s pre rec ->upper_switch s pre ev rec ->readable_launcher bs tx msg fence first pre ->Q pre ->
evaluate(gc_body,en)=(o,mid) ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
readable_sender_getter en mid ev bs tx msg fence first o ->
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem scan_creation_storage_dispatch op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->(op=240 \/op=245) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n sponge_frontier<=w2n pl ->
scan_creation_storage_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint (_ & Fields) Old
Layout Good SP Next.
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
refine(scan_launch_storage_dispatch start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto) Fetch Call _).
intros h y r LocalHit H Run Fl End.

assert(K:exists second,function_body(opcode_decl op)=creation_body second)
by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second & K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):
root_driver_memory s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):paid_tables bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(state_frame h));rewrite H;exact Ms).
pose proof(scan_creation_storage_setup s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(creation_run h y second r Mh Shape Run)as[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Path0 & Enter & At0 & Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl
Before After Buf Arena Fr Sep (proj1 X) N X Chain Hp Hi Layout Init Seed Old)as((((_ & St & _) & _) & _) & _ & _ & _ & Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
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
split;[exact(scan_storage_layout_frame start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(startup_stack_data pre y ev rec(f_equal (@memory_globals _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->
paid_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec (ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(creation_site s ev rec 112 Fr Sep (proj1 X) eq_refl)as(Slot & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qz68.offset_equal in Equal;
change(dimword 64)with 18446744073709551616 in *;lia. }
exact(proj1(scan_creation_storage_prefix s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys s lower h prior true second None ev rec kb (ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I
Before After Buf Arena Fr Sep (proj1 X) Cls Hand Cell Layout Init Seed (Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep (proj1 X) (Target0 ev E)
(log_between_packet _ _ _ (proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N)))) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(readable_sender_getter_run en mid ev msg bs tx fence first o Me Fr A B (proj1 Le ev A) ltac:(lia) Flow Sender). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End ScanCreateStorageDispatch.
End Qz26c5.

Module Qz26c6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c6 Qz2426 Qz23c5 Qz2421 Qz21c0 Qz2b5 Qz1ca Qz188a Qzde Qz51 Qz1b47 Qz18 Qze89 Qz48c Qz5 Qz1b4e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Example collision_shape:nonce_tail true=
Seq(refund_slot 184 "create_gas")(Seq refund_if_charged reject_push_tail).
Proof. reflexivity. Qed.

Local Example credit_safe:evm_free evm_quiet_fn refund_if_charged=true.
Proof. vm_compute;reflexivity. Qed.

Theorem collision_refund_path (s t:S) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(nonce_tail true,s)=(r,t) ->refund_path s t.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(refund_slot 184 "create_gas",s)=(None,u) /\
evaluate(refund_if_charged,u)=(None,v) /\evaluate(reject_push_tail,v)=(r,t)).
{ destruct Flow as[(v & ->)|(ex & ->)].
- destruct(returning_sequence (refund_slot 184 "create_gas") _ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl Rest)as(w & B & C);exists u,w;auto.
- destruct(quiet_before_throw (refund_slot 184 "create_gas") _ s t ex(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw _ _ u t ex(proj1(mapped_preserved _ _ _ _ A M)) credit_safe Rest)as(w & B & C);exists u,w;auto. }
destruct Split as(u & v & A & B & C).
pose proof(mapped_preserved _ _ _ _ A M)as Mu.
pose proof(collision_store s u ev rec Fr Gap St A)as X.
pose proof(refund_optional_step ev rec Fr Gap u v Mu (proj1(proj1 X)) B)as Y.
refine(refund_trans s u t _ (refund_trans u v t _ _)).
- refine(refund_scratch _ s u _ A _ (proj2(proj2(proj2(proj2(proj2(proj2 X))))))).
intros;rewrite(proj2(store_keeps_bindings _ _ _ _ A));reflexivity.
- refine(refund_scratch _ u v _ B _ (proj2(proj2(proj2(proj2(proj2(proj2 Y))))))).
intros k _;exact(full_globals_sound k _(preserves_key_sound k 3)(refund_if_charged)ltac:(vm_compute;reflexivity)u v None(proj1 Mu)B).
- refine(refund_stack _ v t ev rec 2 r reject_push_effect (mapped_preserved _ _ _ _ B Mu) Fr
(proj1(proj1(proj1 Y))) C _).
destruct Flow as[(val & ->)|(ex & ->)];[exact I|reflexivity].
Qed.
End Qz26c6.

Module Qz26c7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz23f4 Qz238f Qz23f5 Qz2376 Qz23c5 Qz21c0 Qze68 Qz1c1f Qz188a Qzde Qz1b4b Qz477 Qz18 Qze6a Qz54 Qz5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma insufficient_refund_path (s t:S) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->
evaluate(after_sender,s)=(r,t) -> (local_refund ev rec s t /\refund_path s t) \/creation_warming s t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(split_comparison _ _ _ M Flow Run)as[(u & last & Eq & Rej & Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal (@memaddrs 64 _) Eq:memaddrs u=memaddrs s);exact M).
pose proof(refund_equal ev rec s u Eq St)as A.
assert(Check:checked_effects(effect_function stack_effect 1)gc_rej1=true)by(vm_compute;reflexivity).
assert(Fl:launch_flow r)by(destruct Flow as[(v & ->)|(v & ->)];[exact I|reflexivity]).
pose proof(refund_phrase_step ev rec Fr Gap _ u last 1 _ Check Mu(proj1(proj1 A)) Rej Fl)as B.
split.
- exact(refund_join ev rec s u t A(refund_join ev rec u last t B
(refund_equal ev rec last t Exit(proj1(proj1 B))))).
- exact(refund_trans s u t (refund_same s u Eq) (refund_trans u last t
(refund_stack _ u last ev rec 1 _ Check Mu Fr (proj1(proj1(proj1 A))) Rej Fl) (refund_same last t Exit))).
Qed.

Lemma creation_refund_path (u en mid t post last:S) ev rec r:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->launch_flow r ->
creation_outcome u en mid t r ->state_frame mid=state_frame last ->
local_refund ev rec post last ->refund_path post last ->
executing_stack_state t ev rec /\refund_path post t.
Proof.
intros M Fr Gap Flow Out E A Path.
split;[exact(proj1(proj1(creation_refund_exit u en mid t post last ev rec r M Fr Gap Flow Out E A)))|].
refine(refund_trans post last t Path _).
destruct Out as[(ex & _ & Run & Exit)|(val & w & Run & Tail & Exit)].
- exact(refund_same last t (eq_trans Exit E)).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in *.
pose proof(refund_equal ev rec last v E(proj1(proj1 A)))as B.
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Run M).
exact(refund_trans last v t (refund_same last v E) (refund_trans v w t
(refund_stack _ v w ev rec 1 _ started_tail_checked Mv Fr (proj1(proj1(proj1 B))) Tail Flow)
(refund_same w t Exit))).
Qed.
End Qz26c7.

Module Qz26c8.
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
Import Qz4f5 Qz21bf Qz2299 Qz2243 Qz2362 Qz2685 Qz2680 Qz1f39 Qz8b7 Qz3 Qz1 Qz44f Qzde Qz23 Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz55 Qze3 Qz1828 Qzf0d Qz5 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Theorem resident_alive_band ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->Held en ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->setter_band en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work (owns & R & Own) Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(paid_data o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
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
pose proof(reached_return_time _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(proj2(optional_band input ctxt s0 k sys x y _ lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B (N.le_trans _ _ _ Time T) Work Sponge target Tk Bk eq_refl Low End (proj1 Ix)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
intros q Lo Hi;transitivity(memory y q);[exact(f_equal (fun m=>m q)(f_equal fst Data))|exact(Keep q Lo Hi)].
Qed.
End Qz26c8.

Module Qz26c9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import Qz1c5b Qz21bf Qz23fa Qz238e Qz23f4 Qz2408 Qz2406 Qz238f Qz238d Qz23f9 Qz229a Qz2407 Qz23c5 Qz21ab Qz235a Qz20f7 Qz2244 Qz2243 Qz2362 Qz2530 Qz22eb Qz2351 Qz21c0 Qz2404 Qz26c8 Qz2685 Qz269a Qz26a2 Qz2680 Qz2151 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz1899 Qz188a Qz44f Qzde Qz23 Qz1b44 Qzd52 Qz12bc Qz7 Qz18 Qzdf7 Qze67 Qz1c4d Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qz6f5 Qzf86 Qze3 Qz1828 Qzf0d Qz5 Qz1e Qz68.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanCreationSenderStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_creation_sender_storage input ctxt s0 k sys lower kb ev rec pre en x ls z val target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached Qz1e.entry_call start main sys ->reached main sys gc_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
state_frame pre=state_frame en ->Live ev rec a pre ->clear_step en x ev ->
reached gc_body en(function_body guestFn_get_account)g ->
has_word g(strlit "addr")target ->readable_key bs tx msg fence first en target ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
scan_storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
scan_storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls z val target
D Sys Site U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_ & ((Rz & Cz) & _) & _) & _).
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Frame:clear_step pre x ev).
{ destruct ClearStep as(G & Dom & Byte & Words).
unfold clear_step;rewrite(f_equal globals E:globals pre=globals en),(f_equal (@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal (@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(clear_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx & Wx).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block pre ws bs item (proj1 Cx) Placed)as(Low & End).
pose proof Layout as(w & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique pre ws item w q (proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0 (Rz rows0 Alive))))))).
apply(cache_placed_slab pre post ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(reached_return_time _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_ & _ & (Ix & _) & _) & _).
assert(High:w2n bs<=scratchStart).
{ destruct(proj1(proj1 Ix))as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi;lia. }
enough(Band:setter_band g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia) High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+ assert(KeyArg:lookup_key g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(paid_low_key g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(key_facts_of_lookup g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(get_account_band input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Run (N.le_trans _ _ _ Time T) Work Floor target Kp Kb Addr Low End (proj1(proj1 Ix))).
+ assert(Key:created_key g bs tx msg fence first target).
{ refine(created_key_keep en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(runtime_tables_heap_frame en g _ _ _ _ _ _ R (proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep))) _ _).
- intros key _;rewrite <-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia]. }
destruct(created_key_reads g bs tx msg fence first target Key (proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(resident_getter_band input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val
D M0 Sys Path U P Low End (proj1(proj1 Ix)) Work Floor Kp Kb Addr Run (N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End ScanCreationSenderStorage.

Section ScanCreationWarmStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_creation_warm_storage (start x t:S) ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word x(strlit "contract_address")ca ->
warm_relative_key x(load_table(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(warm_call,x)=(None,t) ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros a M Fr Gap Cls Before After Key Safe ((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga) Write Layout.
destruct(creation_site x ev rec 112 Fr Gap (proj1(proj2 Wa)) eq_refl)as(_ & _ & _ & _ & Cell).
unfold warm_call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:Qz81.entry_call x(strlit "warm_address")warm_args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:has_word(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[warm_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
exact(scan_storage_layout_frame start z (set_locals (locals x)z) bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl
(scan_warm_storage start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a warm_args p l sh _
M Fr Gap Cls Before After Lx Bf Ga Cell Enter Body I (ex_intro _ ca(conj Arg Safe)) Layout)).
Qed.
Definition scan_storage_warmed_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists u w final,
reached after_sender post gc_rest1 u /\state_frame u=state_frame post /\
evaluate(warm_call,u)=(None,w) /\reached after_sender post after_warm w /\
has_word w(strlit "contract_address")ca /\Live ev rec (ev+n2w 112)%w w /\
scan_storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,runtime_tables_owning w bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_warm,w)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_warm_storage (start:S) kb (post last:S) ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word post(strlit "contract_address")ca ->warm_relative_key post(load_table(memory post)ev 168)ca ->
Live ev rec (ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,runtime_tables_owning post bs tx msg fence first owns /\owns ca 24) ->
scan_storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
creation_warming post last o ->scan_storage_warmed_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm.
destruct(reach_warm s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:has_word u(strlit "contract_address")ca)by(unfold has_word in Kw;rewrite (discard_call_locals _ _ _ _ Call) in Kw;exact Kw).
assert(SafeU:warm_relative_key u(load_table(memory u)ev 168)ca).
{ change(warm_relative_key(state_frame u)(load_table(memory(state_frame u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After (f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)L)as Lu.
exact(scan_creation_warm_storage start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call
(scan_storage_layout_frame start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)).
Qed.
End Loss.
End ScanCreationWarmStorage.

Section ScanCreationAliveStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_alive_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post after_alive v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\
scan_storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(after_alive,v)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_alive_storage input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
scan_storage_warmed_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
scan_storage_alive_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & LayoutX & _ & High & (owns & R & Own) & Run & Exit).
destruct(run_alive w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(resident_alive input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order Addr Al
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj (reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block w ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q (proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:setter_band en z ws bs).
{ exact(resident_alive_band ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order Addr Al Low Top Work
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read). }
change(scan_storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0 (Rv rows0 Alive))))))).
apply(cache_placed_slab w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia) High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q (N.le_trans _ _ _ (executing_stack_floor s ev rec St) Q))).
- exists more;exact(conj(owning_state_frame z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End ScanCreationAliveStorage.

Section ScanCreationDeployStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma scan_gas_refund_path x z ev:frame_record ev ->gas_step x z ev ->refund_path x z.
Proof.
intros Fr (G & D & B & W).
refine(refund_memory x z(conj G(conj D(conj B _)))).
intros a A;apply W;intros i I;apply scratch_frame_slot_disjoint;[exact Fr|cbn in I;lia|lia].
Qed.

Definition scan_storage_deploy_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists v final,
reached after_sender post deploy_site v /\has_word v(strlit "contract_address")ca /\
Live ev rec (ev+n2w 112)%w v /\scan_storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning v bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_site,v)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_deploy_storage start kb post last ev rec ca o:
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
scan_storage_alive_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
(exists v,Live ev rec (ev+n2w 112)%w v /\scan_storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell v ev i=gas_cell post ev i) /\local_refund ev rec v last /\refund_path v last) \/
scan_storage_deploy_run start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F (v & final & At & Key & L & Lv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(gas_cut ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self (fun _ _=>eq_refl) F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(gas_positions post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:local_refund ev rec v final).
{ refine(refund_fields_step ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
split;[|exact(refund_trans v final last (scan_gas_refund_path v final ev Fr (conj G(conj D(conj B W))))(refund_same final last Exit))].
exact(refund_join ev rec v final last Back(refund_equal ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(gas_context s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(gas_positions post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(scan_refund_storage start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (scan_gas_refund_path v u ev Fr Move) Lv)as StoredU.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Rec(conj Fields(conj _ (conj Tail(eq_trans Exit End))))))))).
+ unfold has_word;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End ScanCreationDeployStorage.
End Qz26c9.

Module Qz26ca.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd65 Qz1c13 Qz21bf Qz240f Qz21ab Qz2243 Qz2417 Qz2680 Qz1f39 Qz2416 Qz2151 Qz8b7 Qz3 Qz1 Qz44f Qzde Qzd52 Qze2e Qz18 Qz5d5 Qz81 Qz8b8 Qz203d Qze3 Qze97 Qz5 Qz670 Qz1cf9 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics Parameters.
Theorem root_paid_band ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_ws_storage_root_of)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
cache_prefix o ws item kb bs pl rows n bo arr tx log builder msg fence first ->
C en ->evaluate(function_body guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
setter_band en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga) Run.
destruct Layout as(w & q & items & Work & _ & Placed & _ & Original & _).
destruct(live_cache_unique o ws item w q (proj1 Source)(proj1 Original))as(-> & ->).
pose proof(cache_slot_below_block o ws bs item (proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(reached_return_time _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(executing_scratch_ptr en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(root_window input ctxt s0 k en z lower ws hp nib sp rec ret D (reached_trans _ _ _ _ _ _ Sys Visit)
U P ltac:(lia) H Al ltac:(lia) Front Now Below Run Low Cap Sp)as(stop & Out).
intros q L T;apply(window_low _ _ _ _ _ _ Out);[exact L|lia].
Qed.

Theorem deploy_mark_band ws (s t:state 64 HostMemory.HostMemory) key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band s t ws bs.
Proof.
intros M RM Q A Run Low End.
pose (O:=fun b len=>message_table_regions bs pl rows n bo arr tx log builder fence first b len \/ (b=ws /\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
pose proof(proj2(deploy_mark_layout s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR) ws)as Keep.
intros q L H;apply Keep;split;[exact L|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz26ca.

Module Qz26cb.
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
Import Parameters.
Import SourceSemantics.
Import extra.
Import Qz2420 Qz21bf Qz2408 Qz2406 Qz238f Qz2299 Qz2414 Qz240d Qz26ca Qz21ab Qz235a Qz2421 Qz20f7 Qz2243 Qz2362 Qz22eb Qz240b Qz2685 Qz2418 Qz26c9 Qz269a Qz26a2 Qz2680 Qz241b Qz2151 Qz8b7 Qzd4 Qz3 Qz1 Qz1c1f Qz188a Qz44f Qzde Qz23 Qzd52 Qz18 Qzdf7 Qz1c4d Qz2ac Qz5d5 Qz81 Qz8b8 Qz54 Qz55 Qzbfc Qze3 Qzf0d Qz5 Qz1e Qz68.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanDeployAccountStorage.
Definition scan_deploy_checks:=match function_body guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]scan_deploy_checks.
Proof. reflexivity. Qed.

Theorem scan_deploy_account_storage input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=paid_context o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached Qz1e.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec a ->
scan_storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_key_order bs tx ->has_word en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,runtime_tables_owning st bs tx msg fence first owns /\owns target 24 in
scan_storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached (function_body guestFn_account_deployable) en scan_deploy_checks x /\has_word x(strlit "addr")target /\
Held x /\C x /\scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(scan_deploy_checks,x)=(Some(panSem.Return ret),last) /\state_frame z=state_frame last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored (owns & R & Own) Live Run.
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
D Sys (reached_trans _ _ _ _ _ _ Visit ReadSite) U P Time Sponge Before After Fr Fit Clear (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order eq_refl Al
(ex_intro _ owns(conj(owning_state_frame en e bs tx msg fence first owns eq_refl R)Own)) Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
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
End ScanDeployAccountStorage.

Section ScanDeployChecksStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_checked_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post scan_deploy_checks x /\has_word x(strlit "addr")ca /\
Live ev rec (ev+n2w 112)%w x /\scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell x ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) /\
evaluate(scan_deploy_checks,x)=(Some(panSem.Return v),exit) /\
state_frame z=state_frame exit /\reached after_sender post gc_t2 z /\
has_word z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_checks_storage input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
scan_storage_deploy_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
scan_storage_checked_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & Stored & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(run_deployable w fin o ca (path_mapped _ _ _ _ M At) Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(scan_deploy_account_storage input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Visit)) U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(scan_storage_layout_frame start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(owning_state_frame w en bs tx msg fence first owns eq_refl R)Own)) Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & StoredX & Keep & Rest & Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(gas_positions w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End ScanDeployChecksStorage.

Section ScanCollisionStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_collision_run (start:S) kb (post last:S) ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\has_word z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec (ev+n2w 112)%w z /\scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell z ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\state_frame last=state_frame final.

Theorem scan_reach_collision_storage input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->aligned 3 ca ->
scan_storage_checked_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
scan_storage_collision_run start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & Stored & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(creation_site s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(cache_slot_below_block x ws bs item (proj1 Cx) Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0 (proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec (ev+n2w 112)%w).
set(Hold:=fun u:S=>runtime_tables_owning u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\setter_band x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,state_frame b=state_frame a ->Ok a ->Ok b).
{ intros a b E (I & H & Band & Keep).
refine(conj (paid_data s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal (@memory_globals HostMemory.HostMemory)E)(f_equal (@memaddrs 64 HostMemory.HostMemory)E)(f_equal (@be 64 HostMemory.HostMemory)E)I)
(conj (owning_state_frame a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj (fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Mx) Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(address_queries m bs tx msg fence first ca (ex_intro _ owns(conj Rm Own)) Al (proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark) Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(deploy_mark_band ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj (fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q))))).
destruct(Move y a Ea Oy)as(La & Ra & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) La Read)
as(Held & Hb & Lb).
pose proof(root_paid_band ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys (reached_trans _ _ _ _ _ _ Site (reached_trans _ _ _ _ _ _ At Root)) U P Time Floor Before After Fr Gap Cls (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Cache La Read)as Bb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj (fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q)))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(gas_positions x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj (ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0 (R1 rows0 Alive))))))).
apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia) High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End ScanCollisionStorage.

Section ScanCreationNonceStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_nonce_entry (start:S) kb (post last:S) ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post (function_body guestFn_increment_nonce)en /\
has_word en(strlit "addr")addr /\readable_key bs tx msg fence first en addr /\
Live ev rec (ev+n2w 112)%w en /\scan_storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell en ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning en bs tx msg fence first owns /\owns ca 24) /\
evaluate(function_body guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
state_frame after=state_frame fin /\has_word after(strlit "contract_address")ca /\
has_word after(strlit "sender_address")addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem scan_reach_nonce_storage start kb (x z last:S) ls rt val addr ev rec ca o:
code x=guest_table ->
Qz81.entry_call x(strlit "get_account")sender_args (function_body guestFn_get_account) ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
scan_storage_collision_run s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
scan_storage_nonce_entry start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & Stored & Rec & Fields & (owns & R & Own) & Run & End).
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
pose proof(scan_refund_storage start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (scan_gas_refund_path p en ev Fr G) Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj (readable_key_regions bs tx msg fence first s en addr (proj1(proj1(proj1 Le))) Key)(conj Le(conj Storage(conj _(conj _(conj (ex_intro _ owns(conj (Hold owns R) Own))
(conj Body(conj Out(conj _(conj _(conj (reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold has_word;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold has_word;rewrite Names;exact K.
Qed.
End Loss.
End ScanCreationNonceStorage.
End Qz26cb.

Module Qz26cc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import extra.
Import Ast.
Import alignment.
Import Qz1c5b Qz21bc Qz1c13 Qz21de Qz2373 Qz2426 Qz26c6 Qz21bf Qz238f Qz23f3 Qz241f Qz2376 Qz23f8 Qz229a Qz2629 Qz2438 Qz26c7 Qz2428 Qz2617 Qz2618 Qz24c5 Qz23b0 Qz240a Qz1f38 Qz21ab Qz235a Qz2353 Qz2421 Qz2424 Qz1cfe Qz20f7 Qz2244 Qz2243 Qz2362 Qz2530 Qz2531 Qz22eb Qz182f Qz240b Qz2685 Qz252f Qz26c5 Qz26c9 Qz26cb Qz269a Qz26a2 Qz2680 Qz1f1e Qz26b4 Qz1f3a Qz2151 Qz8b7 Qzd4 Qz3 Qz1eb6 Qz1 Qz450 Qz188f Qz188a Qz1386 Qz44f Qz184e Qz1a9 Qz4a Qz2c2 Qzde Qz3d1 Qz8b1 Qz480 Qz23 Qz1aad Qzd52 Qz12bc Qz473 Qz1be1 Qz41a Qz477 Qz18 Qzdf7 Qz1374 Qz1c4d Qz2ac Qz5d5 Qz15af Qz81 Qz8b8 Qz54 Qz55 Qze3 Qzf0d Qz5 Qz1cf9 Qz12ab Qz1e Qz8f2 Qz3ca Qz159 Qz68.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanNonceReadStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_storage_nonce_read input ctxt s0 k sys lower kb ev rec (x t:S) rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=function_body guestFn_increment_nonce in
reached Qz1e.entry_call start main sys ->reached main sys nonce x ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
mapped x ->has_word x(strlit "addr")addr ->readable_key bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,runtime_tables_owning x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(function_body guestFn_modify_state_commit)u /\has_word u(strlit "addr")addr /\
readable_key bs tx msg fence first u addr /\Live ev rec a u /\scan_storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,runtime_tables_owning u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\state_frame t=state_frame last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L (owns & R & Own) Run.
destruct(creation_site s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qz68.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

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
D Sys Path U P Time Floor Before After Fr Gap Clear (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order Addr (proj1 Key) (proj2(proj2 Key)) Le Get)as(_ & Lz & High).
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
D Sys Path U P Time Floor Before After Fr Gap Clear (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Order Addr KeyArg Le Get).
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
Lev Fr Gap Floor Before After start kb (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(owning_state_frame x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:readable_key bs tx msg fence first u addr).
{ apply(readable_key_keep z u _ _ _ _ _ addr Keep).
apply(readable_key_regions bs tx msg fence first g z addr Preserve).
exact(readable_key_keep x g _ _ _ _ _ addr (preserve_reservations_frame x g _ _ _ _ _ E) Mode). }
assert(Ready:scan_storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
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
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj (ex_intro _ more(conj (Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End ScanNonceReadStorage.

Section ScanNonceCommitStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem scan_storage_nonce_commit input ctxt s0 k d kb ev rec (u t:S) v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_modify_state_commit)u ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->storage_key_order bs tx ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped u ->has_word u(strlit "addr")addr ->readable_key bs tx msg fence first u addr ->
Live ev rec (ev+n2w 112)%w u ->
evaluate(function_body guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
scan_storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q (proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(row_transfer_tables u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(initialized_dispatch_storage_key input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Kind:separated_account_commit_key tx addr \/created_key u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(transfer_early_commit u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_ & _ & _ & _ & _ & _ & Band).
assert(Step:forall w q labels,cache_placed s w bs ->
Qz1f1e.storage_cache_gap bs pl bo tx log msg fence labels q ->
Qz184e.floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->
cache_prefix s w q kb bs pl rows n bo arr tx log builder msg fence first ->
Qz184e.floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels /\
cache_prefix t w q kb bs pl rows n bo arr tx log builder msg fence first).
{ intros w q labels Pl Gap0 Rs Cs.
destruct(cache_slot_below_block s w bs q (proj1 Cs)Pl)as(Low & Top).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr labels w q kb
M0 (reached_trans _ _ _ _ _ _ Site Path) Low Top Gap0 Order High After
(conj RM(conj Index(conj Floor All))) K (Rows labels Rs)(Cache w q kb Cs) Arg Key Run). }
split;[|intros w q labels Pl G;exact(Step w q labels Pl (proj1 G))].
destruct(Step ws item L Placed Sep Seed Cx)as(Rt & Ct).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj LL(conj Ct(conj Sep Rt)))))).
apply(cache_placed_slab u t ws bs item kb pl rows n bo arr tx log builder msg fence first Cu Pu).
destruct(cache_slot_below_block s ws bs item (proj1 Cx)Placed)as(Low & Top).
intros a L1 H1;apply Band;lia.
Qed.
End Loss.
End ScanNonceCommitStorage.

Section ScanNonceStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(paid_context s bs pl rows n bo arr tx log buf address msg fence first lo).

Definition scan_storage_nonce_exit (start:S) kb (post last:S) ev rec ca o (hit:bool):Prop:=
exists u after stop addr,
Live ev rec (ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->gas_cell u ev i=gas_cell post ev i) /\
(exists owns,runtime_tables_owning after bs tx msg fence first owns /\owns ca 24) /\
indexed_transfer_tables after bs pl rows n bo arr tx log builder msg fence first /\
executing_stack_state after ev rec /\
scan_storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
switch_heap u after bs tx msg fence first /\
has_word after(strlit "contract_address")ca /\has_word after(strlit "sender_address")addr /\
readable_key bs tx msg fence first after addr /\
reached after_sender post (nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
state_frame last=state_frame stop.

Theorem scan_reach_storage_nonce_exit input ctxt s0 k sys lower kb ev rec (post last d:S) ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d after_sender post ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(block_key_address bs)+64<=w2n log ->mapped post ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
scan_storage_nonce_entry s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->
exists hit,scan_storage_nonce_exit start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(scan_storage_nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys (reached_trans _ _ _ _ _ _ Dispatch Path) U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
destruct(scan_storage_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) M0 KeyGap Order Before After Layout StoredU
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(StoredT & Step).
destruct(readable_nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D (reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At) Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
Fr Gap (path_mapped _ _ _ _ M At) A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal (@memory_globals _) E:memory_globals after=memory_globals t)as Data.
pose proof(preserve_reservations_trans u t after bs tx msg fence first Keep
(preserve_reservations_frame t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans (Hi i (proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans (Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(indexed_transfer_tables_same_data t after _ _ _ _ _ _ _ _ _ _ _ _ Data (f_equal memaddrs E)(f_equal be E) Tables)|].
split;[exact(executing_stack_data t after ev rec Data St)|].
split;[exact(scan_storage_layout_frame start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(Qz1cfe.operand_heap(state_frame t)(state_frame after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(executing_scratch_ptr s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _ (proj2(call_records_frame t after tx msg E)Marks))).
intros i I;exact(eq_trans (f_equal(fun st:S=>gas_cell st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj (readable_key_keep u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End ScanNonceStorageExit.

Section ScanCreationStorageWarm.
Definition scan_creation_open_case (start s t:S) op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
let Q:=fun x=>scan_storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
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
Q y /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->driver_stack_placed y).

Theorem scan_creation_storage_warm op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->scan_creation_open_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_creation_storage_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold scan_creation_storage_case.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs (tail & root & stack & Chain & Nest) Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit).
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(scan_creation_sender_storage s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got LP)as Fresh.
destruct(readable_post_getter s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
Fr Sep Stack Eq Live Clear Visit A (proj1 Key) Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(insufficient_refund_path _ _ ev rec o Mp Fr Sep (proj1(proj2(proj1(proj1 LivePost)))) Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(scan_refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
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
pose proof(scan_reach_alive_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(scan_reach_warm_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey (Transfer ca Safe) LivePost Flow (ex_intro _ more(conj Rp(Ext ca 24 Own))) Fresh Warm))as Alive.
destruct(scan_reach_deploy_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(scan_refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:readable_key bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold gas_cell in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:gas_cell pre pm0 32=gas_cell s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold gas_cell in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(scan_reach_checks_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(scan_reach_collision_storage s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys (reached_trans _ _ _ _ _ _ At Post) U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(scan_reach_nonce_storage s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite)) Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(scan_reach_storage_nonce_exit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site (reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(collision_refund after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(collision_refund_path after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:launch_flow r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(creation_refund_path u en mid y after stop ev rec r Me Fr Sep F Out (eq_trans Exit Final) Rf Pf)as(Sy & Back).
split;[exact(scan_refund_storage start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(created_key_allocated prior after bs tx msg fence first ca pl rows n bo arr log (BuilderKeyBuffer buf) RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->gas_cell after ev i=gas_cell entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(creation_exit_run _ _ _ _ _ _ _ Out Body (eq_trans Exit Final))
(reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA)) RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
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
End ScanCreationStorageWarm.
End Qz26cc.

Module Qz26cd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2373 Qz229a Qz2458 Qz24c5 Qz26ac Qz26ae Qz23e6 Qz26af Qz22eb Qz182f Qz2680 Qz26b7 Qz8b7 Qzd4 Qz3 Qz60f Qz1218 Qz150a Qz172e Qz44f Qz4a Qzde Qz8b1 Qz23 Qz3de Qz18 Qz186f Qz2ac Qz5d5 Qz1ec9 Qze1 Qz81 Qz11c8 Qz54 Qze3 Qz5 Qz12ab Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context (pre:S) (bs pl rows n bo arr tx log:word 64).
Context (builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>switch_heap pre x bs tx msg fence first).

Local Abbreviation Ready:=(paid_heap_at pre bs pl rows n bo arr tx log builder msg fence first).

Lemma creation_child_band ws sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_frame_start)entry ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
w2n sponge_frontier<=w2n ws ->FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws) ->
setter_band pre entry ws bs ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
gas_cell entry cm 16=panSem.Word sender ->gas_cell entry cm 32=panSem.Word recipient ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first recipient ->
Ready final /\setter_band pre final ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Front World Band Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_band pre bs pl rows n bo arr tx log builder msg fence first ws entry final child cr out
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
assert(Initial:setter_band pre p ws bs)by(intros q L H;rewrite(f_equal memory E:memory p=memory entry);exact(Band q L H)).
pose proof(transfer_switch_band ws sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Floor Top Work Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as KeepBand.
refine(paid_prologue_band pre bs pl rows n bo arr tx log builder msg fence first ws input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow Cut _
(paid_dispatch_band pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child ws D Visit Act Fr Low Front ltac:(rewrite G;exact World))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1218.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:{ intros q L H;rewrite(KeepBand site s args b ls rt Reach Here Enter outcome t Call Good q L H);exact(Initial q L H). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz26cd.

Module Qz26ce.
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
Import Qz2373 Qz229a Qz2458 Qz2617 Qz2618 Qz24c5 Qz26c0 Qz26bd Qz23e6 Qz26bc Qz22eb Qz182f Qz1f39 Qz26be Qz8b7 Qzd4 Qz3 Qz60f Qz1218 Qz150a Qz172e Qz44f Qz4a Qzde Qz8b1 Qz23 Qzd52 Qz3de Qz18 Qz186f Qz2ac Qz5d5 Qz1ec9 Qze1 Qz81 Qz54 Qze3 Qz5 Qz12ab Qz1e.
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

Lemma creation_child_layout sys input ctxt s0 k lower (entry final:S) child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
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
Step final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
refine(paid_start_layout origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry final child cr out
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
pose proof(transfer_switch_layout origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Sys (reached_trans _ _ _ _ _ _ Main Pro) Layout Initial Body Cut Act Fr (eq_trans(Cells _ _)Ptr) (proj1 Seed) ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (readable_key_keep entry p _ _ _ _ _ sender (preserve_reservations_frame entry p _ _ _ _ _ E) A) (or_intror Key))as KeepLayout.
refine(proj2(paid_prologue_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first Before After input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia) _ _ (conj Seed Initial) Body Flow Cut _
(paid_dispatch_layout pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Layout Before After))).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_ & _ & Keep).
refine(Keep w ltac:(lia) _).
intros u y rv Seen Exit.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=function_body guestFn_move_ether)by(rewrite(Qz1218.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(returning_prologue_witness_separate input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut (reached_subrun_clock _ _ _ _ _ _ _ _ Read Body Exit)) Visit Read ltac:(lia) _ Exit).
rewrite G;destruct Order as(fp & sp & Fp & Sp & Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt & (Rt & Kt & Lt) & _).
destruct Seed as(_ & Rp & Kp & _).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qz26ce.

Module Qz26cf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz229a Qz2438 Qz243d Qz242a Qz243b Qz2421 Qz182f Qzd4 Qz2c5 Qz3 Qz1 Qz188a Qzde Qze50 Qz18 Qz2ac Qz81 Qz54 Qze3 Qz1828 Qz5 Qz1c7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_open_storage (a stop t:S) ev rec ca sender bs tx msg fence first o r:
mapped a ->creation_exit t r stop o ->evaluate(nonce_tail false,a)=(o,stop) ->
create_flow o ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
has_word a(strlit "sender_address")sender ->has_word a(strlit "contract_address")ca ->
created_key a bs tx msg fence first ca ->
exists sp fp m en fin child,
state_frame t=state_frame fin /\
((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/
exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child) /\
reached(nonce_tail false)a (function_body guestFn_start_child)en /\
create_flow child /\evaluate(function_body guestFn_start_child,en)=(child,fin) /\
has_word en(strlit "cm")m /\has_word en(strlit "kind")(n2w 2) /\
has_word en(strlit "contract_address")ca /\has_word en(strlit "child_mark")sp /\
has_word en(strlit "child_mem_mark")fp /\has_word en(strlit "out_start")(n2w 0) /\
has_word en(strlit "out_size")(n2w 0) /\scalar_locals en resume_args /\
scratchStart<=w2n fp /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\w2n sp<=w2n ev /\
globals en=globals a |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell en m 16=panSem.Word sender /\gas_cell en m 32=panSem.Word ca /\
gas_cell en m 152=gas_cell a ev 168 /\gas_cell en m 160=gas_cell a ev 176 /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory en q=memory a q) /\
created_key en bs tx msg fence first ca /\
FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros Ma Return Run Flow Fr Gap Stack Sender Ca New.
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
pose proof(path_mapped _ _ _ _ Ma Next)as Msite.
destruct(creation_kind site last m sp fp ca o (proj1 Msite) Cm Ms Fs Cs Flow Tail)
as(en & fin & child & Into & Frame & Msg & Kind & Mark0 & Mem0 & Start & Size & Contract & Scalar & Call & Back & Result).
exists sp,fp,m,en,fin,child.
destruct(Return fin child (eq_trans End(eq_trans Exit Back)) Result)as(Final & Outcome).
refine(conj Final(conj Outcome(conj (reached_trans _ _ _ _ _ _ Next Into)(conj _ _)))).
{ destruct Result as[(_ & V)|(ex & -> & ->)];[now left|right;now exists ex]. }
refine(conj Call(conj Msg(conj Kind(conj Contract(conj Mark0(conj Mem0(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
unfold gas_cell;rewrite (f_equal memory Frame:memory en=memory site),(f_equal globals Frame:globals en=globals site).
refine(conj Gl(conj From(conj To(conj A(conj B(conj Outside(conj _(conj Sp Fp)))))))).
refine(created_key_keep site en bs tx msg fence first ca (preserve_reservations_frame site en _ _ _ _ _ Frame) _).
refine(created_key_keep a site bs tx msg fence first ca _ New).
intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Qz26cf.

Module Qz26d0.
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
Import Qz1f0d Qz1c13 Qz229a Qz2434 Qz265c Qz262a Qz23b0 Qz2424 Qz220e Qz182f Qz2685 Qz2680 Qz1c32 Qz1f1e Qz26b4 Qz8b7 Qz3 Qz1 Qz44f Qz184e Qz1a9 Qz23 Qz12a0 Qz1aad Qzd52 Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz8b8 Qz11c8 Qz54 Qz55 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz159.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(function_body guestFn_increment_nonce).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).

Theorem creation_nonce_band input ctxt initial k sys d (s t:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->reached frame_dispatch_call d nonce s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
mapped s ->Tables s ->has_word s(strlit "addr")ca ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->
setter_band s t ws bs.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(reached_return_time _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(function_body guestFn_get_account)g ->
state_frame g=state_frame s ->has_word g(strlit "addr")ca ->
evaluate(function_body guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\preserves_reservations s z bs tx msg fence first /\Rows z /\Cache z).
{ intros g z val At E Arg Get.
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(preserve_reservations_frame s g bs tx msg fence first E)as Pass.
pose proof(created_key_keep s g _ _ _ _ _ _ Pass Key)as K.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(creation_account input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Root U P Tg Arg K Floor Get ltac:(lia))as(New & Keep & Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(creation_account_layout input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys (reached_trans _ _ _ _ _ _ Sub At) U P Clock Floor Before After Work Arg (proj1(proj2 Tg)) K
(rows_frame_step s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs)
(cache_frame_eq s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs) Get). }
unshelve epose proof(nonce_to_commit_full s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Own & Rz & Cz).
pose proof(indexed_table_heap_frame z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:preserves_reservations s u bs tx msg fence first)by
(intros X H;exact(proj1(relocation_heap z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
Fresh Floor (proj1 Work) Before After Rz Cz)as(Ru & Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(initialized_dispatch_storage_key input ctxt initial k d _ u D Sd (reached_trans _ _ _ _ _ _ Path At))as(base & BG & K).
pose proof(proj1 New)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _).
rewrite B in BG;injection BG as <-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof Ru as(prior & (rn & _ & _ & (ptr & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof New as(R & Index & Ord1 & All).
destruct(transfer_early_commit u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At) R Index Ord1 All Order K Before After J Cap A
(or_intror(created_key_keep s u _ _ _ _ _ _ Pass Key)) Body)as(_ & _ & _ & _ & _ & _ & Early).
pose proof(indexed_transfer_tables_same_data s g bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(created_key_keep s g _ _ _ _ _ _ (preserve_reservations_frame s g _ _ _ _ _ E) Key)as Kg.
destruct(created_key_reads g bs tx msg fence first ca Kg (proj1(proj2 Tg)))as(Tk & Bk).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
pose proof(resident_getter_band input ctxt initial k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first ca val
D M0 Sys (reached_trans _ _ _ _ _ _ Sub Visit) U P Base Span (proj1 Tg) Work Floor Tk Bk Arg Get ltac:(lia))as Band.
destruct Live as(p & _ & _ & _ & Hp & _ & _ & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold heap_ptr_at in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as <-.
intros a Low Top.
rewrite (f_equal memory End:memory t=memory last),Early by lia.
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia) ltac:(lia)).
rewrite(Band a Low Top),(f_equal memory E:memory g=memory s);reflexivity.
Qed.
End Qz26d0.

Module Qz26d1.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qz8c3 Qz1c6 Qz229a Qz182f Qz242f Qzd4 Qz3 Qz1 Qz18 Qz54 Qz55 Qz670 Qz12ab Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz8f.
Open Scope N_scope.

Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=mark_read_call 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem resident_mark_early {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first addr ret:
let R:=fun st=>indexed_transfer_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->has_word s(strlit "addr")addr ->
created_key s bs tx msg fence first addr ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(returning_sequence created_mark marked_return s t ret eq_refl Run)as(mid & Mark & Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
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
pose proof(indexed_transfer_tables_same_data s en bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)Ready)as LiveE.
pose proof(truncate_row_data s en hp row (f_equal(@memory 64 F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(created_key_row en bs tx msg fence first addr created_row hp row
(created_key_keep s en bs tx msg fence first addr (preserve_reservations_frame s en _ _ _ _ _ Entry) Safe)
Member eq_refl Ce Pe (proj1 RowE))as Query.
destruct(resident_nonread_set en fin bs pl rows n bo arr tx log builder msg fence first
hp created_row row addr (n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi
Query Me T K V Body)as(Last & Frame).
intros a Low High.
change(memory(state_frame mid)a=memory(state_frame s)a).
rewrite Exit,<-Entry.
refine(Frame (n2w 88)(w2n bs+80-88)a _ _).
- left;left;right;right;right;right;right;split;reflexivity.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz26d1.

Module Qz26d2.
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
Import Qz1f0d Qz1c13 Qz26d0 Qz229a Qz2629 Qz265b Qz2437 Qz26d1 Qz265d Qz2447 Qz2534 Qz2449 Qz2680 Qz1c32 Qz1f1e Qz1f39 Qz26b2 Qz8b7 Qz3 Qz44f Qz184e Qz1a9 Qz23 Qz1aad Qzd52 Qz18 Qzdf7 Qz2ac Qz5d5 Qz81 Qz11c8 Qz54 Qze3 Qz5 Qz12ab Qz1e Qz8f2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem trace_storage_layout input ctxt initial k sys d (s z:S) ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>indexed_transfer_tables u bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>floored_rows x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in
let Cache:=fun x:S=>cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)s ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Tables s ->created_key s bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->witness_cache_after_workspaces boot ws ->
88<=w2n ws ->w2n ws+40<=w2n bs ->storage_cache_gap bs pl bo tx log msg fence L item ->
Rows s ->Cache s ->creation_trace s ca z ->
Rows z /\Cache z /\setter_band s z ws bs.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs
(a & b & c & v & e & f & A & (Del & _ & ret & Done) & B & (Mark & Arg & rv & Mk) & E & (Inc & Addr & ri & Run) & F).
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
destruct(creation_nonce_layout input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock (path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De)) Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as(Rf & Cf).
destruct(Frame f z F Rf Cf)as(Rz & Cz).
refine(conj Rz(conj Cz _)).
pose proof Ra as(prior & (rn & _ & _ & (ptr & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & Cap & _).
pose proof Ta as(R & Index & Ord & All).
destruct(returning_indexed_storage_clear_with_early a b bs pl rows n bo arr tx log builder msg fence first ret
Ma R Index Ord All Order K Before After J Cap Done)as(_ & _ & _ & _ & _ & Clear).
pose proof(resident_mark_early c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as Marked.
pose proof(creation_nonce_band input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri
D Sys Dispatch De U P Clock (path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De)) Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as Nonce.
intros q Low Top.
rewrite(f_equal memory F:memory z=memory f),(Nonce q Low Top),(f_equal memory E:memory e=memory v).
rewrite(Marked q ltac:(lia) Top),(f_equal memory B:memory c=memory b),(Clear q ltac:(lia)),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
End Qz26d2.

Module Qz26d3.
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
Import Qz1f0d Qz1f0c Qz1c13 Qz2373 Qz229a Qz26cd Qz26ce Qz242d Qz2450 Qz245d Qz2451 Qz2452 Qz26cf Qz244f Qz243f Qz2447 Qz26d2 Qz2663 Qz2617 Qz2618 Qz24c5 Qz1f38 Qz21ab Qz21ad Qz2353 Qz20f7 Qz26ba Qz2534 Qz22eb Qz182f Qz269a Qz26cc Qz2680 Qz1c32 Qz1f1e Qz21a8 Qz26b9 Qz2151 Qz8b7 Qzd4 Qz2c5 Qz3 Qz17c Qz1 Qz188a Qz44f Qz184e Qz1a9 Qz4a Qz2c2 Qzde Qze50 Qz3d1 Qz1c23 Qzd52 Qz18 Qzdf7 Qz1374 Qzdbc Qz2ac Qz5d5 Qz15af Qzf5e Qz81 Qz8b8 Qz54 Qz55 Qze3 Qz1828 Qz5 Qz1cf9 Qz12ab Qz1e Qz8f2 Qz159 Qz1c7 Qz63.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section ScanCreationGuardStorage.
Theorem scan_guard_storage input ctxt initial k sys d (s a en z t:S) ca lower kb m (fp:word 64) root site
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call d ->
reached frame_dispatch_call d(function_body guestFn_start_child)en ->
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->
scan_storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
state_frame d=state_frame s ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first ca ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->
reached root a site en ->globals en=globals a |+ (strlit "scratch_ptr",ValWord m) ->
scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->
creation_trace en ca z ->state_frame t=state_frame z ->
scan_storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->
scan_storage_layout boot t bs pl rows n bo arr tx log buf address msg fence first lo kb /\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After
Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,cache_placed a ws bs ->
storage_cache_gap bs pl bo tx log msg fence L item ->
floored_rows a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->
cache_prefix a ws item kb bs pl rows n bo arr tx log builder msg fence first ->
floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\cache_placed t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w & q & _ & Work & _ & _ & _ & C & _).
destruct(live_cache_unique a ws item w q (proj1 Ca)(proj1 C))as(-> & ->).
destruct(cache_slot_below_block a ws bs item(proj1 Ca)Placed)as(Base & Span).
pose proof(reached_domain _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(trace_storage_layout input ctxt initial k sys d en z ca lower ws item kb L
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock
(storage_layout_frame boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))
Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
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
- destruct Result as(Rz & Cz & Band).
refine(conj(rows_frame_step z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz)
(conj(cache_frame_eq z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
apply(cache_placed_slab a t ws bs item kb pl rows n bo arr tx log builder msg fence first Ca Placed).
pose proof Ca as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q Bottom Top;rewrite(f_equal memory End:memory t=memory z),(Band q ltac:(lia) Top);apply Outside;lia. }
split.
- destruct Stored as(ws & item & L & Work & PW & Placed & LL & C & Gap & Rows).
destruct(Move ws item L Placed Gap Rows C)as(Rt & Ct & Pt).
exists ws,item,L;exact(conj Work(conj PW(conj Pt(conj LL(conj Ct(conj Gap Rt)))))).
- intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra & Ca).
pose proof Stored as(w & q & _ & _ & _ & Pa & _ & C & _).
destruct(live_cache_unique a ws item w q (proj1 Ca)(proj1 C))as(-> & ->).
destruct(Move ws item L Pa (proj1 Gap) Ra Ca)as(Rt & Ct & _);exact(conj Rt Ct).
Qed.
End ScanCreationGuardStorage.

Section ScanCreationGuardDispatch.
Definition scan_creation_launch_case (start s:S) bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=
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
scan_storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\
destruct_layout_step s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_storage_layout start last bs pl rows n bo arr tx log buf address msg fence first lo kb.

Theorem scan_creation_open_guard op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(block_key_address bs)+64<=w2n log ->scan_creation_launch_case start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
scan_creation_open_case start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold scan_creation_open_case.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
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
D Entry Reach U P (N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site)) Floor (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
Order Before After Me Te Kc Gm Trace)as(Tz & Kz & Keys & Pass & Keep).
destruct(scan_guard_storage input ctxt s0 k sys s s a en z z ca lower kb m fp _ _
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After
NextA Gl Low (fun q I=>Outside q(or_introl I)) Trace eq_refl Stored Step)as(Sz & Dz).
destruct(executing_scratch_ptr a ev rec Stack)as(ptr & Ptr & _ & Top).
rewrite Sp in Ptr;injection Ptr as <-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(guarded_creation_stack a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia) Hi Stack)as Ready.
destruct(creation_depth en z last m child (proj1(path_mapped _ _ _ _ Me Guard)) Loc Cm FlowA Rest)
as[(fault & Fail & Same)|(v & depth & Done & _ & _ & Open & Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(scan_storage_layout_frame start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(executing_stack_data z y ev rec (f_equal (@memory_globals _) E) Ready))))). }
split;[|intros;destruct Result as[(rv & w & Value & Ret)|(ex0 & Err & Same)];congruence].
refine(scan_storage_layout_frame start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (eq_trans Back Exit) _).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach (reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev & Cur & (empty & Em) & _) & _).
assert(Names:forall key val,List.In key resume_args ->has_word en key val ->has_word z key val).
{ intros key val I Hv;unfold has_word;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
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
End ScanCreationGuardDispatch.

Section ScanCreationLaunchStorage.
Local Transparent guest_table guestAst evaluate.
Lemma scan_creation_open_global_check:forallb(fun k=>forallb(Qz17c.entry_ok k opening_calls)(functions guestAst) &&
Qz17c.keeps_key k opening_calls (function_body guestFn_frame_open))storage_globals=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst guest_table.
Theorem scan_creation_launch_storage input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz1e.entry_call boot lower ->saved_pair_words Qz1e.entry_call boot lower ->
reached Qz1e.entry_call boot main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=w2n pl ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
scan_storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
driver_stack_placed s ->scan_creation_launch_case boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good (parent & pr & _ & _ & _ & E0 & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(reached_return_time _ _ _ _ Dispatch))as Time.
unfold scan_creation_launch_case.
intros a z last ev rec ca sender sp m v (Reach & Eval & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
_ & _ & _ & _ & _ & _ & Stored & Prior).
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
pose proof(proj1(forallb_forall _ _)scan_creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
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
pose proof(creation_child_layout z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Before After Front (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Initial Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl & _ & Bl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Df & _ & Bf & _).
assert(Last:destruct_layout_step s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(reached_domain _ _ _ _ At);exact(reached_domain _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb (scan_layout_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) Good E0)
as(w & q & list0 & P0 & G0 & F0 & C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid & CacheMid).
destruct Stored as(ws & item & L & Work & PW & Placed & Loc & Prefix & _).
destruct(live_cache_unique z ws item w q (proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(cache_placed_slab z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(cache_slot_below_block z ws bs item(proj1 Prefix)Placed)as(Bot & Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[storage_globals List.In];auto 8).
destruct Prefix as((_ & _ & _ & _ & _ & N0 & _) & _);exact N0. }
assert(Band0:setter_band z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1 & old1 & fresh1 & warm1 & _ & _ & Lim1 & BT & TF & FM & MF & FH & _).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys (reached_trans _ _ _ _ _ _ Dispatch At) Bot Top Work (proj1 Work) Name Band0 Call TimeE Low
Act C Fc Bottom Gap Link Order Fresh (conj Te Sw) Journal Sent To SenderEntry Ke)as(_ & Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End ScanCreationLaunchStorage.
End Qz26d3.

Module Qz26d4.
Import Qz184b Qz15af Qz21ae Qz2696 Qz2698 Qz269a Qz26a8 Qz26c3 Qz26c5 Qz26cc Qz26d3 Qz20fa Qz181f Qz181e Qz2515 Qz21ad Qz20f8 Qz20b0 Qz21a8 Qz1b0 Qz1a9 Qz1b4 Qz8b1 Qz1736.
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
Import Qz266b Qz2512 Qz21ae Qz21ad Qz2092 Qz2060 Qz205f Qz182c Qz2515 Qz22de Qz25a8 Qz266f Qz2692 Qz2694 Qz2695 Qz1f39 Qz21a8 Qz266e Qz8b7 Qz3 Qz450 Qz138d Qz325 Qz44f Qz1b9 Qz1b3 Qz1b4 Qz189a Qzd52 Qz133e Qzf46 Qzf Qz18 Qz1da Qzdf7 Qz2e5 Qz2ac Qz5d5 Qz10 Qz81 Qze3 Qz5 Qzd2a Qz1e Qzc Qz8f2 Qz1631 Qz63.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context (start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>log_packet_head x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(packet_boundary bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qz325.finish_body).

Local Abbreviation Valid:=(fun x:S=>Layout x /\G x /\Good x /\Boundary x /\
readable_launcher bs tx msg fence first x /\guest_arenas x /\metered_head x /\FLOOKUP(globals x)evm_key_name=Some(ValWord kb)).

Lemma scan_packet_step input ctxt s0 k sys lower (x y:S):
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(block_key_address bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached Qz1e.entry_call start driver head ->mapped head ->mapped start ->digit_workspace_before start pl ->w2n pl+64<=w2n bs ->w2n sponge_frontier<=w2n pl ->w2n kb+128<=w2n pl ->
input_nibble_order start pl ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
storage_key_order bs tx ->lo<=w2n stop ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n tx+72<=w2n address ->
Qzf46.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Valid x ->Layout y ->Boundary y ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<clock x ->earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->
past_meter head lower ->G y ->packet_clear x packet ->~cache_step x y pl bs msg ->packet_clear y packet.
Proof.
intros main Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo Lt Past Credit Gy Clear NoCache.
destruct(scan_launch_only start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
input ctxt s0 k sys lower x y Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo NoCache)
as(pc & op & b & Pc & Fetch & Price & Kind & Site & LogDispatchBody & End).
set(a:=frame_call_state(before_selection(dec_clock x))pc)in *.
destruct Vx as(Lx & Gx & GoodX & (_ & _ & Joint) & ReadX & _).
assert(AtHead:layout_funding start head a lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists lower,x;exact(conj(N.le_refl _)(conj Pr(conj On(conj Lt(conj eq_refl(conj Past Credit)))))). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a eq_refl Gx)as Ga.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y b (eq_sym End) Gy)as Gb.
pose proof(scan_storage_layout_frame start x a bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog eq_refl
(scan_layout_intro start x bs pl rows n bo arr tx log buf address msg fence first packet kb Lx Clear))as Ca.
pose proof(log_head_frame bs pl rows n bo arr tx log buf address msg fence first lo x a eq_refl GoodX)as GoodA.
pose proof(readable_same bs tx msg fence first x a eq_refl ReadX)as ReadA.
pose proof(joint_frame bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (dec_clock x) a eq_refl Joint)as JointA.
assert(Placed:driver_stack_placed a).
{ destruct JointA as(_ & (ev & rec & _ & _ & Fr & L & Gap & St & _) & _).
exists ev,rec;exact(conj Fr(conj L(conj Gap St))). }
destruct(frame_loop_enter x On)as(w & Enter & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(reached_trans _ _ _ _ _ _ Inside Site)as LogDispatchSite.
apply(scan_layout_clear start y bs pl rows n bo arr tx log buf address msg fence first packet kb).
apply(scan_storage_layout_frame start b y bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog End).
assert(Sponge:w2n sponge_frontier<=w2n bs)by lia.
subst start.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB & _ & _ & _ & HpB & AlB & LimB & _).
exact(scan_quiet_storage_closed (w2n op) input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
Path LogDispatchSite
Time AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca SP (ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(scan_paid_storage_closed (w2n op) input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
Path LogDispatchSite
Time AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(scan_creation_storage_dispatch (w2n op) input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart (Qz450.declaration_base guestAst _ s0 D) U P Root
Path LogDispatchSite
Time AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA (proj1(proj2 Ga)) ReadA Ca GoodA SP _).
refine(scan_creation_storage_warm (w2n op) input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart U P Root (reached_trans _ _ _ _ _ _ Path LogDispatchSite)
Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(scan_creation_open_guard (w2n op) input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D Mstart U P Root (reached_trans _ _ _ _ _ _ Path LogDispatchSite)
Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(scan_creation_launch_storage input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
D U P Root (reached_trans _ _ _ _ _ _ Path LogDispatchSite)
Time Sponge SP B80 AfterLog Ca GoodA Placed). }
lia.
Qed.
End Cleanup.
End Qz26d4.

Module Qz26d5.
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
Import Qz20d6 Qz1f38 Qzc3f Qz3 Qz17c Qz8f4 Qz1 Qz318 Qz11cc Qz31b Qzc4a Qz11cd Qz44a Qz5d5 Qz362 Qz8eb Qze1 Qz81 Qz11c8 Qze2f Qz11c9 Qzc53 Qz5 Qzc08 Qz1e Qz8f3 Qz8f5 Qz159 Qz173 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.


Theorem constructor_cache_placement input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists out hp ws bs item,reached Qz1e.entry_call start constructor_tail out /\
reached constructor_tail out (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at out hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache out hp ws item /\sponge_block_table out hp /\
cache_placed out ws bs /\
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
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Lookup)as -> end.
pose proof(excluded_reach _ _ (proj1 header_excludes_system) payload_header_body
(set_locals ls(dec_clock h)) (function_body guestFn_process_unchecked_system_transaction)
sys C (proj2 header_excludes_system) Tail)as No;discriminate No.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;
destruct E as(vs & Args & Lookup & _) end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_ && _)%bool in Lookup;
[injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(payload_header_body,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>
set(en:=entry)in *;set(ret:=rv)in *;set(last:=fin)in *;rename Run into Main
end.
assert(At:reached Qz1e.entry_call start payload_header_body en)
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
* split.
{ destruct(header_cache_placement input ctxt s0 k h D Site ws bs (proj1 Cache) Bs)as(l & r & Min & Placed).
exists l,r;split;[exact Min|].
pose proof Cache as(_ & (_ & Slot) & _ & Gap & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Space.
apply(cache_bounded_frame h out ws bs l r (table_address item) Placed Slot Gap).
intros a LowA HighA;exact(Keep a ltac:(lia) ltac:(lia)). }
exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_ & _ & _ & Record & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain & _ & Endian & _).
change(registered_witness_layout start last ws lo hi).
exact(registered_witness_layout_frame start en last ws lo hi Registry Domain Endian
(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End Qz26d5.

Module Qz26d6.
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
Import Qzc09 Qzc75 Qz1c6 Qz26d5 Qz20d6 Qz1f38 Qzc3f Qz3 Qz17c Qz8f4 Qz450 Qz318 Qze50 Qz23 Qz6ad Qz11cd Qz11ce Qz44a Qz18 Qz2ac Qz5d5 Qz8eb Qze1 Qz81 Qz11c8 Qze2f Qz5 Qzc08 Qz1e Qz8f3 Qz889 Qzc80 Qzc7f Qz159 Qzc72 Qz63 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.


Lemma placed_cache_frame {F}(s t:state 64 F)hp ws bs item:
witness_storage_cache s hp ws item ->cache_placed s ws bs ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
cache_placed t ws bs.
Proof.
intros(_ & (_ & Slot) & _ & Gap & Ready)(lo & hi & Min & Placed) Keep.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Placed Slot Gap).
pose proof(proj2(instance_span s hp item (table_address item)88 Ready (or_introl(conj eq_refl eq_refl))))as Space.
intros a L U;apply Keep;lia.
Qed.
Local Example constructor_hash_shape :
Qz8f4.constructor_tail=Seq Skip block_hash_allocation.
Proof. vm_compute;reflexivity. Qed.

Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):
reached Qz8f4.constructor_tail s (function_body guestFn_process_unchecked_system_transaction)sys ->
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


Theorem placed_cache_at_versioned input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists t hp ws bs item,reached Qz1e.entry_call start vvh_site t /\
reached vvh_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache t hp ws item /\sponge_block_table t hp /\
cache_placed t ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(constructor_cache_placement input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(out & hp & ws & bs & item & Ctor & Desc & H & Max & Bs & Older & Workspace & Cache & Read & Placed & lo & hi & SourceLow & Forest & Registry).
assert(At:reached Qz1e.entry_call start block_hash_allocation out).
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
+ split.
{ apply(placed_cache_frame out t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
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

Theorem placed_cache_at_validation input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists t hp ws bs item,reached Qz1e.entry_call start validation_site t /\
reached validation_site t (function_body guestFn_process_unchecked_system_transaction)sys /\
guest_arenas t /\heap_ptr_at t hp /\w2n hp<=w2n heap_limit /\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\witness_storage_cache t hp ws item /\sponge_block_table t hp /\
cache_placed t ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(placed_cache_at_versioned input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b & hp & ws & bs & item & Vvh & End & Ab & H & Max & Bs & Older & Workspace & Cache & Read & Placed & lo & hi & SourceLow & Forest & Registry).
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
+ split.
{ apply(placed_cache_frame b t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
* refine(block_witness_forest_frame b t ws bs hp lo hi Forest H
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(registered_witness_layout_frame start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End Qz26d6.

Module Qz26d7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1c6 Qz1f38 Qz26d6 Qzc3f Qz3 Qz450 Qz318 Qz23 Qzc88 Qz11cd Qz44a Qz625 Qz18 Qz2ac Qz5d5 Qz11c7 Qz81 Qz11c8 Qze2f Qz5 Qzc08 Qz1e Qz8f3 Qz890 Qz8f5 Qz159 Qz173 Qz1404 Qzcaa Qz8f Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example validation_digit_observer:
digit_observer_checked(before_call "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.

Local Example validation_digit_mark:before_call "validate_header" validation_site=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_environment input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists out hp ws bs item,reached Qz1e.entry_call start environment_setup out /\
reached environment_setup out (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at out hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache out hp ws item /\ sponge_block_table out hp /\
cache_placed out ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest out ws bs lo hi /\registered_witness_layout start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(placed_cache_at_validation input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & (h & fp & sp & P & O) & H & Max & Bs & Older & Workspace & Cache & Tab & Placed & lo & hi & SourceLow & Forest & Registry).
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
assert(At:reached Qz1e.entry_call start header_body en).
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

pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry)) digits DigitOrigin)as DigitsHi.
split.
{ apply(placed_cache_frame s mid _ ws bs item Cache Placed).
intros a L U;apply Keep;lia. }
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
change(registered_witness_layout start mid ws lo hi).
refine(registered_witness_layout_frame start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End Qz26d7.

Module Qz26d8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1c6 Qz1f38 Qz26d7 Qz26d6 Qz2e9 Qz1c2 Qzc3f Qz3 Qz17c Qz4ff Qz450 Qzcac Qzc60 Qz318 Qze50 Qz334 Qzfc Qz23 Qz31b Qz11cd Qz11ce Qz44a Qz4fa Qz4f9 Qz18 Qz2ac Qz5d5 Qz8eb Qze1 Qz81 Qz11c8 Qz3ab Qze2f Qze3 Qz5 Qzc08 Qz1e Qz8f3 Qz889 Qz8f5 Qz159 Qz173 Qzc63 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example environment_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init (before_mark(before_call "execute_block")environment_setup)=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_execute_suffix input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists t hp ws bs item,reached Qz1e.entry_call start execute_suffix t /\
reached execute_suffix t (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at t hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache t hp ws item /\ sponge_block_table t hp /\
cache_placed t ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest t ws bs lo hi /\registered_witness_layout start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(placed_cache_at_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & Placed & lo & hi & SourceLow & Forest & Registry).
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
+ split;[exact(placed_cache_frame s t h ws bs item Cache Placed (fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
* exact(block_witness_forest_frame s t ws bs h lo hi Forest (proj1 P)
(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep (fun a _ Low=>Keep a Low)).
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s t ws lo hi Registry Dom Byte
(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.

Theorem placed_cache_at_execute_body input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists en hp ws bs item,reached Qz1e.entry_call start block_body en /\
reached block_body en (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at en hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache en hp ws item /\ sponge_block_table en hp /\
cache_placed en ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest en ws bs lo hi /\registered_witness_layout start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(placed_cache_at_execute_suffix input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & item & Visit & Next & Facts).
assert(Cs:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ Cs _ _ Visit)as C.
change(reached(Seq exec_call exec_tail)s (function_body guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(p & en & Call & Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(excluded_reach _ _ (proj1 header_excludes_system) exec_tail _ _ sys
(child_code _ _ _ _ C Edge) eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qz26d8.

Module Qz26d9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz26d8 Qz1f38 Qz26d6 Qzcb0 Qz1c3 Qzcaf Qzcb2 Qz1c2 Qzc3f Qz3 Qz17c Qz450 Qz318 Qze50 Qz23 Qz31b Qz11cd Qz11ce Qz44a Qz4f9 Qz18 Qzd44 Qz2ac Qz5d5 Qz5f7 Qz81 Qz11c8 Qz3ab Qze2f Qze3 Qz5 Qzc08 Qz1e Qz8f3 Qz889 Qz8f5 Qz159 Qzd43 Qz63 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example execute_block_keeps_witness_pointer:
keeps_key(strlit "ws")outside_state_init block_body=true.
Proof. vm_compute;reflexivity. Qed.


Theorem placed_cache_at_builder input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists b hp ws bs bo item,reached Qz1e.entry_call start bal_initialization_site b /\
reached bal_initialization_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache b hp ws item /\ block_output_layout b bo bo /\
cache_placed b ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest b ws bs lo hi /\registered_witness_layout start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(declaration_base _ _ _ D)as Base.
destruct(placed_cache_at_execute_body input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(en & hp & ws & bs & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Tab & Placed & lo & hi & SourceLow & Forest & Registry).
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
split;[exact(placed_cache_frame s b bo ws bs item Cache Placed (fun a _ Low=>Keep a Low))|].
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
End Qz26d9.

Module Qz26da.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz26d9 Qz1f38 Qz26d6 Qzcb8 Qzcb0 Qzcaf Qzc3f Qz3 Qz17c Qz450 Qz318 Qz23 Qz31b Qz11cd Qz11ce Qz44a Qzcb7 Qz4f9 Qz18 Qz2ac Qz5d5 Qz81 Qz11c8 Qz3ab Qze2f Qzd46 Qze3 Qz5 Qzc08 Qz1e Qz889 Qz8f5 Qz159 Qz4f Qzc0d.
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


Theorem placed_cache_at_beacon input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists b hp ws bs bo item,reached Qz1e.entry_call start beacon_call_site b /\
reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\
heap_ptr_at b hp /\ w2n hp<=w2n heap_limit /\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
witness_cache_after_workspaces start ws /\ witness_storage_cache b hp ws item /\ block_output_layout b bo bo /\
installed_builder_regions b (w2n bo+88) /\
cache_placed b ws bs /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest b ws bs lo hi /\registered_witness_layout start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
destruct(placed_cache_at_builder input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hp & ws & bs & bo & item & Visit & Next & H & Max & Bs & Older & Workspace & Cache & Layout & Placed & fLo & fHi & WitnessLow & Forest & Registry).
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
+ split.
{ apply(placed_cache_frame s b hp ws bs item Cache Placed);intros a L U;apply Keep;lia. }
exists fLo,fHi;split;[exact WitnessLow|split].
* assert(Frontier:allocated_through(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(block_witness_forest_frame s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
* pose proof(witness_cache_record_before_heap _ _ _ _ Cache)as Fit.
exact(registered_witness_layout_frame start s b ws fLo fHi Registry Dom Byte
(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qz26da.

Module Qz26db.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qze2e Qz11ce Qz11c8 Qzc0d Qz889 Qz8e9 Qz8d7 Qzcee Qzd14 Qzc54 Qz31b Qz5d5 Qz3ab Qz17c Qz318 Qz8ea Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qz44f Qz927 Qzc3e Qze30.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example witness_decode_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init after_block_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_account_witness_keeps_storage_cache input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
heap_ptr_at en base ->w2n hp<=w2n base<=w2n heap_limit ->
witness_cache_after_workspaces start ws ->witness_storage_cache en hp ws item ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,heap_ptr_at last stop /\ w2n base<=w2n stop<=w2n heap_limit /\ witness_storage_cache last stop ws item /\
(forall lo hi,protected_witness_forest en ws hp lo hi ->protected_witness_forest last ws hp lo hi) /\
witness_older_frame start en last hp.
Proof.
intros D start Sys Visit Prior Saved H (Fit & Max) Workspace Cache Run Time.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(path_code _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
assert(Ptr:FLOOKUP(globals en)nibble_key=Some(ValWord nib)).
{ rewrite(initialized_system_nibble_origin input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
destruct(returning_marked_heap_floor after_block_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop & Stop & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (after_block_read,en) Ce
witness_decode_keeps_cache_pointer _ _ Run)as WsKeep.
assert(Wide:witness_older_frame start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr (Front & Below & (saved_nib & Binding & Old)).
rewrite Startup in Binding;injection Binding as <-.
apply(witness_word_kept en last addr ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia) Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(witness_cache_word_frame en last hp stop ws item Cache ltac:(lia) Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(protected_witness_forest_frame en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qz26db.

Module Qz26dc.
Import Qz8b7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz26db Qz11ce Qz11c8 Qzc0d Qz889 Qzd64 Qzde4 Qzcdb Qz8d7 Qzd5d Qzd5e Qz5d5 Qz31b Qz17c Qz318 Qz8ea Qz18 Qz1e Qz8b8 Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qzc06 Qzc08 Qz670 Qz44f Qz54 Qz1 Qzc3e Qze30.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Lemma witness_cache_segment_ceiling {F}(s:state 64 F) hp ceiling ws item:
witness_storage_cache s hp ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n ceiling) ->
witness_storage_cache s ceiling ws item.
Proof.
intros(Ws & Slot & Size & Older & Base & Key & Wide & Half & Ak & An & Ao & End & Shape) Bound.
pose proof(Bound (array_order(table_arrays_at item)) ((array_capacity(table_arrays_at item)+1)*8)
(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))as NewEnd.
exact(conj Ws(conj Slot(conj Size(conj Older(conj Base(conj Key(conj Wide
(conj Half(conj Ak(conj An(conj Ao(conj NewEnd Shape)))))))))))).
Qed.

Lemma witness_cache_state_frame {F}(s t:state 64 F) hp ws item:
state_frame t=state_frame s ->witness_storage_cache s hp ws item ->witness_storage_cache t hp ws item.
Proof.
intros Eq Own;apply(witness_cache_frame_data s t hp ws item);[| | | |exact Own].
- exact(f_equal (@memaddrs _ _) Eq).
- exact(f_equal (@be _ _) Eq).
- exact(f_equal (@memory _ _) Eq).
- exact(f_equal (@globals _ _) Eq).
Qed.

Local Example block_mark_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init (function_body guestFn_record_pre_state_read)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma witness_forest_state_frame {F}(s t:state 64 F) ws hp lo hi:
state_frame t=state_frame s ->protected_witness_forest s ws hp lo hi ->protected_witness_forest t ws hp lo hi.
Proof.
intros Data Forest;unfold protected_witness_forest in *.
rewrite (f_equal (@memory _ _) Data:memory t=memory s),(f_equal (@globals _ _) Data:globals t=globals s).
exact Forest.
Qed.

Theorem returning_block_lookup_keeps_witness_cache input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
active_block_transaction_tables st bs pl rows n bo arr tx log builder ->
has_word st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
witness_cache_after_workspaces start ws ->witness_storage_cache st bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->
witness_storage_cache last bs ws item /\
(forall lo hi,protected_witness_forest st ws bs lo hi ->protected_witness_forest last ws bs lo hi) /\
witness_older_frame start st last bs.
Proof.
intros D start Sys Visit Prior Saved Group Addr Low High Workspace Cache Older Run Cut.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail st st last target rv (reached_root _ _) (proj1 Ms) Addr Run)
as[Frame|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtWitness & Read & Exit)].
- split;[exact(witness_cache_state_frame st last bs ws item Frame Cache)|].
split;[|exact(witness_older_frame_state start st last bs Frame)].
intros lo hi Forest;exact(witness_forest_state_frame st last ws bs lo hi Frame Forest).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(mark_active_block_read en fin bs pl rows n bo arr tx log builder target v Me Ge Low High Key Mark)
as(Active & Keep).
pose proof(witness_cache_state_frame st en bs ws item Entry Cache)as Input.
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (function_body guestFn_record_pre_state_read,en)
(proj1 Me) block_mark_keeps_cache_pointer _ _ Mark)as WsKeep.
assert(OlderWords:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
lia. }
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply OlderWords;[|exact B].
pose proof(proj1 Workspace);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia. }
pose proof(witness_cache_word_frame en fin bs bs ws item Input (N.le_refl _) Dom Byte WsKeep Words)as Cached.
assert(Cbefore:witness_storage_cache before bs ws item)by(exact(witness_cache_state_frame fin before bs ws item Next Cached)).
destruct Active as(hp & old & fresh & H & _ & Max & BsFit & TxFit & _).
assert(Hp:heap_ptr_at before hp)by(change(heap_ptr_at(state_frame before)hp);rewrite Next;exact H).
pose proof(reached_return_time _ _ _ _ AtWitness)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
destruct(returning_account_witness_keeps_storage_cache input ctxt s0 k sys before done_ lower bs hp ws item rv
D Sys (reached_trans _ _ _ _ _ _ Visit AtWitness) Prior Saved Hp ltac:(lia) Workspace Cbefore Read ltac:(lia))as(stop & _ & _ & Post & Preserve & Decoded).
split.
+ exact(witness_cache_state_frame done_ last bs ws item Exit (witness_cache_segment_ceiling done_ stop bs ws item Post Older)).
+ split.
* intros lo hi Forest.
apply(witness_forest_state_frame done_ last ws bs lo hi Exit),Preserve.
apply(witness_forest_state_frame fin before ws bs lo hi Next).
refine(protected_witness_forest_frame en fin ws bs lo hi _ WsKeep Words).
exact(witness_forest_state_frame st en ws bs lo hi Entry Forest).
* refine(witness_older_frame_trans start st en last bs (witness_older_frame_state start st en bs Entry) _).
refine(witness_older_frame_trans start en fin last bs (witness_older_frame_words start en fin bs Dom Byte OlderWords) _).
refine(witness_older_frame_trans start fin before last bs (witness_older_frame_state start fin before bs Next) _).
exact(witness_older_frame_trans start before done_ last bs Decoded
(witness_older_frame_state start done_ last bs Exit)).
Qed.
End Qz26dc.

Module Qz26dd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b7.
Import Qz26dc Qzde1 Qzde0 Qzde5 Qz11ce Qz11c8 Qzc0d Qz889 Qzd64 Qzcdb Qz8d7 Qzce0 Qzd5d Qzd5e Qz5d5 Qz31b Qz17c Qz318 Qz8ea Qz18 Qz1e Qz8b8 Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qzc06 Qzc08 Qz670 Qz44f Qz54 Qz1 Qz8de Qz8f2 Qz1408 Qzdff Qz1400 Qzcc1 Qzcc3 Qzcb8 Qzc09 Qzc3f Qzc3e Qze30 Qze2f.
Import Qz11cd.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Example system_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init (function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_account_lookup_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables sys bs pl rows n bo arr ->
witness_cache_after_workspaces start ws ->witness_storage_cache sys bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
exists st last rv target tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\
lower<=clock last /\ has_word st(strlit "addr")target /\
w2n(block_key_address bs)+64<=w2n tx /\ 96<=w2n target /\ w2n target+24<=w2n bs /\
active_block_transaction_tables st bs pl rows n bo arr tx log builder /\
witness_storage_cache st bs ws item /\ active_block_transaction_tables last bs pl rows n bo arr tx log builder /\
witness_storage_cache last bs ws item /\
(exists result,state_frame result=state_frame last /\ system_code_continuation sys result fin target ret) /\
(forall lo hi,protected_witness_forest sys ws bs lo hi ->
protected_witness_forest st ws bs lo hi /\protected_witness_forest last ws bs lo hi) /\
witness_older_frame start sys st bs /\witness_older_frame start sys last bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(returning_system_lookup_group_with_older_words input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D Sys Prior Saved Cut Run Base Bs Init)as(st & last & rv & target & tx & log & builder &
Visit & Read & Enough & Addr & KeyEnd & Low & High & Active & (origin & Origin & Words) & Continuation).
pose proof Init as(hp & hlog & builder_base & buf & items & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Origin;rewrite Origin in H;injection H as <-.
pose proof(Bounds bs 80 (or_introl (conj eq_refl eq_refl)))as(_ & _ & Fits).
destruct(Words ltac:(unfold sourceBase in Base;lia))as(_ & Dom & Byte & Keep).
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ C _ _ Sys) system_keeps_cache_pointer Visit))as WsKeep.
assert(Lo:88<=w2n ws)by(pose proof(proj1 Workspace);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
assert(Cached:witness_storage_cache st bs ws item).
{ refine(witness_cache_word_frame sys st bs bs ws item Cache (N.le_refl _) Dom Byte WsKeep _).
intros a A B;apply Keep;lia. }
pose proof(returning_block_lookup_keeps_witness_cache input ctxt s0 k sys st last lower bs pl rows n bo arr
tx log builder target rv ws item D Sys Visit Prior Saved Active Addr Low ltac:(lia)
Workspace Cached Older Read Enough)as(After & Preserve & OlderAfter).
assert(Sponge:w2n sponge_frontier<=w2n bs).
{ pose proof Cache as(_ & _ & _ & OlderRecord & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Bound.
pose proof(proj1 Workspace);lia. }
assert(Time:lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))))
by(rewrite Run;exact Cut).
pose proof(active_block_lookup_return input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv
D Sys Visit Prior Saved Active Sponge Addr Low ltac:(lia) Read Time)as Final.
exists st,last,rv,target,tx,log,builder;split;[exact Visit|split;[exact Read|split;[exact Enough|]]].
split;[exact Addr|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Active|]]]]].
split;[exact Cached|split;[exact Final|split;[exact After|split;[exact Continuation|]]]].
split.
- intros lo hi Forest.
assert(In:protected_witness_forest st ws bs lo hi).
{ refine(protected_witness_forest_frame sys st ws bs lo hi Forest WsKeep _).
intros a A B;apply Keep;lia. }
exact(conj In(Preserve lo hi In)).
- assert(Frame:witness_older_frame start sys st bs).
{ apply(witness_older_frame_words start sys st bs Dom Byte).
intros a Minimum Old;apply Keep;lia. }
exact(conj Frame(witness_older_frame_trans start sys st last bs Frame OlderAfter)).
Qed.

Theorem initialized_first_system_witness_layout input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists b first bs pl rows n bo arr ws item,reached Qz1e.entry_call start beacon_call_site b /\
reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame b /\
(first=sys \/ after_system_return beacon_args b after_beacon first sys) /\
sourceBase<=w2n bs /\ FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\
prepared_block_tables first bs pl rows n bo arr /\
w2n bs+80<=w2n(block_key_address bs) /\witness_cache_after_workspaces start ws /\ witness_storage_cache first bs ws item /\
(forall p len,instance_segments item p len ->w2n p+len<=w2n bs) /\
(exists lo hi,initialized_witness_bounds lo hi /\block_witness_forest first ws bs lo hi /\registered_witness_layout start first ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(initialized_beacon_block_instances input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(b & first & bo & arr & pl & rows & n & bs & Visit & At & Frame & Branch & _ & Inputs & KeyOrder & Tables).
destruct(initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(c & hp & ws & owner & output & item & Other & _ & _ & _ & Bs & Older & Workspace & Cache & _ & _ & lo & hi & SourceLow & Forest & Registry).
pose proof(unique_beacon_call_state start c b C Other Visit)as Same;subst c.
pose proof(f_equal (@globals _ _) Frame : globals first=globals b)as Global.
assert(Bslot:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs)).
{ rewrite Global;exact(proj1(proj2 Inputs)). }
rewrite Global,Bs in Bslot;injection Bslot as <-.
pose proof Cache as(_ & _ & _ & _ & Ready & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as Bound.
exists b,first,owner,pl,rows,n,bo,arr,ws,item;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Branch|]]]].
split;[lia|split;[now rewrite Global|split;[exact Tables|split;[exact KeyOrder|split;[exact Workspace|]]]]].
split.
- exact(witness_cache_state_frame b first owner ws item Frame (witness_cache_segment_ceiling b hp owner ws item Cache Older)).
- split;[exact Older|].
exists lo,hi;split;[exact SourceLow|split].
+ pose proof(f_equal (@memory _ _) Frame:memory first=memory b)as Mem.
unfold block_witness_forest,protected_witness_forest in *;rewrite Mem,Global;exact Forest.
+ refine(registered_witness_layout_frame start b first ws lo hi Registry
(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame) _ _).
* exact(f_equal(fun x=>memory x ws)Frame).
* intros a _ _;exact(f_equal(fun x=>memory x a)Frame).
Qed.
End Qz26dd.

Module Qz26de.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz26dd Qz26dc Qzde0 Qz8cc Qzdf1 Qzddb Qzde6 Qz11ce Qz11c8 Qzc0d Qz889 Qzd64 Qzd5d Qzcca Qz8f2 Qz8eb Qz5d5 Qz31b Qz3ab Qz17c Qz318 Qz8ea Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qzc08 Qz44f Qz54 Qz1 Qzc3e Qze30.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example returning_get_code_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init (function_body guestFn_get_code)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_code_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables sys bs pl rows n bo arr ->
w2n bs+80<=w2n(block_key_address bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache sys bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
exists ready last tx log builder,reached (function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\
state_frame fin=state_frame last /\ clock fin=clock last /\
active_block_transaction_tables ready bs pl rows n bo arr tx log builder /\
witness_storage_cache ready bs ws item /\
(forall lo hi,protected_witness_forest sys ws bs lo hi ->protected_witness_forest ready ws bs lo hi) /\
witness_older_frame start sys ready bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(returning_system_account_lookup_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item
D Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older)
as(st & done_ & rv & target & tx & log & builder & _ & _ & _ & _ & End & _ & _ & _ & _ & Group & After &
(result & Frame & lookup & codefin & cv & AtCode & Code & Key &
(ready & last & Ready & CodeFrame & Ext & Exit & Time) & Memory) & Preserve & _ & OlderLookup).
assert(G:active_block_transaction_tables result bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame result)bs pl rows n bo arr tx log builder);rewrite Frame;exact Group).
pose proof(witness_cache_state_frame done_ result bs ws item Frame After)as Cached.
pose proof G as(hp & old & fresh & Ptr & Al & Max & BsFit & TxFit & B & _).
destruct(Memory hp Ptr Max)as(next & Hn & Span & Ts & Dom & Byte & Keep).
pose proof(reached_trans _ _ _ _ _ _ Sys AtCode)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ml.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as Aln.
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init)
(function_body guestFn_process_unchecked_system_transaction) sys _ _ (proj1 Ms) eq_refl AtCode)). }
assert(Act:active_block_transaction_tables lookup bs pl rows n bo arr tx log builder).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
assert(WsKeep:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Ms) system_keeps_cache_pointer AtCode))as W.
exact(eq_trans W(eq_trans(proj1 Cache)(eq_sym(proj1 Cached)))). }
assert(CacheLookup:witness_storage_cache lookup bs ws item).
{ refine(witness_cache_word_frame result lookup bs bs ws item Cached (N.le_refl _) Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys AtCode)as(owner & Owner & Buf).
pose proof Act as(h & o & f & _ & _ & _ & _ & _ & Bslot & _).
rewrite Bslot in Owner;injection Owner as <-.
destruct(active_code_return_with_older_words lookup codefin bs pl rows n bo arr tx log builder cv
Ml Act Buf Lo End Code)as(Final & KeepOlder).
destruct(evaluate_invariants _ _ _ _ Code)as(Domain & _ & Endian & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (function_body guestFn_get_code,lookup)
(proj1 Ml) returning_get_code_keeps_cache_pointer _ _ Code)as WsFinal.
assert(CachedFinal:witness_storage_cache codefin bs ws item).
{ refine(witness_cache_word_frame lookup codefin bs bs ws item CacheLookup (N.le_refl _) Domain Endian WsFinal _).
intros a A Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|exact Bound]. }
exists ready,last,tx,log,builder;split;[exact Ready|split;[exact Ext|split;[exact Exit|split;[exact Time|]]]].
split.
- change(active_block_transaction_tables(state_frame ready)bs pl rows n bo arr tx log builder);rewrite CodeFrame;exact Final.
- split;[exact(witness_cache_state_frame codefin ready bs ws item CodeFrame CachedFinal)|].
split.
+ intros lo hi Forest.
apply(witness_forest_state_frame codefin ready ws bs lo hi CodeFrame).
refine(protected_witness_forest_frame lookup codefin ws bs lo hi _ WsFinal _).
2:{ intros a Low Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia|exact Bound]. }
refine(protected_witness_forest_frame result lookup ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;apply Keep;lia. }
exact(witness_forest_state_frame done_ result ws bs lo hi Frame (proj2(Preserve lo hi Forest))).
+ refine(witness_older_frame_trans start sys done_ ready bs OlderLookup _).
refine(witness_older_frame_trans start done_ result ready bs (witness_older_frame_state start done_ result bs Frame) _).
assert(OlderPrefix:witness_older_frame start result lookup bs).
{ apply(witness_older_frame_words start result lookup bs Dom Byte).
intros a _ Bound;apply Keep;lia. }
refine(witness_older_frame_trans start result lookup ready bs OlderPrefix _).
exact(witness_older_frame_trans start lookup codefin ready bs
(witness_older_frame_words start lookup codefin bs Domain Endian KeepOlder)
(witness_older_frame_state start codefin ready bs CodeFrame)).
Qed.
End Qz26de.

Module Qz26df.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz26de Qz26dd Qz26dc Qzde8 Qz906 Qzdeb Qzdfc Qz3b7 Qz8cc Qz382 Qz5c0 Qz11ce Qz11c8 Qzc0d Qz889 Qzd64 Qzd5d Qz8f2 Qz4ff Qz5d5 Qz31b Qz3ab Qz17c Qz318 Qz8ea Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qzc08 Qz54 Qze50 Qz173 Qzc3e Qze30.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init system_ext_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_wrapper_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables sys bs pl rows n bo arr ->
w2n bs+80<=w2n(block_key_address bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache sys bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
exists caller entry returned val,reached (function_body guestFn_process_unchecked_system_transaction)sys system_route caller /\
witness_storage_cache caller bs ws item /\
reached (function_body guestFn_process_unchecked_system_transaction)sys message_wrapper entry /\
evaluate(message_wrapper,entry)=(Some(panSem.Return val),returned) /\ witness_storage_cache entry bs ws item /\
(forall lo hi,protected_witness_forest sys ws bs lo hi ->
protected_witness_forest caller ws bs lo hi /\protected_witness_forest entry ws bs lo hi) /\
witness_older_frame start sys caller bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(returning_system_code_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item
D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)
as(ready & last & tx & log & builder & Ready & Ext & Exit & Time & Active & Cached & Preserve & OlderCode).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready last ret returning_system_constructor_path Ext)
as(wrapper & end_ & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as At.
pose proof(path_mapped _ _ _ _ Ms At)as Mw.
destruct Active as(hp & old & fresh & Ptr & _ & Max & BsFit & TxFit & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Max Ready Route)
as(msg & _ & _ & _ & Keep).
assert(Dom:memaddrs wrapper=memaddrs ready)by(now rewrite(proj2 Mw),(proj2 Mr)).
pose proof(reached_byte_order _ _ _ _ From)as Byte.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Mr) constructor_keeps_cache_pointer From))as WsKeep.
assert(CacheWrap:witness_storage_cache wrapper bs ws item).
{ refine(witness_cache_word_frame ready wrapper bs bs ws item Cached (N.le_refl _) Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
pose proof At as Caller.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in At,Wrap.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ At Wrap)
as(vs & pc & ls & rt & val & returned & post & Args & Look & Visit & Call & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mw) output_wrapper_decl Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
exists wrapper,entry,returned,val;split;[exact Caller|split;[exact CacheWrap|split;[exact Visit|split;[exact Call|]]]].
split;[exact(witness_cache_state_frame wrapper entry bs ws item eq_refl CacheWrap)|].
split.
- intros lo hi Forest.
assert(Carry:protected_witness_forest wrapper ws bs lo hi).
{ refine(protected_witness_forest_frame ready wrapper ws bs lo hi (Preserve lo hi Forest)WsKeep _).
intros a Low Bound;apply Keep;lia. }
exact(conj Carry(witness_forest_state_frame wrapper entry ws bs lo hi eq_refl Carry)).
- refine(witness_older_frame_trans start sys ready wrapper bs OlderCode _).
apply(witness_older_frame_words start ready wrapper bs Dom Byte).
intros a _ Bound;apply Keep;lia.
Qed.
End Qz26df.

Module Qz26e0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz26df Qze12 Qz26dc Qze16 Qz13d3 Qz142d Qz13d1 Qz13d0 Qz4a6 Qz3b7 Qz382 Qz32b Qz1da Qz8f2 Qz11ce Qz11c8 Qzc0d Qz889 Qzd64 Qzd5d Qzddd Qz5d5 Qz31b Qz3ab Qz17c Qz318 Qz8ea Qz18 Qz1e Qz8b8 Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qzc08 Qz54 Qz44f Qz1 Qz899 Qz8af Qz876 Qz3b4 Qzdbd Qzd65 Qzdfe Qze11 Qzdf7 Qz8c Qzd4 Qzc3e Qze30.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Definition outside_system_wrapper_route:=outside_names(strlit "process_unchecked_system_transaction"::above_system).

Local Example wrapper_unique_checked:
List.forallb(excluded_entry system_route_mark outside_system_wrapper_route)(functions guestAst)=true /\
List.forallb(excluded_entry (fun q=>negb(separated system_route_mark outside_system_wrapper_route q))
(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated system_route_mark outside_system_wrapper_route q))
(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma unique_system_wrapper_site {F}(sys s t:state 64 F):
code sys=guest_table ->
reached (function_body guestFn_process_unchecked_system_transaction)sys system_route s ->
reached (function_body guestFn_process_unchecked_system_transaction)sys system_route t ->s=t.
Proof.
destruct wrapper_unique_checked as(Closed & Inv & Body).
exact(unique_system_site_outside outside_system_wrapper_route system_route_mark system_route sys s t Closed Inv Body eq_refl).
Qed.

Lemma witness_cache_frame_at_heap {F}(s t:state 64 F) hp stop limit ws item:
table_heap_frame s t hp stop ->w2n limit<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
witness_storage_cache s limit ws item ->witness_storage_cache t limit ws item.
Proof.
intros Fr Fit Name Cache.
refine(witness_cache_word_frame s t limit limit ws item Cache (N.le_refl _)
(table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr) Name _).
intros addr _ Room;exact(table_older_words _ _ _ _ Fr addr ltac:(lia)).
Qed.

Local Example wrapper_keeps_cache_pointer:keeps_key(strlit "ws")outside_state_init message_wrapper=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")outside_state_init process_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_system_open_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables sys bs pl rows n bo arr ->
w2n bs+80<=w2n(block_key_address bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache sys bs ws item ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs) ->
exists en after last frame msg te tx log builder,
reached (function_body guestFn_process_unchecked_system_transaction)sys process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
(has_word after(strlit "child")frame /\ has_word after(strlit "msg")msg) /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\ empty_message after msg te /\
active_block_transaction_tables after bs pl rows n bo arr tx log builder /\
witness_storage_cache after bs ws item /\
(storage_key_order bs tx /\ w2n sponge_frontier<=w2n bs) /\
(exists fence first,active_message_tables after bs pl rows n bo arr tx log builder msg fence first /\
system_recipient_inputs after msg bs /\ message_warm_handle after frame msg) /\
(forall lo hi,protected_witness_forest sys ws bs lo hi ->protected_witness_forest after ws bs lo hi) /\
witness_older_frame start sys after bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ C _ _ Sys)as Cs.
assert(Floor:w2n sponge_frontier<=w2n bs).
{ pose proof Cache as(_ & _ & _ & Above & _).
pose proof(Older (table_address item)88 (or_introl(conj eq_refl eq_refl)))as End.
pose proof(proj1 Workspace);lia. }
destruct(returning_system_process_group_with_prefix input ctxt s0 k sys fin lower bs pl rows n bo arr ret
D Sys Prior Saved Cut Run Base Bs Init Floor Lo)
as(en & mid & frame & msg & te & before & returned & out & tx & log & builder &
Visit & Body & Name & Empty & Order & Active & (fence & first & Warm) & Inputs & _ & _ & _ &
wrapper & entry & hp & stop & Wrapper & EntryFrame & Entry & In & _ & ActEntry & Prefix).
destruct(returning_system_wrapper_witness_cache input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item
D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)
as(caller & wrap & fin' & val & Caller & Cached & _ & _ & _ & Preserve & OlderWrap).
assert(Same:caller=wrapper)by(exact(unique_system_wrapper_site sys caller wrapper Cs Caller Wrapper));subst caller.
pose proof(witness_cache_state_frame wrapper entry bs ws item EntryFrame Cached)as CacheEntry.
assert(Fit:w2n bs<=w2n hp).
{ destruct ActEntry as(h & old & fresh & Ptr & _ & _ & Before & After & _).
unfold heap_ptr_at in Ptr;rewrite(table_heap_before _ _ _ _ Prefix)in Ptr;injection Ptr as <-;lia. }
pose proof(path_code _ _ Cs _ _ Entry)as Ce.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ Ce wrapper_keeps_cache_pointer In))as WsKeep.
pose proof(witness_cache_frame_at_heap entry en hp stop bs ws item Prefix Fit WsKeep CacheEntry)as CacheEn.
assert(U:unpaired_releases_from Qz1e.entry_call start (lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words Qz1e.entry_call start (lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(active_process_open input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder
D U P (reached_trans _ _ _ _ _ _ Sys Visit) Name Empty Active Body ltac:(lia))
as(after & last & At & Ret & Names & Layout & Packet & Link & EmptyAfter & G & h & Fr & Handle).
assert(Fit':w2n bs<=w2n h).
{ destruct Active as(h0 & old & fresh & Ptr & _ & _ & Before & After & _).
unfold heap_ptr_at in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as <-;lia. }
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(path_code _ _ Cs _ _ Visit) open_process_keeps_cache_pointer At))as WsAfter.
pose proof(witness_cache_frame_at_heap en after h h bs ws item Fr Fit' WsAfter CacheEn)as CacheAfter.
exists en,after,last,frame,msg,te,tx,log,builder;split;[exact Visit|split;[exact At|split;[exact Ret|]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split;[exact G|split;[exact CacheAfter|split;[exact Order|]]].
split.
- exists fence,first;split.
+ exact(frame_message_tables en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr).
+ split;[|exact(Handle fence first Warm)].
exact(system_recipient_inputs_frame en after msg bs h h Inputs Fr
(message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split.
+ intros lo hi Forest.
refine(protected_witness_forest_frame en after ws bs lo hi _ WsAfter _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)). }
refine(protected_witness_forest_frame entry en ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
exact(witness_forest_state_frame wrapper entry ws bs lo hi EntryFrame (proj1(Preserve lo hi Forest))).
+ refine(witness_older_frame_trans start sys wrapper after bs OlderWrap _).
refine(witness_older_frame_trans start wrapper entry after bs
(witness_older_frame_state start wrapper entry bs EntryFrame) _).
assert(OlderEntry:witness_older_frame start entry en bs).
{ apply(witness_older_frame_words start entry en bs (table_memory_domain _ _ _ _ Prefix)(table_byte_order _ _ _ _ Prefix)).
intros a _ Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
refine(witness_older_frame_trans start entry en after bs OlderEntry _).
apply(witness_older_frame_words start en after bs (table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr)).
intros a _ Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)).
Qed.
End Qz26e0.

Module Qz26e1.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qzd65 Qz1f38 Qzcc1 Qz26da Qz26d6 Qzcb8 Qzc3f Qzdfe Qzd4 Qz3 Qze11 Qz1 Qzcc3 Qz44f Qz11cd Qz1da Qzdf7 Qz8af Qzdbd Qz5d5 Qzd5d Qz81 Qz11c8 Qz54 Qz3ab Qz26dc Qz26e0 Qz26dd Qz3b4 Qze3 Qz5 Qz1e Qz899 Qz1400 Qze30 Qzc0d.
Open Scope N_scope.

Lemma older_cache_placed {F}(start s t:state 64 F) ws bs item:
witness_cache_after_workspaces start ws ->witness_storage_cache s bs ws item ->
cache_placed s ws bs ->witness_older_frame start s t bs ->cache_placed t ws bs.
Proof.
intros(Sponge & _ & _ & nib & K & Floor) Cache Placed (_ & _ & Keep).
apply(placed_cache_frame s t bs ws bs item Cache Placed).
intros a L U;apply Keep;split;[lia|split;[exact U|exists nib;split;[exact K|lia]]].
Qed.

Theorem placed_cache_opened input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists beacon first ws bs lo hi,
reached Qz1e.entry_call start beacon_call_site beacon /\
reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame beacon /\
(first=sys \/after_system_return beacon_args beacon after_beacon first sys) /\
initialized_witness_bounds lo hi /\witness_cache_after_workspaces start ws /\
forall selected,reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)selected ->
state_frame selected=state_frame beacon ->
forall fin ret,lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists en after last frame msg te tx log builder pl rows n bo arr item fence head,
reached (function_body guestFn_process_unchecked_system_transaction)selected process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\
active_message_tables after bs pl rows n bo arr tx log builder msg fence head /\
system_recipient_inputs after msg bs /\message_warm_handle after frame msg /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
witness_storage_cache after bs ws item /\block_witness_forest after ws bs lo hi /\
cache_placed after ws bs.
Proof.
intros D start Site Cut Prior Saved.
destruct(initialized_first_system_witness_layout input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon & first & bs & pl & rows & n & bo & arr & ws & item & Beacon & First & Frame & Choice &
Base & Bs & Tables & KeyOrder & Workspace & Cache & Older & lo & hi & SourceLow & Forest & Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:state_frame selected=state_frame first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))
by(rewrite(f_equal (@globals _ _) SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:prepared_block_tables selected bs pl rows n bo arr)
by(change(prepared_block_tables(state_frame selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(witness_cache_state_frame first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(witness_forest_state_frame first selected ws bs lo hi SelectedFrame (proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(returning_system_open_witness_cache input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item
D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)
as(en & after & last & frame & msg & te & tx & log & builder & Entry & At & Ret & (Child & Message) &
Open & Packet & Link & Empty & Group & Cached & (Order & Floor) & (fence & head & Active & Inputs & Warm) & Preserve & OlderOpen).
destruct Group as(hp & old & new & Ptr & _ & Limit & BsBefore & TxBefore & BsKeep & _).
assert(Alloc:allocated_through(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:block_witness_forest after ws bs lo hi)
by(exact(conj BsKeep(conj Alloc (conj (Preserve lo hi SelectedForest)
(proj2(proj2(proj2 Forest))))))).
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Site Cut Prior Saved)
as(b & h & w & block & output & q & Other & _ & _ & _ & Name & _ & _ & W & _ & _ & Placed & _).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(unique_beacon_call_state start b beacon C Other Beacon)as ->.
assert(G:globals first=globals beacon)by exact(f_equal (@globals _ _) Frame).
rewrite <-G,Bs in Name;injection Name as <-.
pose proof(proj1 W)as PtrW;rewrite <-G,(proj1 Cache)in PtrW;injection PtrW as <-.
assert(AtFirst:cache_placed first ws bs).
{ change(cache_placed (state_frame first) ws bs);rewrite Frame;exact Placed. }
pose proof(older_cache_placed start first after ws bs item Workspace Cache AtFirst
(witness_older_frame_trans start first selected after bs
(witness_older_frame_state start first selected bs SelectedFrame) OlderOpen))as PlacedAfter.
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End Qz26e1.

Module Qz26e2.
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
Import Qze5b Qz329 Qz328 Qz36d Qz36e Qz2e9 Qze0 Qzfc Qz1da Qz1c6 Qz3b4 Qz11ce Qzc0d Qz4a Qz55 Qze50 Qz5d5 Qz31b Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qz771 Qz1c7 Qz321 Qz301 Qzc3e Qze30.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Theorem snapshot_launch_keeps_witness_cache input ctxt s0 k lower s u bs ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
w2n bs<=scratchStart ->witness_storage_cache s bs ws item ->
witness_storage_cache u bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest u ws bs lo hi) /\
witness_older_frame start s u bs.
Proof.
intros D start Prior Saved Site Time Path Fence Cache.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(timed_preparation_origin start s C Site)
as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached Qz1e.entry_call start preparation en)
by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D Prior Saved At ltac:(lia))
as(rec & Cur & Floor & Room).
pose proof(normal_preparation_keys en s (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & Run & Data).
destruct(snapshot_effect s last rec (path_code _ _ C _ _ Site) Key Run)as(G & Keep).
pose proof(f_equal fst Data:memory last=memory u)as Mem.
pose proof(f_equal snd Data:globals last=globals u)as Globals.
pose proof(path_visits _ _ _ _ _ Path _ _ (reached_root prepared s))as Visit.
assert(Ws:FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(now rewrite <-Globals,G).
assert(Words:forall a,w2n a+8<=w2n bs ->memory u a=memory s a).
{ intros a Bound;rewrite <-Mem;apply Keep.
intro Eq;subst a;rewrite frame_slot_offset in Bound by lia;lia. }
split.
- exact(witness_cache_word_frame s u bs bs ws item Cache (N.le_refl _)
(reached_domain _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit) Ws (fun a _=>Words a)).
- split.
+ intros lo hi Forest;exact(protected_witness_forest_frame s u ws bs lo hi Forest Ws (fun a _=>Words a)).
+ exact(witness_older_frame_words start s u bs
(reached_domain _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit)(fun a _=>Words a)).
Qed.
End Qz26e2.

Module Qz26e3.
Import Qz8b7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qze30 Qze57 Qze2a Qze23 Qze22 Qze10 Qze27 Qze11 Qze0d Qze51 Qz621 Qze01 Qzd65 Qzd66 Qze40 Qzd60 Qzc09 Qzc08 Qzd5e Qzd5d Qz6a4 Qz6a5 Qzdc9 Qz5ad Qzc06 Qz670 Qzdf7 Qz4e8 Qzde Qz3d2 Qz184 Qzd4 Qz5d5 Qz31b Qz3ab Qz18 Qz1e Qz8b8 Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qz54 Qz1 Qz44f Qz4a Qzaa3 Qze09 Qze1e Qze0b Qzd62 Qz9d.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Lemma warm_address_table_above_prefix {F}(s:state 64 F)bs tx msg fence first owns tab:
message_tables_owning s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->112<=w2n bs ->
gas_cell s msg 152=panSem.Word tab ->w2n bs+80<=w2n tab.
Proof.
intros(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & Group & _) Prefix Low Slot.
set(row:=Build_record_table 152 20 24 4).
assert(Member:List.In row message_access_rows)by(now left).
destruct(row_binding_member _ _ _ _ _ Rows Member)as(pre & item & post & Where & ((_ & Word) & _)).
change(gas_cell s msg 152=panSem.Word(table_address item))in Word.
rewrite Slot in Word;injection Word as E;subst tab.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Where;apply in_elt).
destruct(proj1 Group item In)as(Ready & Apart).
pose proof(proj1 Ready)as Base.
pose proof(Apart (n2w 88)(w2n bs+80-88)(table_address item)88 Prefix (or_introl(conj eq_refl eq_refl)))as Sep.
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.

Theorem returning_delegation_guard_keeps_older_words input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=panSem.Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
message_warm_handle gate child msg ->
evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
forall a,older_witness_word start bs a ->memory ended a=memory gate a.
Proof.
intros D start Sys Visit At Prior Saved Time Ev Cells Fr Link Group Order Floor Handle Run.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Visit At))as C.
rewrite Run in C;cbn[snd]in C;lia. }
pose proof Group as(h & old & fresh & warm & H & _ & Max & BsFit & TxFit & Fence & Message & Header & _).
assert(Lo:112<=w2n bs)by(assert(112<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
assert(Room:forall a,older_witness_word start bs a ->w2n a<scratchStart).
{ intros a A;pose proof(proj1(proj2 A));change(w2n h<=scratchStart)in Max;lia. }
assert(AwayMsg:forall a i,older_witness_word start bs a ->i<176 ->a<>(msg+n2w i)%w).
{ intros a i A Small Eq;pose proof(proj1(proj2 A));apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(AwayFrame:forall a i,older_witness_word start bs a ->i<=192 ->a<>(child+n2w i)%w).
{ intros a i A Small Eq;pose proof(Room a A);apply(f_equal w2n)in Eq.
rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->
evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,older_witness_word start bs a ->memory ended a=memory u a).
{ intros u Site Ret a A.
exact(final_dispatch_heap_word start en u ended lower child msg rv a
M (declaration_base _ _ _ D) Prior Saved Root Ev Cells Fr Link Site (Room a A)
(AwayMsg a 112 A ltac:(lia))(AwayMsg a 120 A ltac:(lia)) Ret Tm). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg Group Run)
as[(_ & Site & Ret)|(arm & key & stop & copied & last & Where & Rest & Frame & Key &
(Al & Gap & Copy) & Gc & Next & Ret)].
- exact(Finish gate(reached_trans _ _ _ _ _ _ At Site)Ret).
- set(owns:=add_interval base key stop).
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)
as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)
by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(WarmAfter:w2n bs+80<=w2n tab)
by(exact(warm_address_table_above_prefix copied bs tx msg fence first owns tab Gc (or_introl Prefix) Lo Field)).
set(observe:=fun (b:word 64) len=>b=n2w 88 /\len=w2n bs+80-88).
assert(Ranges:forall b len,observe b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n tab /\w2n b+len<=scratchStart).
{ intros b len (-> & ->);change(w2n(n2w 88:word 64))with 88.
change(w2n h<=scratchStart)in Max;repeat split;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
destruct(finished_warming_tables_with_frame copied last child tab key bs tx msg fence first owns observe
Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto)
(or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Ranges Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & WarmKeep).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words_with_older input ctxt s0 k sys en warmed fin key stop lower
bs pl rows n bo arr tx log builder msg fence first D Sys Visit Site Prior Saved Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & _ & _ & CodeKeep).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
intros a A;rewrite(Finish arm(reached_trans _ _ _ _ _ _ At Next)Ret a A).
change(memory(state_frame arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(StoresKeep:memory z a=memory post a).
{ refine(delegated_result_away en child msg a (memory post a) Me Ev Cells Link _ _ post _ z Post eq_refl Done Logic.I).
- intros i I;apply(AwayMsg a i A);cbn[List.In]in I;lia.
- intros i I;apply(AwayFrame a i A I). }
assert(Cell:contained_word(n2w 88)(w2n bs+80-88)a).
{ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ A);pose proof(proj1(proj2 A));lia. }
rewrite StoresKeep,(CodeKeep a A),(WarmKeep _ _ a (conj eq_refl eq_refl) Cell).
destruct Copy as(Before & _ & Keep).
unfold heap_ptr_at in Before,H;rewrite H in Before;injection Before as <-.
apply Keep;left;pose proof(proj1(proj2 A));lia.
Qed.
End Qz26e3.

Module Qz26e4.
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
Import SourceSemantics Parameters.
Import Qze30 Qz26e3 Qze41 Qze31 Qze18 Qzdc8 Qzdfe Qzdc9 Qze05 Qz621 Qze01 Qzd0e Qze11 Qzd65 Qzd4 Qz184 Qz4e8 Qzde Qzdf7 Qzd5d Qzd60 Qz670 Qzc06 Qz5d5 Qz31b Qz3ab Qz17c Qz8ea Qz18 Qz1e Qz8b8 Qz81 Qze1 Qz5 Qz3 Qz44a Qz2ac Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qzc08 Qz54 Qz44f Qz1 Qz679 Qz8c4 Qz870 Qz3e4 Qz4a Qz5ad Qz662.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Theorem system_dispatch_keeps_older_workspace input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->
message_warm_handle en child msg ->system_recipient_inputs en msg bs ->
active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
forall a,older_witness_word start bs a ->memory ended a=memory en a.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _)
(proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & At & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _).
rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some(
[(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))
by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv
(proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) At Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)
by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact Group).
pose proof Group as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned.
destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20
ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell).
exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words_with_older input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr
tx log builder msg fence first base (fun _ _ O=>O) D Sys Visit AtEx Prior Saved Time Gx Order Floor Arg ltac:(lia) Q Call)
as(Ge & Word & Earlier).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
destruct(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)
as(gate & z & Gate & _ & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)
by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Gate));exact Ev.
- split;unfold gas_cell;rewrite Obs;try assumption.
+ right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+ left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(returning_delegation_guard_keeps_older_words input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr
tx log builder msg fence first D Sys Visit Gate Prior Saved Time Ev Cells Fr (proj2 Link) Gg Order Floor Handle R)as Keep.
intros a Old;change(memory(state_frame ended)a=memory en a);rewrite Final,Exit,Z.
change(memory z a=memory en a);rewrite(Keep a Old).
change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Earlier a Old).
change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq.
Qed.
End Qz26e4.

Module Qz26e5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz26dc Qz11c8 Qzc0d Qz11ce Qze47 Qze17 Qzdc0 Qz1da Qz55 Qz36d Qzdc8 Qz621 Qz8af Qzdbd Qze11 Qzdfe Qzd65 Qzddd Qz3b4 Qz899 Qz54 Qze50 Qz8ea Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz1 Qze3 Qz2ac Qz23 Qz159 Qz63 Qz4f Qz4a Qz8c Qzde Qzd4 Qz3d2 Qz184 Qze01.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem opened_dispatch_witness_cache {F}(s t:state 64 F) child msg te bs pl rows n bo arr tx log builder fence first ws item:
mapped s ->opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->
empty_message s msg te ->system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
witness_storage_cache s bs ws item ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended finish rv,
reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised rv,ended) /\
(journal_child_exit raised s finish t (ValWord child) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\
state_frame finish=state_frame ended /\
witness_storage_cache dispatch bs ws item /\
active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\
leaf_table_slot dispatch child 112 msg /\
exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\
memory_globals dispatch=memory_globals s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Run.
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)].
{ left;exact Skip. }
right.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:gas_cell depth child 112=panSem.Word msg)by(unfold gas_cell;now rewrite Mem).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(scalar_frame_access depth child 112 Md Record);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(reached_trans _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans (f_equal (@globals _ _) Frame) Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans (f_equal (@memory _ _) Frame) Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
assert(Ready:witness_storage_cache dispatch bs ws item)
by(exact(witness_cache_frame_data s dispatch bs ws item D Byte Data G Cache)).
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold heap_ptr_at;rewrite G;exact Ptr.
- intros;now rewrite Data. }
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact(frame_message_tables s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)|]].
split;[unfold system_recipient_inputs,gas_cell in *;now rewrite Data|split].
- unfold message_warm_handle,gas_cell in *;now rewrite G,Data.
- split;[now rewrite G|].
split.
+ change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+ exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold memory_globals;now rewrite Data,G.
Qed.
End Qz26e5.

Module Qz26e6.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz26e4 Qze30 Qz26e5 Qz26dc Qz11ce Qz11c8 Qzc0d Qz889 Qze47 Qze04 Qze44 Qz1da Qz621 Qze01 Qz36d Qzd0e Qz8af Qzdbd Qze11 Qzdfe Qzd65 Qz17c Qz318 Qzdf7 Qz5d5 Qz31b Qz3b4 Qz899 Qz55 Qz54 Qze50 Qz8ea Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz1 Qze3 Qz23 Qz450 Qz159 Qz63 Qz4f Qz4a Qz8c Qzde Qzd4 Qz3d2 Qz184 Qz2ac Qz4e8 Qz44f.
Open Scope N_scope.
Import Qzc3e Qz26dc.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example preparation_dispatch_keeps_ws:
keeps_key(strlit "ws")outside_state_init dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_preparation_witness_cache input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log builder msg te fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start ws ->witness_storage_cache s bs ws item ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,journal_child_exit true s finish t (ValWord child)) \/
exists post,reached process_child_tail s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\ witness_storage_cache post bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest post ws bs lo hi) /\
witness_older_frame start s post bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Workspace Cache Run.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->
witness_storage_cache finish bs ws item ->
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest finish ws bs lo hi) ->
witness_older_frame start s finish bs ->
child_prepare_exit false s finish t (ValWord child) ->
exists post,reached process_child_tail s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\witness_storage_cache post bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest post ws bs lo hi) /\
witness_older_frame start s post bs).
{ intros finish Domain Byte Own Preserve Older (post & At & Eq & Ret).
exists post;split;[exact At|split;[exact Ret|split]].
- apply(witness_cache_frame_data finish post bs ws item);[| |exact(f_equal fst Eq)|exact(f_equal snd Eq)|exact Own].
+ rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
+ rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
- split.
+ intros lo hi Forest.
apply(protected_witness_forest_frame finish post ws bs lo hi (Preserve lo hi Forest)).
* rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
* intros a Low High;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity.
+ refine(witness_older_frame_trans start s finish post bs Older _).
apply(witness_older_frame_words start finish post bs).
* rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
* rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
* intros a _ _;exact(f_equal(fun x=>fst x a) Eq). }
destruct(opened_dispatch_witness_cache s t child msg te bs pl rows n bo arr tx log builder fence first ws item
Ms Layout Link Empty Input Warm Group Cache Run)as[Skip|(raised & dispatch & ended & finish & rv & Path & Eval & (Exit & Outcome) &
Data & Cached & Active & Args & Handle & Ev & Slot & depth & Prep & ToDepth & Prefix & At & DispatchData)].
- right;exact(Ready s eq_refl eq_refl Cache (fun _ _ F=>F)
(witness_older_frame_state start s s bs eq_refl) Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Record);
[lia|reflexivity|lia|reflexivity]. }
assert(U:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Root Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Layout ToDepth Prefix At).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_keeps_older_workspace input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr
tx log builder msg fence first D Sys Site Prior Saved Time Cells Record Slot Handle Args Active Order Floor Ord Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (dispatch_body,dispatch)
(proj1 Md) preparation_dispatch_keeps_ws _ _ Eval)as Name.
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory ended a=memory dispatch a).
{ intros a A Bound;apply Keep.
destruct Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
split;[lia|split;[exact Bound|exists nib;split;[exact Startup|lia]]]. }
pose proof(witness_cache_word_frame dispatch ended bs bs ws item Cached (N.le_refl _) Dom Byte Name Words)as End.
apply(Ready finish).
+ exact(eq_trans(f_equal (@memaddrs _ _) Data)
(eq_trans Dom (eq_trans (proj2 Md)(eq_sym(proj2 Ms))))).
+ exact(eq_trans(f_equal (@be _ _) Data)(eq_trans Byte (reached_byte_order _ _ _ _ Path))).
+ exact(witness_cache_state_frame ended finish bs ws item Data End).
+ intros lo hi Forest.
apply(witness_forest_state_frame ended finish ws bs lo hi Data).
refine(protected_witness_forest_frame dispatch ended ws bs lo hi _ Name Words).
apply(protected_witness_forest_frame s dispatch ws bs lo hi Forest).
* rewrite(f_equal snd DispatchData:globals dispatch=globals s);reflexivity.
* intros a Low High;rewrite(f_equal fst DispatchData:memory dispatch=memory s);reflexivity.
+ assert(PrefixFrame:witness_older_frame start s dispatch bs).
{ split;[rewrite(proj2 Md),(proj2 Ms);reflexivity|split;[exact(reached_byte_order _ _ _ _ Path)|]].
intros a _;exact(f_equal(fun x=>fst x a)DispatchData). }
refine(witness_older_frame_trans start s dispatch finish bs PrefixFrame _).
refine(witness_older_frame_trans start dispatch ended finish bs _
(witness_older_frame_state start ended finish bs Data)).
exact(conj Dom(conj Byte Keep)).
+ exact Exit.
Qed.
End Qz26e6.

Module Qz26e7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qz1f38 Qz26e1 Qzcc1 Qzcb8 Qz3 Qz17c Qzcc3 Qz6ad Qz11cd Qze47 Qze0 Qz1da Qz5d5 Qz26e2 Qz26e6 Qzc3e Qze1 Qz81 Qz8b8 Qz11c8 Qz54 Qz321 Qz3b4 Qze3 Qz5 Qz1e Qzccc Qze30 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate.

Local Example child_tail_keeps_bs:
keeps_key(strlit "bs")after_init_name process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem placed_cache_launch input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists beacon first ws bs lo hi,
reached Qz1e.entry_call start beacon_call_site beacon /\
reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame beacon /\
(first=sys \/after_system_return beacon_args beacon after_beacon first sys) /\
initialized_witness_bounds lo hi /\witness_cache_after_workspaces start ws /\
forall selected,reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)selected ->
state_frame selected=state_frame beacon ->
forall fin ret,lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists after last child,
reached (function_body guestFn_process_unchecked_system_transaction)selected process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),last) /\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\
exists finish,journal_child_exit true after finish last(ValWord child)) \/
exists launch launched item,reached process_child_tail after process_launch_tail launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\
hi<=w2n ws /\w2n bs<=scratchStart /\lower<=clock launch /\
FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\
witness_storage_cache launch bs ws item /\protected_witness_forest launch ws bs lo hi /\
cache_placed launch ws bs).
Proof.
intros D start Site Cut Prior Saved.
destruct(placed_cache_opened input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon & first & ws & bs & lo & hi & Beacon & First & Frame & Choice & SourceLow & Workspaces & Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)
as(en & after & last & child & msg & te & tx & log & builder & pl & rows & n & bo & arr & item & fence & head &
Entry & At & Ret & Child & Msg & Layout & Packet & Link & Empty & Group & Inputs & Warm & Order & Floor & Cache & Forest & Placed).
pose proof(reached_trans _ _ _ _ _ _ Entry At)as Tail.
pose proof(reached_return_time _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(returning_preparation_witness_cache input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item
D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)
as[Fail|(post & Prepared & Finishes & Cached & Protect & OlderPrep)].
- now left.
- right.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)
as(launch & launched & Path & Launch & _ & RunLaunch).
assert(ReachPost:reached Qz1e.entry_call start prepared post)
by(exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp & Heap & Fit & Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(snapshot_launch_keeps_witness_cache input ctxt s0 k lower post launch bs ws item
D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache & Keeps & OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _
(path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Reach Tail)) child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
exact(older_cache_placed start after launch ws bs item Workspaces Cache Placed
(witness_older_frame_trans start after post launch bs OlderPrep OlderLaunch)).
Qed.
End Qz26e7.

Module Qz26e8.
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
Import Qze63 Qzd78 Qz3c9 Qz1af Qz4a Qzde Qz8af Qzd65 Qz2b5 Qz8b1 Qz3de Qz2c2 Qz3c8 Qze64 Qze5c Qz26e2 Qz11ce Qzc0d Qz18 Qz1e Qz321 Qze0 Qze3 Qz55 Qz5d5 Qz31b Qz1da Qz1c6 Qz5 Qz3 Qz2ac Qze1 Qz81 Qz54 Qz23.
Import Qzc3e Qz26dc Qze30.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.

Local Example exception_keeps_ws:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "ws"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem quiet_start_keeps_witness_cache {F}(s t:state 64 F) child rec ret bs ws item:
mapped s ->empty_word s ->active_child s child ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
quiet_system_message s child ->w2n bs<=scratchStart ->
witness_storage_cache s bs ws item ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
witness_storage_cache t bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest t ws bs lo hi) /\
(forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros Map Empty Active Cur Frame Floor Gap Quiet Bound Cache Run.
destruct(quiet_start_keys s t child rec ret [strlit "ws"] exception_keeps_ws Map
Empty Active Cur Frame Gap Quiet Run)as(Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Words:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Older;apply Keep.
pose proof Frame as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
split.
- intros i In Eq.
assert(i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Older by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite frame_slot_offset in Older by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- exact(witness_cache_word_frame s t bs bs ws item Cache (N.le_refl _) Domain Byte
(Keys _ (or_introl eq_refl)) (fun a _=>Words a)).
- split;[|exact Words].
intros lo hi Forest;exact(protected_witness_forest_frame s t ws bs lo hi Forest
(Keys _ (or_introl eq_refl))(fun a _=>Words a)).
Qed.

Theorem quiet_launch_driver_witness_cache input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
quiet_system_message s child ->w2n bs<=scratchStart ->
witness_storage_cache s bs ws item ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached process_launch_tail s (function_body guestFn_frame_start)en /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail s driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
active_message_tables head bs pl rows n bo arr tx log builder msg fence first /\
witness_storage_cache head bs ws item /\
(forall lo hi,protected_witness_forest s ws bs lo hi ->protected_witness_forest head ws bs lo hi) /\
witness_older_frame start s head bs.
Proof.
intros D start Prior Saved Site Time Active Tables Quiet Bound Cache Run.
destruct(launch_driver_table_path input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first
D Prior Saved Site Time Active Tables Run)
as(en & mid & rv & head & last & out & Entry & Start & Body & Driver & Head & Drive & End & Live).
destruct(initialized_launch_record input ctxt s0 k lower s child D Prior Saved Site Time Active)
as(rec & Frame & Cur & Floor & Gap).
assert(Map:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ _ D)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Entry)as At.
assert(Empty:empty_word en).
{ exact(installed_frame_words input ctxt s0 k Qz1e.entry_call (function_body guestFn_frame_start)en
(strlit "evm_empty") D At ltac:(cbn;auto)). }
pose proof(f_equal (@globals _ _) Start:globals en=globals s)as Gl.
assert(Ev:active_child en child)by(unfold active_child;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite Start).
destruct(quiet_start_keeps_witness_cache en mid child rec rv bs ws item
(path_mapped _ _ _ _ Map At) Empty Ev Rec Frame Floor Gap Q Bound
(witness_cache_state_frame s en bs ws item Start Cache) Body)as(Cached & Preserve & Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|
split;[exact Drive|split;[exact End|split;[exact(Live Quiet)|]]]]]].
split;[exact(witness_cache_state_frame mid head bs ws item Head Cached)|].
split.
- intros lo hi Forest.
apply(witness_forest_state_frame mid head ws bs lo hi Head),Preserve.
exact(witness_forest_state_frame s en ws bs lo hi Start Forest).
- destruct(evaluate_invariants _ _ _ _ Body)as(Domain & _ & Byte & _).
refine(witness_older_frame_trans start s en head bs (witness_older_frame_state start s en bs Start) _).
exact(witness_older_frame_trans start en mid head bs
(witness_older_frame_words start en mid bs Domain Byte(fun a _=>Words a))
(witness_older_frame_state start mid head bs Head)).
Qed.
End Qz26e8.

Module Qz26e9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz142d Qz13d0 Qz13d3 Qz327 Qz318 Qz32b Qz321 Qz26e8 Qz876 Qzc3e Qz1e Qz81 Qze1 Qze3 Qz5d5 Qz31b Qzd65 Qzd4 Qzc0d Qz1da Qz54 Qz5 Qz3 Qzd78 Qz8b1 Qze30.

Open Scope N_scope.

Local Definition outside_launch f:=outside_driver f || bool_decide(f=strlit "run_frames").

Local Example system_launch_site_is_unique:
forallb(excluded_entry at_start_tail outside_launch)(functions guestAst)=true /\
forallb(excluded_entry (fun q=>negb(separated at_start_tail outside_launch q))
(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated at_start_tail outside_launch q))
(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem unique_system_launch {F}(sys s t:state 64 F):
code sys=guest_table ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail s ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail t ->s=t.
Proof.
destruct system_launch_site_is_unique as(A & B & C).
exact(unique_system_site_outside outside_launch at_start_tail process_launch_tail sys s t A B C eq_refl).
Qed.

Theorem matched_quiet_driver_witness_forest input ctxt s0 k sys original launch launched
lower child bs pl rows n bo arr tx log builder msg fence first ws item lo hi:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail original ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail launch ->
lower<=clock original ->evaluate(process_launch_tail,original)=(Some(panSem.Return(ValWord child)),launched) ->
witness_storage_cache original bs ws item ->protected_witness_forest original ws bs lo hi ->
active_child launch child ->active_message_tables launch bs pl rows n bo arr tx log builder msg fence first ->
quiet_system_message launch child ->w2n bs<=scratchStart ->
exists head last out,
reached process_launch_tail launch driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\
state_frame launched=state_frame last /\
active_message_tables head bs pl rows n bo arr tx log builder msg fence first /\
witness_storage_cache head bs ws item /\protected_witness_forest head ws bs lo hi /\
witness_older_frame start launch head bs.
Proof.
intros D start Prior Saved Sys Original At Time Run Cache Forest Active Tables Quiet Bound.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ _ _ D). }
pose proof(unique_system_launch sys original launch (path_code _ _ C _ _ Sys)Original At)as Same.
subst original.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Visit.
destruct(quiet_launch_driver_witness_cache input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log builder msg fence first ws item
D Prior Saved Visit Time Active Tables Quiet Bound Cache Run)
as(en & mid & rv & head & last & out & _ & _ & Reach & Driver & Frame & Group & Cached & Protect & Older).
exists head,last,out;exact(conj Reach(conj Driver(conj Frame(conj Group(conj Cached(conj(Protect lo hi Forest)Older)))))).
Qed.
End Qz26e9.

Module Qz26ea.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qz3b4 Qz81 Qz330 Qz5 Qz3 Qz32b Qz329 Qze1 Qze3 Qz13d3 Qz318 Qz44a Qz1da.
Lemma child_tail_preparation_site {F}(s:state 64 F):
reached process_child_tail s preparation s.
Proof.
change(reached(Seq Skip(Seq preparation prepared))s preparation s).
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.

Example preparation_excludes_prepared:excludes_site prepared_mark outside_preparation preparation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma reached_prepared_normal {F}(en post:state 64 F):
code en=guest_table ->reached process_child_tail en prepared post ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(Bad & _)|(q & u & Step & Rest)];[discriminate Bad|].
change(child_run(Seq panLang.Skip(Seq preparation prepared))en q u)in Step;destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & Skip)].
{ destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(q & u & Bad & _)];[discriminate Bad|inversion Bad]. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(q & u & Edge & Fin)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Run)];[|now exists u].
pose proof(excluded_reach prepared_mark outside_preparation (proj1 prepared_unique_tables) preparation en prepared post C preparation_excludes_prepared Fin)as Bad;discriminate Bad.
Qed.
End Qz26ea.

Module Qz26eb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qzd65 Qz1f38 Qz26e7 Qz26e1 Qzcb8 Qzc3f Qz3 Qzd62 Qz8b1 Qz11cd Qz26e9 Qz1da Qz5d5 Qzd78 Qze25 Qze1 Qz26ea Qz81 Qz8b8 Qz11c8 Qz54 Qz3ab Qzd66 Qz321 Qz3b4 Qze3 Qz5 Qz1e Qz1400 Qz142d Qz13d3 Qzc0d.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem placed_cache_quiet_head input ctxt s0 k lower b first fin rv
after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->
reached beacon_call_site b body first ->state_frame first=state_frame b ->
lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->
reached body first process_child_tail after ->reached process_child_tail after prepared post ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->
reached process_launch_tail launch driver head ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->
active_child launch child ->quiet_system_message launch child ->
message_tables_owning launch bs tx msg fence tab
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence tab)packet stop) ->
exists ws lo hi item,
initialized_witness_bounds lo hi /\witness_cache_after_workspaces start ws /\
lower<=clock head /\w2n bs<=scratchStart /\
witness_storage_cache head bs ws item /\block_witness_forest head ws bs lo hi /\
cache_placed head ws bs.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(placed_cache_launch input ctxt s0 k first lower D Sys Early Prior Saved)
as(beacon & entry & ws & block & lo & hi & Visit & Site & InitFrame & Choice & Base & Workspace & FromEntry).
pose proof(unique_beacon_call_state start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other & tailfin & frame & Other & Tail & Cases).
assert(other=after).
{ apply(unique_system_preparation first other after Cfirst).
- exact(reached_trans _ _ _ _ _ _ Other(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ At(child_tail_preparation_site after)). }
subst other.
destruct Cases as[(Raised & finish & Exit)|(original & launched & item & Orig & Returns & End & Limit & Before & Bs & Cache & Forest & Placed)].
{ destruct(reached_prepared_normal after post (path_code _ _ Cfirst _ _ At)Prepared)as(mid & Normal).
congruence. }
pose proof(reached_trans _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(reached_trans _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(unique_system_launch first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp & old & fresh & warm & Ptr & Align & Fit & BsBefore & TxBefore & Fence & Msg & Arr & Slot & _).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:active_message_tables launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(narrow_message_tables launch bs tx msg fence tab _
(message_table_regions bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W) Own). }
assert(PriorPlus:unpaired_releases_from Qz1e.entry_call start(lower+1))
by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:saved_pair_words Qz1e.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(matched_quiet_driver_witness_forest input ctxt s0 k first launch launch launched_child
lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt
Before RunLaunch Cache Forest Child Active Quiet Limit)
as(driver_entry & final & value & DriverAt & Exec & Same & Tables & Cached & Protected & Older).
assert(driver_entry=head).
{ apply(unique_system_driver first driver_entry head Cfirst).
- exact(reached_trans _ _ _ _ _ _ LaunchAt DriverAt).
- exact(reached_trans _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h & ls & fs & ws' & Heap & _ & Max & Block & Tx & Gap & Message & Table & Key & _).
assert(Alloc:allocated_through(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
pose proof(older_cache_placed start launch head ws bs item Workspace Cache Placed Older)as AtHead.
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit
(conj Cached(conj (conj Key(conj Alloc(conj Protected End)))AtHead)))))).
Qed.
End Qz26eb.

Module Qz26ec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz2c Qz1395 Qzf0d Qz5 Qz159.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Import panLang.
Import finite_map alist.
Import extra.
Import asm.
Import Base.
Import panSem.
Import panProps.
Import list.
Import pan_commonProps.
Import lemmas.
Import alignment.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import Permutation.
(* Sources separated from the live runtime layout are apart from every runtime group table of any state with the same memory. *)
Lemma runtime_combine {F}(t:state 64 F)bs tx msg fence first (owns X Y:word 64->N->Prop):
runtime_tables_owning t bs tx msg fence first (fun p k=>owns p k \/X p k) ->
runtime_tables_owning t bs tx msg fence first Y ->
runtime_tables_owning t bs tx msg fence first (fun p k=>owns p k \/(X p k \/Y p k)).
Proof.
intros(hq & old2 & fresh2 & warm2 & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl2 & Tr2 & Wa2 & G2 & ND & Bounds)
(hp & old & fresh & warm & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & BlT & TrT & WaT & GT & _ & Fit).
assert(Eo:old2=old).
{ apply(reusable_bound_rows_agree t hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(reusable_bound_rows_agree t hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(reusable_bound_rows_agree t hq hp msg _ _ _ Wa2 WaT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
exists hq,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G2)]|split;[exact ND|]].
- intros r I;destruct(proj1 G2 r I)as(R & Ap);split;[exact R|].
intros b len c k[O|[S|Z]]J.
+ exact(Ap b len c k(or_introl O)J).
+ exact(Ap b len c k(or_intror S)J).
+ exact(proj2(proj1 GT r I)b len c k Z J).
- intros b len [O|[S|Z]];[exact(Bounds b len(or_introl O))|exact(Bounds b len(or_intror S))|].
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact(Fit b len Z).
Qed.

Lemma runtime_subset {F}(s:state 64 F)bs tx msg fence first (owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first X ->
(forall p k,owns p k ->X p k) ->runtime_tables_owning s bs tx msg fence first owns.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds) Sub.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P;exact(Ap b k c l(Sub b k O)P)].
Qed.
End Qz26ec.

Module Qz26ed.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc09 Qz2697 Qz1f31 Qz3 Qz17d3 Qz1 Qz170d Qz18 Qz673 Qz5 Qz670 Qzc08 Qz10ed Qz159 Qzc06 Qz11c5 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* A writer either reuses the original array or starts its replacement
   at the current heap frontier. Only the latter extends the footprint. *)
Theorem scan_cache_setter_origin {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
sourceBase<=w2n ws ->witness_storage_cache s hp ws item ->apart_from owns item ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32 (witness_cache_regions ws owns) key ->
has_word s(strlit "t")(table_address item) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
witness_storage_cache t stop ws(replace_arrays item arrays) /\apart_from owns(replace_arrays item arrays) /\
(replace_arrays item arrays=item \/w2n hp<=w2n(array_keys arrays)) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low C Away Bounds Query T K V Run.
destruct(witness_cache_setter_retains_regions s t hp ws item owns key value ret M H A Limit Low C Away Bounds Query T K V Run)
as(stop & arrays & Ptr & Align & Span & Final & Sep & Keep).
exists stop,arrays;refine(conj Ptr(conj Align(conj Span(conj Final(conj Sep(conj _ Keep)))))).
destruct C as(_ & _ & Width & Older & Ready).
destruct Final as(_ & _ & _ & _ & New).
refine(setter_array_origin s t hp stop item (replace_arrays item arrays)(witness_cache_regions ws owns)key value ret
Ready New eq_refl _ _ _ _ H A Limit M T K V Run).
- intros b len c n [(-> & ->)|Own] Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(instance_span s hp item _ _ Ready Seg));lia.
- intros b len [(-> & ->)|Own];[|exact(Bounds b len Own)].
pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl)))).
unfold sourceBase in Low;lia.
- rewrite Width;exact(proj2 Query).
- rewrite Width;exact(proj1 Query).
Qed.

Lemma scan_cache_relocated {F}(s t:state 64 F)hp top pl bs msg (X:word 64->N->Prop) item q:
heap_ptr_at s hp ->heap_ptr_at t top ->w2n msg+176<=w2n hp ->
instance_ready t top q ->table_address q=table_address item ->
(q=item \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
cache_locations pl bs msg item ->(forall b len,scan_high_arrays msg item b len ->X b len) ->
cache_locations pl bs msg q /\forall b len,scan_high_arrays msg q b len ->read_mark_regions s t X b len.
Proof.
intros H P M Ready Addr Shift Loc Old.
split.
- intros b len J;destruct(relocated_index_segment t hp top item q b len Ready Addr Shift J)as[Was|New];[exact(Loc b len Was)|right;lia].
- intros b len (J & L);destruct(relocated_index_segment t hp top item q b len Ready Addr Shift J)as[Was|New].
+ left;exact(Old b len(conj Was L)).
+ right;destruct Ready as(Base & _ & Wide & Live).
destruct(table_contents_segments t top _ _ _ _ Live Base Wide b len J)as(A & B & C).
split;[exact A|split;[exact B|split;intros h Ph;unfold heap_ptr_at in *;[rewrite H in Ph|rewrite P in Ph];now injection Ph as <-]].
Qed.
End Qz26ed.

Module Qz26ee.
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
Import ZArith.

Import Classical.

Import alignment.
Import Qz1c6 Qz26ed Qz123d Qz3 Qz1 Qzfbb Qz1388 Qz18 Qz673 Qz1000 Qz887 Qz1c06 Qz55 Qz150f Qz5 Qz670 Qzc08 Qz159 Qzc06 Qz63 Qz11c1 Qz11c5 Qz4f Qzc0d Qz20e9.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Retain the identity of the old array on the hit and in-place paths.
   The growth frontier is measured before the public decoder. *)
Theorem scan_trie_origin {F}(e t:state 64 F) root hp fp sp ws item owns v:
mapped e ->has_word e(strlit "root")root ->witness_storage_cache e hp ws item ->arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->sourceBase<=w2n ws ->apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owned_query 32(witness_cache_regions ws owns)root ->
evaluate(function_body guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
exists top next,heap_ptr_at t top /\w2n hp<=w2n top<=w2n heap_limit /\witness_storage_cache t top ws next /\
table_address next=table_address item /\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec & Tset & Rget).
unfold guestFn_ws_storage_trie in Run;cbn[function_body]in Run.
destruct(dec_peel _ _ _ _ e t _ Run ltac:(discriminate))as(val & u & Ev & _ & Run1 & Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as <-.
set(e1:=set_var(strlit "t")(ValWord(table_address item))e)in *.
destruct(returning_local_binding _ _ _ _ _ e1 u v Run1)as(b1 & ls1 & rt1 & mv & mid & last & En1 & G1 & Edge1 & Tail1 & Eu).
destruct(Qz1388.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Mn1:memory_globals n1=memory_globals e)by(unfold n1,memory_globals;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=guest_table)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1 & _ & Bu1 & _).
subst t u;exists hp,item.
assert(G:globals u1=globals e)by exact(f_equal snd(eq_trans Du Mn1)).
split;[unfold heap_ptr_at;cbn;rewrite G;exact(proj1 P)|split;[lia|split;[|auto]]].
apply(cache_transfer e _ hp ws item);[unfold memory_globals in *;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Cache].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _ |-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as <-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(returning_local_binding _ _ _ _ _ n1 last v Tail1)as(b2 & ls2 & rt2 & nv & mid2 & last2 & En2 & G2 & Edge2 & Tail2 & Elast).
destruct(checked_scalar_call_argument n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2 & Eb2 & _ & _);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in *.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:arena_pointers e2 hp fp sp)by(unfold arena_pointers in *;rewrite Ge2;exact P).
assert(Cache2:witness_storage_cache e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(decoder_retains_witness_cache e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop & Pstop & Span & CacheM).
destruct(public_decoder_heap_aligned e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' & Pstop' & Al & _).
assert(Es:stop'=stop)by(unfold heap_ptr_at in *;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(mapped_preserved _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in * end.
assert(Cn2:code n2=guest_table)by exact(proj1 Mm2).
pose proof(fun Hf=>returning_sequence _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3 & Dc & Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & Eu3).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot & Eb3 & Eot & Hot);subst b3.
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok & _ & Eok & Hok).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov & _ & _ & Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(table_address item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as <-;injection Eok as <-.
set(e3:=set_locals ls3(dec_clock n2))in *.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:witness_storage_cache e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:heap_ptr_at e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop)
by(intros b len Ob;destruct(Bound b len Ob)as(X1 & X2 & X3);repeat split;lia).
destruct(scan_cache_setter_origin e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)
as(stop3 & arrays & P3' & Al3 & Span3 & CacheZ & ApZ & Origin & KeepZ).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(mapped_preserved _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1 & _ & Br1 & _).
subst t u last u3.
exists stop3,(replace_arrays item arrays).
assert(G:globals last2=globals z3)by exact(f_equal snd Dr).
split;[unfold heap_ptr_at;cbn;rewrite G;exact P3'|split;[lia|split]].
+ apply(cache_transfer z3 _ stop3 ws (replace_arrays item arrays));[unfold memory_globals in *;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|exact CacheZ].
+ split;[reflexivity|destruct Origin as[E0|L];[now left|right;change(w2n hp<=w2n(array_keys arrays));lia]].
Qed.
End Qz26ee.

Module Qz26ef.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qzc09 Qz662 Qz20f0 Qz1f32 Qz1f38 Qz20f6 Qz2697 Qz26ed Qz26ee Qz1eea Qz1f31 Qz20f5 Qz20eb Qz20ef Qz20da Qz20ee Qz20ea Qzc3f Qz3 Qz17d3 Qz1 Qz450 Qz44f Qz23 Qz170d Qze2e Qz41a Qz18 Qz2ac Qz5d5 Qz5f7 Qz673 Qz20e8 Qzc3d Qz1067 Qz81 Qz11c8 Qz54 Qz150f Qze3 Qz5 Qz670 Qzc08 Qz1e Qz1073 Qz11d0 Qz17e9 Qz1d13 Qz159 Qzc06 Qz63 Qz11c5 Qz4f Qzc0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem scan_trie_window {F}(e t:state 64 F)root hp fp sp ws item (owns:word 64->N->Prop) v:
mapped e ->has_word e(strlit "root")root ->witness_storage_cache e hp ws item ->
arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
w2n hp<=w2n heap_limit ->sourceBase<=w2n ws ->
apart_from owns item ->(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
88<=w2n root ->w2n root+32<=w2n ws ->
evaluate(cache_body,e)=(Some(panSem.Return v),t) ->
exists top next,heap_ptr_at t top /\w2n hp<=w2n top<=w2n heap_limit /\witness_storage_cache t top ws next /\
table_address next=table_address item /\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M R C A O Lim Low Sep Bounds L U Run.
set(X:=fun (b:word 64) len=>owns b len \/ (b=n2w 88 /\len=w2n ws+40-88)).
pose proof C as(_ & _ & _ & Before & Ready).
assert(Apart:apart_from X item).
{ intros b len c k [I|(-> & ->)] Sg;[exact(Sep b len c k I Sg)|].
left;pose proof(proj1(instance_span e hp item c k Ready Sg));change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [I|(-> & ->)];[exact(Bounds b len I)|].
pose proof(proj2(instance_span e hp item _ _ Ready (or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
(* A final unaligned query word can extend into the read-only ws
      header. Its full extent is still below the first cache segment. *)
assert(Query:owned_query 32 (witness_cache_regions ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a (j & J & ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;right;split;reflexivity|].
unfold contained_word;rewrite(query_cell_address root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod (w2n root+j)8 ltac:(discriminate));lia. }
exact(scan_trie_origin e t root hp fp sp ws item X v M R C A O Lim Low Apart Valid Query Run).
Qed.

Theorem scan_reader_origin input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys cache_reader_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
published_witness_forest s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
evaluate(cache_reader_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\table_address next=table_address item /\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(trie_route s t ret (proj1 Ms) Run)as(x & z & v & Read & Frame & Get & Cases).
assert(H:heap_ptr_at x hp)by(change(heap_ptr_at(state_frame x)hp);rewrite Frame;exact(proj1 A)).
destruct(returning_account_witness_keeps_storage_cache_sr input ctxt s0 k sys x z lower hp hp ws item v D Sys
(reached_trans _ _ _ _ _ _ At Read) U P H (conj(N.le_refl _)(proj1(proj2 O))) Work (witness_cache_frame_eq s x hp ws item Frame WC) Get
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Read Run Get)))as(h & Hz & Bz & Cz & _).
destruct Cases as[Done|(e & y & u & last & out & Into & Entry & Call & Site & Next & Body & Exit)].
- exists h,item;split;[change(heap_ptr_at(state_frame t)h);rewrite Done;exact Hz|exact(conj(witness_cache_frame_eq z t h ws item Done Cz)(conj eq_refl(or_introl eq_refl)))].
- assert(Ae:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M (declaration_base _ _ _ D) U P _ (reached_trans _ _ _ _ _ _ Root Into) _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _ (trie_child_clock _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_ & _ & _ & Weak & Ready).
pose proof(proj2(instance_span s hp item _ _ Ready (or_introl(conj eq_refl eq_refl))));lia. }
assert(He:heap_ptr_at e h)by(change(heap_ptr_at(state_frame e)h);rewrite Entry;exact Hz).
destruct Ae as(h0 & f & p & Ar & Ord).
assert(h0=h)by(unfold heap_ptr_at in He;unfold arena_pointers in Ar;rewrite He in Ar;destruct Ar as[P0 _];now injection P0);subst h0.
pose proof(published_account_leaf_interval s hp ws nib lo hi Ms (proj1 A)
(proj1(proj2 O)) Layout Forest (proj1 Work) Nib Room)as Leaf.
destruct(trie_root_window s e hp fp sp lo hi ws empty code_hash Ms A O ltac:(lia)
Default Hash Leaf Lo Hi EL EH Into)as(rootKey & R & L & U0).
assert(Low:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
destruct(scan_trie_window e y rootKey h f p ws item (fun _ _=>False) out (path_mapped _ _ _ _ Ms Into) R
(witness_cache_frame_eq z e h ws item Entry Cz) Ar Ord (proj1(proj2 Ord)) Low
ltac:(intros b len d size I;contradiction) ltac:(intros b len I;contradiction) L U0 Call)
as(top & next & Hy & Grow & Cy & Addr & Shift).
assert(Hu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Next;exact Hy).
destruct(trie_tail input ctxt s0 k sys u last lower top ws next ret D Sys (reached_trans _ _ _ _ _ _ At Site) U P Work Hu (proj2 Grow)(witness_cache_frame_eq y u top ws next Next Cy) Body
(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Site Run Body)))as(fin & Hf & Cf).
exists fin,next;split;[change(heap_ptr_at(state_frame t)fin);rewrite Exit;exact Hf|refine(conj(witness_cache_frame_eq last t fin ws next Exit Cf)(conj Addr _))].
destruct Shift as[Eq|Above];[now left|right;lia].
Qed.

Theorem after_mark_origin input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
reader_ready s ws ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\table_address next=table_address item /\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work H WC ((h & fp & sp & A & O) & Layout & lo & hi & empty & code_hash & Forest & Default & Hash & Lo & Hi & EL & EH) Run Time.
unfold heap_ptr_at in H.
assert(Same:h=hp)by(unfold arena_pointers in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_ & _ & _ & nib & K & Room).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark s D Sys At)as Eq.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)as(b & ls & rt & v & z & last & En & Get & Edge & Tail & Exit).
assert(Decl:FLOOKUP guest_table(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(cache_reader_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & L & _);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in *.
assert(Path:reached after_storage_mark s cache_reader_body e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(trie_child_clock _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:published_witness_forest e ws lo hi).
{ apply(published_witness_forest_frame s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(scan_reader_origin input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys
(reached_trans _ _ _ _ _ _ At Path) U P Work (witness_cache_frame_eq s e hp ws item eq_refl WC) A O Layout Fe
(eq_trans Eq K) Room Default Hash Lo Hi EL EH Get Cut)as(top & next & Ptr & Ready & Away).
assert(Frame:state_frame t=state_frame z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;reflexivity. }
exists top,next;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Ptr|exact(conj(witness_cache_frame_eq z t top ws next Frame Ready)Away)].
Qed.

Theorem scan_cache_miss input ctxt s0 k sys s t lower hp ws item ret pl bs msg (X:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s hp ->witness_storage_cache s hp ws item ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n hp<=w2n heap_limit ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
cache_placed s ws bs ->cache_locations pl bs msg item ->
(forall b len,scan_high_arrays msg item b len ->X b len) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
cache_placed t ws bs /\
exists top next,heap_ptr_at t top /\witness_storage_cache t top ws next /\
cache_locations pl bs msg next /\cache_carry hp item next /\
forall b len,scan_high_arrays msg next b len ->read_mark_regions s t X b len.
Proof.
intros D start main Sys At U P Work H Ready Bs Limit PW BM Fit Placed Loc Old Run Time.
pose proof Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
assert(Block:Qzc3f.block_witness_forest s ws bs beg last).
{ refine(forest_graph_frame s s ws bs beg last bound kinds live child Graph Bs _ (proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(system_reader_ready input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work
(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)) Min Block)as Reader.
split.
- exact(proj1(after_mark_cache_placement input ctxt s0 k sys s t lower hp ws item (fun _ _=>False) ret pl bs msg D Sys At U P Work
H Ready Limit PW BM Fit Placed Loc Reader ltac:(intros b len d size I;contradiction) ltac:(intros b len I;contradiction) Run Time)).
- destruct(after_mark_origin input ctxt s0 k sys s t lower hp ws item ret D Sys At U P Work H Ready Reader Run Time)
as(top & next & Ptr & New & Addr & Shift).
pose proof New as(_ & _ & _ & _ & Live).
destruct(scan_cache_relocated s t hp top pl bs msg X item next H Ptr Fit Live Addr Shift Loc Old)as(L & Keep).
exists top,next;refine(conj Ptr(conj New(conj L(conj _ Keep)))).
intros Y Away Bounds b len c w J Seg.
destruct(relocated_index_segment t hp top item next c w Live Addr Shift Seg)as[Was|After].
+ exact(Away b len c w J Was).
+ left;pose proof(Bounds b len J);lia.
Qed.
End Qz26ef.

Module Qz26f0.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz111f Qz11b8 Qz6aa Qz107e Qz1180 Qz116d Qzd4 Qz11b7 Qz11b3 Qzed2 Qz1801 Qz1783 Qz1055 Qz670 Qzc08 Qz17e7 Qz17a4 Qz17cf Qz17dd Qz17cd Qz17ce Qz159 Qzd60 Qz10e4.
Open Scope N_scope.

Import panLang.
(* Select one actual directory. Unrelated ghost records from other
   valid catalogs do not describe the reads of this invocation. *)
Definition private_scan_frame {F}(en:state 64 F)hp (bs:word 64) buf dir packet X r ix item:Prop:=
exists origin registry R ks ns ord half parts records zones,
let kept:=storage_index_private_reads en hp dir registry R ks ns ord half parts records zones in
xgroup_inv X origin en hp registry R packet /\private_storage_apart registry R records zones /\
catalog_directory en hp dir parts records zones /\sourceBase<=w2n dir /\
accounts_at en hp dir(prot_regions registry R X)(acc_vals registry)ks ns ord half /\
(forall b len,instance_segments ix b len ->catalog_protected_region parts records zones b len) /\
apart_from kept r /\apart_from kept item /\
forall b len,kept b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b /\segment_apart b len buf 64.

Definition cache_directory_packet {F}(en:state 64 F)hp (bs:word 64) buf dir packet X r item:Prop:=
forall ix,FLOOKUP(globals en)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready en hp ix ->private_scan_frame en hp bs buf dir packet X r ix item.

Definition cache_registered {F}(en:state 64 F)(bs:word 64) dir packet X item hp parts records zones:=
indexed_storage_scan_ownership X en dir packet hp parts records zones /\
forall p k,instance_segments item p k ->
w2n p+k<=w2n bs \/ (X p k /\catalog_protected_region parts records zones p k).

Theorem cache_private_frame {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X r item:
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (cache_registered en bs dir packet X item) ->
account_scan_workspace en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
88<=w2n bs ->heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
cache_directory_packet en hp bs buf dir packet X r item.
Proof.
intros (Runtime & h & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & ((origin & registry & R & Group & Accounts & Private) & st & Named & SizeSt & ProtectedSt) & Safe) & IX)
(_ & Xbuf & Prefix & Index & _) Bound End BsLow Ptr (_ & (_ & Field) & _ & _ & _ & Re & _) x Nx Rx.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(st=x)by(apply(reusable_address_unique en hp hp st x(fresh_instance_is_reusable en hp st(proj1 ProtectedSt))(fresh_instance_is_reusable en hp x Rx));rewrite Nx in Named;now injection Named);subst st.
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table B Member)as(xs & row & ys & Eq & Slot & W & Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:catalog_address_floor dir records zones(w2n bs)).
{ destruct Floor as(D & Rec & Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:catalog_protected_region parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).

pose proof(proj2 Slot)as V;change(gas_cell en bs 72=Word(table_address row))in V.
assert(row=r)by(apply(reusable_address_unique en hp hp row r(fresh_instance_is_reusable en hp row RR)Re);congruence);subst r.
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj(proj2 ProtectedSt)_)))))).
assert(Low:forall b len,storage_index_private_reads en hp dir registry R ks ns ord half parts records zones b len ->w2n bs<=w2n b).
{ intros b len Kept;exact(storage_private_reads_floor X origin en hp dir registry R ks ns ord half parts records zones packet (w2n bs)(w2n arr+128-88) Group AT Dir Lo Prefix ltac:(lia) b len Kept). }
split.
- intros b len p size Kept Piece.
exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir
(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- split.
+ intros b len p size Kept Piece;destruct(Safe p size Piece)as[Early|(Xp & Prot)].
* right;specialize(Low b len Kept);lia.
* exact(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir Xp Prot b len Kept).
+ intros b len Kept;destruct(storage_private_reads_bounds X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L & Size & Last).
exact(conj L(conj Size(conj Last(conj(Low b len Kept)(storage_private_reads_apart X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept))))).
Qed.
End Qz26f0.

Module Qz26f1.
Import Qz15c5 Qz1321.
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
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz8b7 Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Import Qz17e7 Qz171d Qz17e4 Qz17e2 Qz8c.
Import Qzc06.
Import Qz1051 Qz11bd Qz6a8 Qz1815 Qz1055 Qz17d3 Qz17c Qz1101.
Import Qz1816 Qz17d8.
Lemma storage_peer_region_cases {F}(s:state 64 F)bs tx msg os fs ws ix b len:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
storage_peer_region s bs tx msg b len ->
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/(b=table_address ix /\len=88) \/
exists q,List.In q((os++fs)++ws) /\b=table_address q /\len=88 /\gas_cell s bs 72<>Word b.
Proof.
intros B T W Name [Block|[Transaction|[Message|(p & -> & -> & Different & [Bound|Global])]]];try tauto.
- right;right;right;right;destruct Bound as(as0 & ts & ms & Ba & Ta & Wa & J).
assert(Origin:exists q,List.In q((os++fs)++ws) /\table_address p=table_address q).
{ apply in_app_or in J as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(bound_row_address_origin s s bs _ _ _ B Ba (fun _ _=>eq_refl)p J)as(q & I & E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(bound_row_address_origin s s tx _ _ _ T Ta (fun _ _=>eq_refl)p J)as(q & I & E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(bound_row_address_origin s s msg _ _ _ W Wa (fun _ _=>eq_refl)p J)as(q & I & E);exists q;split;[apply in_or_app;right;exact I|exact E]. }
destruct Origin as(q & I & E);exists q;auto.
- right;right;right;left;rewrite Name in Global;injection Global as <-;auto.
Qed.
End Qz26f1.

Module Qz26f2.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz6ad Qz1784 Qz11d9 Qzc49 Qzad2 Qz17c.
Import Qz11bd Qz171c Qz1052 Qz1049 Qz1e.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd62 Qzd65 Qz171c ProtectedGlobal Qz2ac Qz4a Qz1785 Qz1786 Qz16af Qz178e Qz170b Qz178f Qz15bc Qz114b.
Import panLang.
Import Qz1ef6 Qz1077 Qz1073 Qz1067 Qzab6 Qz927 Qz31b Qzc54 Qz1e Qz88f Qz44f Qz330 Qzc88 Qz31e Qz2db.
Import Qz450 Qz23 Qz8e9 Qz5d5 Qz455 Qz2f2.
Import Qz1f27 Qz1f28 Qz1458 Qz8b8.
End Qz26f2.

Module Qz26f3.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz6ad Qz1784 Qz11d9 Qzc49 Qzad2 Qz17c.
Import Qz11bd Qz171c Qz1052 Qz1049 Qz1e.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd62 Qzd65 Qz171c ProtectedGlobal Qz2ac Qz4a Qz1785 Qz1786 Qz16af Qz178e Qz170b Qz178f Qz15bc Qz114b.
Import panLang.
Import Qz1ef6 Qz1077 Qz1073 Qz1067 Qzab6 Qz927 Qz31b Qzc54 Qz1e Qz88f Qz44f Qz330 Qzc88 Qz31e Qz2db.
Import Qz450 Qz23 Qz8e9 Qz5d5 Qz455 Qz2f2.
Import Qz1f27 Qz1f28 Qz1458 Qz8b8.
Import Qz107b Qz1051 Qz26f2 Qz1790 Qz11bd Qz178e.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
End Qz26f3.

Module Qz26f4.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz6ad Qz1784 Qz11d9 Qzc49 Qzad2 Qz17c.
Import Qz11bd Qz171c Qz1052 Qz1049 Qz1e.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd62 Qzd65 Qz171c ProtectedGlobal Qz2ac Qz4a Qz1785 Qz1786 Qz16af Qz178e Qz170b Qz178f Qz15bc Qz114b.
Import panLang.
Import Qz1ef6 Qz1077 Qz1073 Qz1067 Qzab6 Qz927 Qz31b Qzc54 Qz1e Qz88f Qz44f Qz330 Qzc88 Qz31e Qz2db.
Import Qz450 Qz23 Qz8e9 Qz5d5 Qz455 Qz2f2.
Import Qz1f27 Qz1f28 Qz1458 Qz8b8.
Import Qz107b Qz1051 Qz26f2 Qz1790 Qz11bd Qz178e.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz26f3 Qz17cd Qz17b8 Qz1783 Qz17b5 Qz17a4 Qz11bd Qzc0d Qz11be Qzd5a Qzf83 Qz1077 Qz1055 Qz1076 Qz11db Qz11d0 Qz11b3 Qz11b7 Qz11b8 Qz11ae Qzebc.
End Qz26f4.

Module Qz26f5.
Import Qzd4f Qz675 Qz378.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz6ad Qz1784 Qz11d9 Qzc49 Qzad2 Qz17c.
Import Qz11bd Qz171c Qz1052 Qz1049 Qz1e.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qzd62 Qzd65 Qz171c ProtectedGlobal Qz2ac Qz4a Qz1785 Qz1786 Qz16af Qz178e Qz170b Qz178f Qz15bc Qz114b.
Import panLang.
Import Qz1ef6 Qz1077 Qz1073 Qz1067 Qzab6 Qz927 Qz31b Qzc54 Qz1e Qz88f Qz44f Qz330 Qzc88 Qz31e Qz2db.
Import Qz450 Qz23 Qz8e9 Qz5d5 Qz455 Qz2f2.
Import Qz1f27 Qz1f28 Qz1458 Qz8b8.
Import Qz107b Qz1051 Qz26f2 Qz1790 Qz11bd Qz178e.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz26f3 Qz17cd Qz17b8 Qz17a4 Qz11bd Qzc0d Qz11be Qzd5a Qzf83 Qz1077 Qz1055 Qz1076 Qz11db Qz11d0 Qz11b3 Qz11b7 Qz11b8 Qz11ae Qzebc.
Import Qz17dd Qz17ce Qz17cf Qz26f4 Qz1180.
Import Qz17e7 Qz17e1 Qz1783 Qz17b5.
End Qz26f5.

Module Qz26f6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1055 Qz1056 Qze97 Qz4a Qzc08 Qz670 Qz184 Qzd4 Qzc06 Qz159 Qzefe Qzf83 Qz64c Qz17c Qzcd8 Qzef0 Qzed5 Qzebc Qz3 Qz18 Qz1 Qz4f.
Open Scope N_scope.

Import Qz1379 Qz1378.
Theorem resident_set_retains_read_index {F}(s t:state 64 F) hp bs bo out r key value ret:
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
resident_read_key hp r key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/ w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row t stop q /\retained_read_row t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs & (D & Old) & BL & BH & Lo & Ready & Stride & Outside & Miss & Sep).
destruct(setter_keeps_frontier(w2n hp)s t _ M (ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop & Ptr & Grow).
destruct(setter_keeps_heap_alignment s t _ M (ex_intro _ hp(conj H Al))Run Logic.I)as(h & P & A).
rewrite Ptr in P;injection P as <-.
pose proof(run_keeps_key (strlit "bs") _ (proj2(proj2 fresh_call_visible)) (function_body guestFn_htab_set,s) (proj1 M) eq_refl _ _ Run)as Name.
assert(Slot:leaf_table_slot t bs 72(table_address r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold gas_cell;rewrite <-Old;unfold gas_cell.
apply(reusable_set_segment s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((Header & Nodes & Order) & Keys & Ends & _) & _).
unfold table_outside_segment,segment_apart;repeat split;left;lia.
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(resident_query_truncate_result s t hp r key value ret Linked H Al Limit Supported M T K V Run)
as[Same|(ns & ord & high & End & _ & New)].
- pose proof(widen_truncate_row t hp stop r (proj1 Grow) Same)as Live.
exists stop,r;split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[left;reflexivity|split;[exact Live|]]]]]].
exact(updated_retained_read_row s t hp stop bs bo out r r Row (proj1 Live) eq_refl eq_refl (proj1 Grow) Name Slot Bo Out (or_introl eq_refl)).
- unfold heap_ptr_at in End,Ptr;rewrite Ptr in End;injection End as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[right;exact(N.le_refl _)|split;[exact New|]]]]]].
exact(updated_retained_read_row s t hp stop bs bo out r _ Row (proj1 New) eq_refl eq_refl (proj1 Grow) Name Slot Bo Out (or_intror(N.le_refl _))).
Qed.

Import Qz8d5 Qz54 Qz1079.
Theorem resident_record_pre_state_read_growth {F}(s t:state 64 F) hp bs bo out r key ret:
retained_read_row s hp bo out bs r ->truncate_row s hp r ->
w2n bs+80<=w2n(table_address r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
resident_read_key hp r key ->
has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
exists stop q,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address q=table_address r /\(q=r \/ w2n hp<=w2n(array_keys(table_arrays_at q))) /\truncate_row t stop q /\retained_read_row t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported Key Run.
destruct(returning_block_mark s t bs (table_address r) ret (proj1 M) (proj1 Row) (proj1(proj2 Row)) Run)
as(en & fin & val & k & Entry & Exit & Name & T & K & V & SetRun).
unfold has_word in Name,Key;rewrite Key in Name;injection Name as <-.
pose proof(retained_read_row_frame s en hp bo out bs r Entry Row)as RowEn.
pose proof(truncate_row_frame s en hp r Entry Linked)as LinkEn.
change(heap_ptr_at(state_frame s)hp)in H;change(mapped(state_frame s))in M;rewrite <-Entry in H,M.
destruct(resident_set_retains_read_index en fin hp bs bo out r key (n2w 1) val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)
as(stop & q & Ptr & A & Grow & Address & Place & New & Retained).
exists stop,q;split;[change(heap_ptr_at(state_frame t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];split;[exact(truncate_row_frame fin t stop q Exit New)|exact(retained_read_row_frame fin t stop bo out bs q Exit Retained)].
Qed.
End Qz26f6.

Module Qz26f7.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import Qz1458 Qz19a8 Qz143a Qze97 Qzc08 Qz670 Qzc06 Qz159 Qz4a Qz184 Qz153 Qz1379 Qze99 Qz4f Qze96.
Open Scope N_scope.

Theorem indexed_peer_resident_read_key {F}(s:state 64 F) hp src dst key:
reusable_instance_ready s hp src ->indexed_row_key s(table_address src)key ->
table_bytes dst=table_bytes src ->apart_from(instance_segments src)dst ->
resident_read_key hp dst key.
Proof.
destruct src as[tab size lanes [ks ns ord half]].
intros R (i & count & keys & stride & order & leaf & (_ & C) & I & (_ & K) & (_ & S) & (_ & O) & Read & ->) Width Apart.
pose proof R as(_ & _ & _ & _ & Al & _ & _ & _ & pos & next & live & slots & Lay & _ & _ & _ & Nx & Live & Shape).
destruct Lay as((KR & NR & Fit) & Before & _ & _ & Small & _ & (_ & St) & (_ & Ks) & _ & (_ & Pos) & (_ & Ord)).
cbn [table_arrays_at array_keys array_order array_nodes table_address table_stride table_lanes table_bytes array_half array_capacity] in *.
rewrite C in Pos;injection Pos as <-;rewrite K in Ks;injection Ks as Ek;subst keys;rewrite S in St;injection St as Es;subst stride;rewrite O in Ord;injection Ord as Eo;subst order.
destruct Shape as[(-> & _)|(_ & root & tag & Index & _)].
{ change(w2n i<0)in I;lia. }
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows i I)as(q & Sel & L);rewrite Read in Sel;injection Sel as <-.
pose proof(N.le_trans _ _ _ (N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))as Bound.
set(len:=(2*half+1)*(8*lanes)).
assert(Seg:instance_segments (Build_table_instance tab size lanes (Build_table_arrays ks ns ord half)) ks len)by(right;left;split;reflexivity).
assert(Roof:w2n ks+len<=w2n hp).
{ destruct R as(Base & _ & Stride & Contents);exact(proj2(proj2(reusable_table_contents_segments s hp tab size _ _ Contents Base Stride ks len Seg))). }
assert(Space:w2n leaf*(8*lanes)+8*lanes<=len).
{ unfold len;rewrite <-N.mul_succ_l;apply N.mul_le_mono_r;change(w2n leaf<=2*half)in Bound;lia. }
assert(E:w2n(ks+leaf*n2w(8*lanes))%w=w2n ks+w2n leaf*(8*lanes)).
{ pose proof(w2n_lt hp).
rewrite <-(n2w_w2n leaf) at 1;rewrite word_mul_n2w,frame_slot_offset;[reflexivity|lia]. }
apply(allocated_region_supplies_resident_query hp dst (ks+leaf*n2w(8*lanes))%w lanes).
- apply aligned_iff;change(w2n(ks+leaf*n2w(8*lanes))%w mod 8=0);rewrite E.
apply aligned_iff in Al;change(w2n ks mod 8=0)in Al.
rewrite N.add_mod by discriminate;rewrite Al;replace (w2n leaf*(8*lanes))with ((w2n leaf*lanes)*8)by ring;rewrite N.mod_mul by discriminate;reflexivity.
- rewrite Width;exact Small.
- rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Roof;nia.
- intros b n p width (-> & ->) D;specialize(Apart ks len p width Seg D).
unfold segment_apart in *;rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Apart;nia.
Qed.

Import Qz1844 Qzed2 Qzc0c Qz6aa Qz6a5 Qz1 Qzf0d Qz8c5 Qzd4 Qz4f.
Import list.
Import pan_commonProps.

Theorem indexed_transaction_key_resident_at_block_read {F}(s:state 64 F)bs tx msg fence first hp owns outer key dst:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
gas_cell s tx 32=Word outer ->indexed_row_key s outer key ->
leaf_table_slot s bs 72(table_address dst) ->reusable_instance_ready s hp dst ->
resident_read_key hp dst key.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds) H Field Key (_ & Block) Ready.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & Size & _)).
destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(r & Ar & ((_ & R) & Width & _)).
change(gas_cell s tx 32=Word(table_address src))in Tx;rewrite Tx in Field;injection Field as <-.
change(gas_cell s bs 72=Word(table_address r))in R.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In r old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(reusable_address_unique s hp hp r dst(proj1(proj1 Group r Read)) Ready);congruence);subst r.
apply(indexed_peer_resident_read_key s hp src dst key (proj1(proj1 Group src Member))Key).
- change(table_bytes src=20)in Size;change(table_bytes dst=20)in Width;congruence.
- apply(proj2 Group dst src Read Member);rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj (map table_address old)(map table_address fresh) Outer (table_address src));[rewrite <-E;now apply in_map|now apply in_map].
Qed.

Import string.
Import mlstring.
Import Ast.
Import Qz26f6 Qz1055 Qzebc Qz18 Qz3 Qzd4 Qz184 Qzed5.
End Qz26f7.

Module Qz26f8.
Import list.
Import pan_commonProps.
Import Qz15c5 Qz1321.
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
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Import Qz17e7 Qz171d Qz17e4 Qz17e2 Qz8c.
Import Qzc06.
Import Qz1051 Qz11bd Qz6a8 Qz1815 Qz1055 Qz17d3 Qz17c Qz1101.
Import Qz1816.
Import Qze99 Qzd62 Qzd5e Qz8b7 Qz4a Qz26f1 Qz10e1 Qz26f5 Qzd4f.
Import Qz26f7 Qz1844 Qz17d8.
Theorem transaction_storage_outer_geometry {F}(s:state 64 F)bs pl rows count bo arr tx log buf msg fence first packet stop hp r:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->88<=w2n bs ->w2n buf+64<=w2n tx ->
leaf_table_slot s bs 72(table_address r) ->reusable_instance_ready s hp r ->
exists outer,gas_cell s tx 32=Word(table_address outer) /\table_bytes outer=20 /\reusable_instance_ready s hp outer /\
(forall b len,instance_segments outer b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,instance_segments outer b len ->segment_apart b len buf 64) /\apart_from(instance_segments outer)r.
Proof.
intros owns (h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds) H Low Buf (_ & Block) Ready.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & Size & _)).
destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(dst & Ar & ((_ & Dst) & Width & _)).
change(gas_cell s tx 32=Word(table_address src))in Tx;change(gas_cell s bs 72=Word(table_address dst))in Dst.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In dst old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In dst((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(reusable_address_unique s hp hp r dst Ready(proj1(proj1 Group dst Read)));congruence);subst dst.
assert(Ne:table_address r<>table_address src).
{ rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj (map table_address old)(map table_address fresh) Outer (table_address src));[rewrite <-E;now apply in_map|now apply in_map]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(proj1 Group src Member)as(Rs & Apart).
exists src;refine(conj Tx(conj Size(conj Rs(conj _ (conj _ (proj2 Group r src Read Member Ne)))))).
- destruct Rs as(Base & Width0 & Wide & Live);intros b len C.
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len C)as B.
pose proof(Apart(n2w 88) _ b len Prefix C)as Order;unfold segment_apart in Order;change(w2n(n2w 88:word 64))with 88 in Order;lia.
- intros b len C;pose proof(Apart buf 64 b len Buffer C);unfold segment_apart in *;lia.
Qed.
End Qz26f8.

Module Qz26f9.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz102b Qz1030 Qz65a Qz673 Qz658.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz102f Qz102d.
Import Qz10e4.
Import Qz1186 Qz1189 Qz1094.
Import Qz143a Qze97 Qz1178.
Import Qz1458 Qz10df Qz10db Qz10d8 Qz4a Qz54 Qz6a5 Qz1 Qz184.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Import Qz153 Qze99 Qzf0d Qze96 Qz189 Qzc06 Qz4a Qzd4 Qz50.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:
reusable_instance_ready s hp r ->indexed_row_key s(table_address r)key ->
memaddrs t=memaddrs s ->
(forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
indexed_row_key t(table_address r)key.
Proof.
intros Ready (i & count & keys & stride & ord & leaf & C & Lt & K & S & O & Read & E) Dom Keep.
assert(Header:instance_segments r(table_address r)88)by(left;auto).
destruct Ready as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Header)as(_ & _ & HeadEnd).
assert(Field:forall off val,off+8<=88 ->leaf_table_slot s(table_address r)off val ->leaf_table_slot t(table_address r)off val).
{ intros off val B (D & V);split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite(Keep _ _ _ Header);[exact V|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
set(arr:=table_arrays_at r)in *;set(cap:=array_capacity arr).
destruct Live as(_ & _ & _ & _ & End & pos & next & live & slots & (_ & _ & _ & Pos & _ & _ & _ & _ & _ & Count & Order) & _).
destruct Count as(_ & Count);destruct Order as(_ & Order).
pose proof(proj2 C)as C0;pose proof(proj2 O)as O0;rewrite C0 in Count;injection Count as <-;rewrite O0 in Order;injection Order as Eq.
exists i,count,keys,stride,ord,leaf;split;[exact(Field 24 _ ltac:(lia) C)|split;[exact Lt|split;[exact(Field 32 _ ltac:(lia) K)|split;[exact(Field 8 _ ltac:(lia) S)|split;[exact(Field 48 _ ltac:(lia) O)|split;[|exact E]]]]]].
assert(Seg:instance_segments r ord ((cap+1)*8))by(right;right;right;split;[exact Eq|reflexivity]).
rewrite(Keep _ _ _ Seg);[exact Read|].
unfold contained_word,order_slot;rewrite <-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!frame_slot_offset;unfold cap,arr in *;rewrite <-Eq in End;pose proof(w2n_lt hp);lia.
Qed.
End Qz26f9.

Module Qz26fa.
Import list.
Import pan_commonProps.
Import Qz15c5 Qz1321.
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
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Import Qz17e7 Qz171d Qz17e4 Qz17e2 Qz8c.
Import Qzc06.
Import Qz1051 Qz6a8 Qz1815 Qz1055 Qz17d3 Qz17c Qz1101.
Import Qz1816.
Import Qze99 Qzd62 Qzd5e Qz8b7 Qz4a Qz26f1 Qz10e1 Qz26f5 Qzd4f.
Import Qz26f7 Qz1844 Qz17d8.
Import Qz11bd Qze98 Qz1458 Qz26f9.
Definition transaction_outer_words {F}(s t:state 64 F)tx:=
gas_cell t tx 32=gas_cell s tx 32 /\
forall hp src,reusable_instance_ready s hp src ->gas_cell s tx 32=Word(table_address src) ->owns_kept(instance_segments src)s t.
Lemma transaction_outer_from_workspace {F}(s t:state 64 F)bs tx msg fence first owns X:
runtime_tables_owning s bs tx msg fence first owns ->covers_runtime_lookup s bs tx msg owns X ->
owns_kept X s t ->transaction_outer_words s t tx.
Proof.
intros(h & os & fs & ws & P & Al & Lim & Block & Tx & Msg & Bound & End & Bs & Ts & Bl & Tr & Wa & G & _) Cov Keep.
specialize(Cov h os fs ws P Bl Tr Wa G).
assert(KeptWord:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cov a C)as(b & n & O & W);exact(Keep b n a O W). }
split.
- unfold gas_cell;apply KeptWord;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
- intros hp src Rd Slot.
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(q & At & ((_ & S) & _)).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
change(gas_cell s tx 32=Word(table_address q))in S.
assert(src=q)by(apply(reusable_address_unique s hp h src q Rd(proj1(proj1 G q Member)));congruence);subst q.
intros b len a Part W;apply KeptWord;right;right;right;exists src,b,len;auto.
Qed.
Lemma transaction_outer_ready {F}(s t:state 64 F)tx hp src:
transaction_outer_words s t tx ->memaddrs t=memaddrs s ->be t=be s ->
reusable_instance_ready s hp src ->gas_cell s tx 32=Word(table_address src) ->reusable_instance_ready t hp src.
Proof.
intros (_ & Keep) Dom Byte Ready Slot;pose proof(Keep hp src Ready Slot)as W.
destruct Ready as(Base & Width & Wide & Contents);refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame s t hp hp (table_address src)(table_bytes src)(table_stride src)(table_lanes src)(table_arrays_at src) Contents (N.le_refl _) Width eq_refl Dom Byte W).
Qed.
Lemma transaction_outer_trans {F}(s t u:state 64 F)tx:
transaction_outer_words s t tx ->memaddrs t=memaddrs s ->be t=be s ->transaction_outer_words t u tx ->
transaction_outer_words s u tx.
Proof.
intros First Dom Byte (Slot & Later);split;[exact(eq_trans Slot(proj1 First))|].
intros hp src Ready Field b len a Seg W.
exact(eq_trans(Later hp src(transaction_outer_ready s t tx hp src First Dom Byte Ready Field)(eq_trans(proj1 First) Field)b len a Seg W)(proj2 First hp src Ready Field b len a Seg W)).
Qed.
End Qz26fa.

Module Qz26fb.
Import Qz15c5 Qz1321.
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
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Import Qz17e7 Qz171d Qz17e4 Qz17e2 Qz8c.
Import Qzc06.
Import Qz1051 Qz11bd Qz6a8 Qz1815 Qz1055 Qz17d3 Qz17c Qz1101.
Import Qz1816 Qz17d8.
Import Qze99 Qzd62 Qzd5e Qz8b7 Qz4a Qz26f1 Qz10e1 Qz26f5 Qzd4f.
Theorem registered_storage_peer_geometry {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
forall b len,storage_peer_region s bs tx msg b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\segment_apart b len buf 64 /\
forall p size,instance_segments r p size ->segment_apart b len p size.
Proof.
intros owns (Runtime & h & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & Other) Low Order Buf Tx Hp Row.
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct Row as(_ & Slot & _ & _ & _ & R & _);pose proof(proj2 Slot)as Field.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime Hp)as(os & fs & ws & Bl & Tr & Wa & Gr & _).
pose proof Runtime as(ht & os0 & fs0 & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Bound & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst ht.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
assert(Find:forall rr,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])rr ->(forall q,List.In q rr ->reusable_instance_ready s hp q) ->List.In r rr).
{ intros rr Bind Get;destruct(row_binding_member s bs _ _ account_index_table Bind Member)as(xs & q & ys & Eq & (_ & FieldQ) & _).
assert(J:List.In q rr)by(rewrite Eq;apply in_elt);change(gas_cell s bs 72=Word(table_address q))in FieldQ.
assert(q=r)by(apply(reusable_address_unique s hp hp q r(Get q J)R);congruence);now subst q. }
assert(InOld:List.In r(old++fresh))by(apply in_or_app;left;apply(Find old B);intros q J;apply(proj1(proj1 G q(in_or_app _ _ _ (or_introl J))))).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;apply(Find os Bl);intros q J;apply(proj1(proj1 Gr q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl J))))))).
pose proof(proj2(proj1 Gr r InR))as Apart.
intros b len C;destruct(storage_peer_region_cases s bs tx msg os fs ws ix b len Bl Tr Wa Name C)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & J & -> & -> & Diff)]]]].
- split;[lia|split;[unfold segment_apart;lia|intros p k S;exact(Apart bs 80 p k ltac:(left;left;left;left;auto) S)]].
- split;[lia|split;[unfold segment_apart;lia|intros p k S;exact(Apart tx 72 p k ltac:(left;left;right;auto) S)]].
- split;[lia|split;[unfold segment_apart;lia|]];intros p k S.
assert(Own:owns fence(w2n first-w2n fence))by(left;right;auto).
specialize(Apart fence _ p k Own S);unfold segment_apart in *;lia.
- assert(Head:instance_segments ix(table_address ix)88)by(left;auto).
pose proof(instance_span s hp ix _ _ Ready Head)as Bounds;split;[lia|split].
+ pose proof(Scratch buf 64 _ _ (conj eq_refl eq_refl)Head);unfold segment_apart in *;lia.
+ intros p k S;assert(K:builder_protected_segments bs tx(old++fresh)p k)by(right;right;exists r;auto).
pose proof(IXapart p k _ _ K Head);unfold segment_apart in *;lia.
- assert(Head:instance_segments q(table_address q)88)by(left;auto).
destruct(proj1 Gr q J)as((Base & W & Wide & Live) & SepQ).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide _ _ Head)as Bounds.
pose proof(SepQ (n2w 88) _ _ _ Prefix Head)as After;unfold segment_apart in After;change(w2n(n2w 88:word 64))with 88 in After.
split;[lia|split].
+ pose proof(SepQ buf 64 _ _ Buffer Head);unfold segment_apart in *;lia.
+ intros p k S;exact(proj2 Gr r q InR J ltac:(congruence) _ _ p k Head S).
Qed.
End Qz26fb.

Module Qz26fc.
Import list.
Import pan_commonProps.
Import Qz15c5 Qz1321.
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
Import alignment.
Import Qz1084 Qz670 Qz184 Qz159 Qz4a Qzc08 Qz378 Qz5ff Qz628 Qz1e Qz18 Qz3 Qz5 Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz116e Qz111d Qz1166 Qz116b Qz115e Qz111c Qz1160 Qz116d Qz111f Qz114e Qz111e Qz662 Qz1030 Qz1091 Qz10bc Qz1177 Qz10bd Qz6fe Qz1052 Qz629.
Open Scope N_scope.
Import Qz15b1 Qzf0d Qz1396 Qz8c5 Qzc0c Qz6a5 Qzd60 Qz184 Qz118b Qz10eb Qz116d Qzc09 Qz6aa Qze97 Qz673 Qz1104 Qz114e Qzed2 Qzd4 Qz10e4 Qzd5d.
Import Qz1147 Qz15b8 Qz15b2 Qz15b6.
Import Qz15b9 Qz1178 Qz1189 Qz1136 Qz1144 Qz1166.
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Import Qz17e7 Qz171d Qz17e4 Qz17e2 Qz8c.
Import Qzc06.
Import Qz1051 Qz6a8 Qz1815 Qz1055 Qz17d3 Qz17c Qz1101.
Import Qz1816.
Import Qze99 Qzd62 Qzd5e Qz8b7 Qz4a Qz26f1 Qz10e1 Qz26f5 Qzd4f.
Import Qz26f7 Qz1844 Qz17d8.
Import Qz26f8 Qz26fa Qz26fb Qz11bd.
Definition storage_scan_peer {F}(s:state 64 F)bs tx msg b len:=
storage_peer_region s bs tx msg b len \/exists h src,reusable_instance_ready s h src /\gas_cell s tx 32=Word(table_address src) /\instance_segments src b len.
Lemma storage_scan_peer_keeps_outer {F}(s t:state 64 F)bs tx msg (fence:word 64):
w2n tx+72<=w2n fence ->owns_kept(storage_scan_peer s bs tx msg)s t ->transaction_outer_words s t tx.
Proof.
intros R Keep;split.
- unfold gas_cell;apply(Keep tx 72);[left;right;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia].
- intros hp src Ready Slot b len a Seg W;apply(Keep b len a);[right;exists hp,src;auto|exact W].
Qed.
Theorem storage_scan_peer_geometry {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:
let owns:=add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
forall b len,storage_scan_peer s bs tx msg b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\segment_apart b len buf 64 /\
forall p size,instance_segments r p size ->segment_apart b len p size.
Proof.
intros owns Tables Low Order Buf Tx H Row b len [Old|(h & q & Rd & Slot & Seg)].
- exact(registered_storage_peer_geometry s bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r Tables Low Order Buf Tx H Row b len Old).
- pose proof Row as(_ & SlotR & _ & _ & _ & Ready & _).
destruct(transaction_storage_outer_geometry s bs pl rows count bo arr tx log buf msg fence first packet stop hp r (proj1 Tables) H Low Tx SlotR Ready)as(src & Field & _ & R & Bounds & Away & Both).
assert(q=src)by(apply(reusable_address_unique s h hp q src Rd R);congruence);subst q.
exact(conj(Bounds b len Seg)(conj(Away b len Seg)(fun p size C=>Both b len p size Seg C))).
Qed.
End Qz26fc.

Module Qz26fd.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz102b Qz1030 Qz65a Qz673 Qz658.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz102f Qz102d.
Import Qz10e4.
Import Qz1186 Qz1189 Qz1094.
Import Qz143a Qze97 Qz1178.
Import Qz1458 Qz10df Qz10db Qz10d8 Qz4a Qz54 Qz6a5 Qz1 Qz184.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Theorem scan_index_account_operand {F}(initial x en:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
code initial=guest_table ->reached Qz1e.entry_call initial account_scan_body x ->
reached account_scan_body x index_body en ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
exists addr tab,has_word en(strlit "addr")addr /\gas_cell en tx 16=Word tab /\indexed_row_key en tab addr.
Proof.
intros C Start At Capture G.
destruct(scoped_account_index_caller account_scan_body initial x en eq_refl eq_refl C Start At)as(caller & addr & Call & In & Arg & Entry).
destruct(scoped_scan_index_item_path account_scan_body initial x caller addr iteration_index_scope C Start Call In)
as(b & item & finish & aw & i & value & Iter & Aw & T & I & Item & Origin & Exit).
pose proof(iteration_no_reentry x b (path_code _ _ C _ _ Start) Iter)as ->.
assert(Frame:state_frame en=state_frame x)by congruence.
destruct G as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _ & Group & _).
set(spec:=Build_record_table 16 20 24 32).
destruct(row_binding_member x tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & r & ys & Eq & (_ & Field) & Width & _).
change(gas_cell x tx 16=Word(table_address r))in Field.
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Ready.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(state_frame item)=memaddrs(state_frame x));now rewrite Origin).
destruct(reusable_group_member_source_view x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(state_frame item)a=memory(state_frame x)a);now rewrite Origin))as(cnt & Count & RowsAt).
assert(E:aw=table_address r)by(pose proof(Capture aw Aw);congruence);subst aw.
destruct(item_return_cases _ _ _ _ _ _ T I Count Item)as[Bad|(Less & Body)];[discriminate Bad|].
destruct(RowsAt i Less)as(keys & stride & ord & leaf & Keys & Str & Order & Read & _).
destruct(item_tail_key _ _ _ _ _ _ _ _ _ T I Keys Str Order Read Body)as(v & Id);injection Id as Addr _.
exists addr,(table_address r);split;[exact Arg|split;[change(gas_cell(state_frame en)tx 16=Word(table_address r));rewrite Frame;exact Field|]].
change(indexed_row_key(state_frame en)(table_address r)addr);rewrite <-Origin in Frame;rewrite Frame;change(indexed_row_key item(table_address r)addr).
exists i,cnt,keys,stride,ord,leaf;repeat first[split;[assumption|]|assumption].
Qed.
End Qz26fd.

Module Qz26fe.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Import Qz102d.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz662 Qzd6f Qzd71 Qz8c3 Qzd6e.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz102b Qz1030 Qz65a Qz673 Qz658.
Local Abbreviation item_body:=(function_body guestFn_htab_item).
Import Qz102f Qz102d.
Import Qz10e4.
Import Qz1186 Qz1189 Qz1094.
Import Qz143a Qze97 Qz1178.
Import Qz1458 Qz10df Qz10db Qz10d8 Qz4a Qz54 Qz6a5 Qz1 Qz184.
Local Abbreviation index_body := (function_body guestFn_idx_start_account).
Import Qz26f9 Qz26fd Qz1789 Qzf0d Qze99 Qze97 Qzd65 Qzd4 Qz1052 Qz1051 Qz1049 Qz10d9 Qz16af Qz177c Qz4a Qzd62 Qz107b Qz1c7.
Theorem account_index_miss_key {F}(initial x en u:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
mapped initial ->reached Qz1e.entry_call initial account_scan_body x ->
reached account_scan_body x index_body en ->reached index_body en (builder_read_bind false)u ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
runtime_tables_owning en bs tx msg fence first owns ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
w2n buf+64<=w2n tx ->
exists addr tab,has_word u(strlit "addr")addr /\gas_cell u tx 16=Word tab /\indexed_row_key u tab addr.
Proof.
intros base owns M Root At Miss Capture R Group KB Hi.
destruct(scan_index_account_operand initial x en bs pl rows n bo arr tx log (BuilderKeyBuffer buf)msg fence first (proj1 M) Root At Capture R)as(addr & tab & Arg & Slot & Key).
destruct(reached_account_miss_frame initial en u buf addr (proj1 M)(reached_trans _ _ _ _ _ _ Root At)Miss KB Arg ltac:(pose proof(w2n_lt tx);lia))as(Au & Write).
assert(Own:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(scan_descriptor_scratch_frame en u bs tx msg fence first owns buf 64 Group Own ltac:(lia) Hi Write)as(Field & _).
destruct Group as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _ & G & _).
set(spec:=Build_record_table 16 20 24 32).
destruct(row_binding_member en tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & E) & Width & _).
change(gas_cell en tx 16=Word(table_address q))in E;rewrite E in Slot;injection Slot as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 G q InQ)as(Ready & Apart).
exists addr,(table_address q);split;[exact Au|split;[exact(eq_trans Field E)|]].
apply(indexed_row_key_segment_frame en u h q addr Ready Key (reached_domain _ _ _ _ Miss)).
intros b len a Seg Cell;apply Write;destruct(Apart buf 64 b len Own Seg);unfold contained_word in Cell;[right|left];lia.
Qed.
End Qz26fe.

Module Qz26ff.
Import Qz8b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102c Qzd5f Qzc08 Qzc09 Qzc06 Qz670 Qz184 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd70 Qzd64 Qzd4 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz3 Qz5 Qz17c Qze78 Qz8c2.
Open Scope N_scope.
Import Qz1438 Qz1157 Qz114d Qz1136 Qz114f Qz114e Qz111f Qz10e1 Qz107e Qz10e4 Qz1437.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143e Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62 Qz143f Qz118c Qz1395 Qz116d Qz118b.
Import Qz1458 Qz1787 Qz1573.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz16af Qz1788 Qz16ac Qz178b.
Import Qz178c Qz177c Qz8d5 Qzde4 Qz1458 Qz6fe Qz54 Qz6a5 Qz1.
Import Qz17e8 Qzcdb Qz8d7.
Import SourceSemantics Parameters.
Import Qz17ea Qz17eb Qz17ec Qz927 Qz1c3 Qz8e9 Qz44f Qz23 Qz5d5 Qz8b8.
Import Qz1e3d Qz107b Qz1052.
Import alignment.
Import Qz170b Qz1782 Qz17db Qz1e3e Qz1e3f Qz450.
Theorem initialized_separated_account_miss input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation s msg ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t /\index_message_separation t msg.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
pose proof(initialized_registered_prior_account input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia))as Ready.
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(index_separation_same_frame m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
split.
- exact(Frame z t Exit(registered_account_index_allocation start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D) AR B Low Hi Align Key (Frame m a After Ready) Sa Alloc)).
- exact(index_separation_same_frame z t msg Exit(account_allocation_separation start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D) AR B Low Hi Align Key (Frame m a After Ready) Sa Alloc)).
Qed.
End Qz26ff.
