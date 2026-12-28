From Candidate Require Import ProofBatch0054 ProofBatch0084 ProofBatch0089 ProofBatch0103 ProofBatch0009 ProofBatch0077 ProofBatch0120 ProofBatch0124 ProofBatch0057 ProofBatch0043 ProofBatch0047 ProofBatch0076 ProofBatch0051 ProofBatch0073 ProofBatch0067 ProofBatch0075 ProofBatch0055 ProofBatch0023 ProofBatch0070 ProofBatch0018 ProofBatch0039 ProofBatch0035 ProofBatch0106 ProofBatch0014 ProofBatch0000 ProofBatch0045 ProofBatch0069 ProofBatch0013 ProofBatch0093 ProofBatch0022 ProofBatch0044 ProofBatch0042 ProofBatch0065 ProofBatch0005 ProofBatch0015 ProofBatch0053 ProofBatch0119 ProofBatch0049 ProofBatch0117 ProofBatch0001 ProofBatch0024 ProofBatch0046 ProofBatch0016 ProofBatch0059 ProofBatch0004 ProofBatch0060 ProofBatch0068 ProofBatch0111 ProofBatch0078 ProofBatch0006 ProofBatch0037 ProofBatch0038 ProofBatch0012 ProofBatch0030 ProofBatch0026 ProofBatch0056 ProofBatch0058 ProofBatch0028 ProofBatch0061 ProofBatch0062 ProofBatch0041 ProofBatch0072 ProofBatch0052 ProofBatch0095 ProofBatch0020 ProofBatch0071 ProofBatch0074 ProofBatch0083 ProofBatch0105 ProofBatch0090 ProofBatch0011 ProofBatch0036 ProofBatch0063 ProofBatch0079 ProofBatch0027 ProofBatch0029 ProofBatch0025 ProofBatch0034 ProofBatch0050 ProofBatch0040 ProofBatch0094 ProofBatch0114 ProofBatch0066 ProofBatch0116 ProofBatch0118 ProofBatch0003 ProofBatch0007 ProofBatch0064 ProofBatch0019 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0113 ProofBatch0080 ProofBatch0104 ProofBatch0112 ProofBatch0088.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.

Module Qli.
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
Import Qaw QVV QkF Qcx QhU Qim Qas QY Qd5 QaE Qkf QGr QDU Qco QaQ Qam Qar Qaz QoJ.
Open Scope N_scope.

Definition creation_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
exists ws item,
cache_record_gaps bs tx msg item /\cache_placed s ws bs /\live_cache s ws item /\
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) /\
runtime_tables_owning s bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).

Lemma cold_payment_bag {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first (owns:word 64->N->Prop):
message_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n log+journal_bytes<=w2n tx ->
creation_journal_names s log ->storage_before s tx fence ->owner_journal s tx log ->
creation_cache s bs pl rows n bo arr tx log buf msg fence first ->
payment_bag s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Tables Sub Base Key Bound Names Cold Journal (ws & item & Loc & Placed & Cache & Gap & Group).
assert(Active:active_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Tables as(h & o & f & w & Ptr & A & Cap & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & (Ready & Pair) & ND & Bounds).
exists h,o,f,w;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact ND|intros b k R;exact(Bounds b k(Sub b k R))]].
intros r I;destruct(Ready r I)as(R & Ap);split;[exact R|].
intros b len c k B C;exact(Ap b len c k(Sub b len B)C). }
destruct(cold_storage_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Base Bound Names Cold Journal)
as(address & Rows).
pose proof Cache as(top & _ & _ & _ & _ & _ & (_ & Tab) & _ & Room & _).
assert(Apart:cache_key_apart ws item bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child & Slot & End & _).
unfold gas_cell in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len [(-> & ->)|Seg];unfold segment_apart;[lia|].
destruct(Loc b len Seg)as([Low|High] & _);lia. }
 
exists ws,(block_key_address bs),(fun _ _=>False);split.
- exact(runtime_subset s bs tx msg fence first _ _ Group (fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _ (conj Rows _))))).
+ refine(cache_owned_return s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold segment_apart in *;lia.
+ intros b len Bad;contradiction.
+ intros q Bad;contradiction.
Qed.
End Qli.

Module QcEG.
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
Import Qaw Qbj Qas QbU Qyu Qbd Qco QaQ Qar QbV QzL.
Open Scope N_scope.

 
Lemma message_reserve_extra {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns extra pl0 rows0 n0 bo0 arr0 buf0:
ordinary_mark_layout bs pl0 rows0 n0 bo0 arr0 tx log buf0 extra s ->
(forall b len,extra b len ->w2n b+len<=w2n msg) ->
message_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
warmed_message_tables s msg fence first ->
runtime_tables_owning s bs tx msg fence first (fun b len=>
message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len).
Proof.
intros ((hp0 & o & f & H0 & _ & _ & _ & _ & _ & _ & B0 & T0 & _ & Old & _) & Ext & Apart) End (hp & old & fresh & warm & H & A & Cap & BT & TF & FM & MF & FH & Bs & Ts &
Bl & Tx & W & Group & ND & Bounds) Sub (h & wm & _ & _ & _ & _ & _ & _ & B & G & _ & Floor).
assert(Eq:warm=wm).
{ refine(bound_instance_list_unique s hp h msg _ warm wm W B _ _).
- intros r I;exact(proj1(proj1 Group r (in_or_app _ _ _ (or_intror I)))).
- intros r I;exact(proj1(proj1 G r I)). }
subst wm.
 
assert(EO:old=o).
{ refine(bound_instance_list_unique s hp hp0 bs _ old o Bl B0 _ _).
- intros r I;exact(proj1(proj1 Group r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- intros r I;exact(proj1(proj1 Old r (in_or_app _ _ _ (or_introl I)))). }
assert(EF:fresh=f).
{ refine(bound_instance_list_unique s hp hp0 tx _ fresh f Tx T0 _ _).
- intros r I;exact(proj1(proj1 Group r (in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- intros r I;exact(proj1(proj1 Old r (in_or_app _ _ _ (or_intror I)))). }
subst o f.
apply seed_owned_runtime_tables.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(Ready & Away).
split;[exact Ready|].
intros b len c k [R|X] Seg;[exact(Away b len c k(Sub b len R)Seg)|].
apply in_app_or in I as[L|R];[exact(Apart hp0 old fresh H0 B0 T0 Old r L b len c k X Seg)|].
specialize(Floor r R);specialize(End b len X).
pose proof(proj1(instance_span s hp r c k Ready Seg));left;lia.
- intros b len [I|X];[exact(Bounds b len(Sub b len I))|exact(Ext hp H b len X)].
Qed.
End QcEG.

Module QNc.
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
Import HostMemory.
Import Qaw QfF Qcx QhU QbwN Qb6 Qas QaAe QlG Qah Qzr QQO Qap Qbu QaE Q8N QaL QQ QcO Qyu QCx QjS Ql9 Qaf QJ QHW Qli QcEG Qco Qa5 QN Qam Qar QG QH9 Qaz Qad QzL Qdo.
Open Scope N_scope.
Local Definition warm_cut:=before_mark process_message_binding environment_allocation.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(QcO.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma warm_world_check:
List.forallb(Qah.entry_ok (strlit "ws") warm_member)(functions guestAst)=true /\
keeps_key (strlit "ws") warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Lemma warm_world_count {F}(e site:state 64 F):
code e=guest_table ->caller_path process_message_binding invoke_message site environment_allocation e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(run_keeps_key _ _ (proj1 warm_world_check)(warm_cut,e) C (proj2 warm_world_check) _ t Run).
Qed.

Definition admission_cache {F}(e:state 64 F)bs pl rows n bo arr tx log buf:=
exists world item,w2n sponge_frontier<=w2n world /\witness_storage_cache e tx world item /\
cache_placed e world bs /\
(forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\segment_apart log journal_bytes c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)e.

Lemma admission_cache_ready {F}(start site e:state 64 F)lower bs pl rows n bo arr tx log buf msg fence first owns pl0 rows0 n0 bo0 arr0 buf0:
mapped start ->admission_route start site e lower ->w2n sponge_frontier<=w2n bs ->
message_tables_owning site bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
warmed_message_tables site msg fence first ->
admission_cache e bs pl0 rows0 n0 bo0 arr0 tx log buf0 ->
creation_cache site bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M (pre & mid & Root & Fresh & ToE & Path & Time & Heap & Fr & Keep) Base Tables Sub Warm
(world & item & Low & Cache & Place & Gap & Layout).
assert(R:reached QG.entry_call start(transaction_after_fresh false)mid).
{ rewrite tx_body_split in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
pose proof(path_code _ _ (path_code _ _ (proj1 M) _ _ R) _ _ (cut_path_reaches _ _ _ _ _ ToE))as Code.
assert(First:first_before environment_mark process_message_binding(transaction_after_fresh false)=Some environment_allocation)
by(vm_compute;reflexivity).
destruct(split_caller_path environment_mark process_message_binding _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Head ToE)as ->.
destruct Fr as((h & t & H & T & Growth) & _ & Dom & Byte & Globals).
pose proof Tables as(top & _ & _ & _ & Ptr & Al & Cap & _ & TF & FM & _ & _ & _ & Ts & _).
unfold heap_ptr_at in T;rewrite Ptr in T;injection T as <-.
pose proof(Globals (strlit "ts")(or_introl eq_refl))as Gt.
specialize(Heap tx ltac:(now rewrite <-Gt) h H).
assert(Before:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low).
pose proof(cache_regions_fit e tx world item Before Cache)as Fit.
specialize Keep with (h:=h).
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a).
{ intros a L U;exact(Keep a H ltac:(lia) U). }
exists world,item;split;[|split;[|split;[|split]]].
- intros c k S;pose proof(Fit c k(or_intror S))as(_ & _ & B).
split;[exact(proj1(Gap c k S))|split;right;lia].
- apply(placed_cache_frame e site tx world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- exists top;refine(conj Ptr(conj Al(conj Cap(conj Before _)))).
refine(cache_regions_frame e site tx top world item Cache ltac:(lia) (warm_world_count e site Code Tail) Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_ & _ & B).
apply(Keep a H);unfold contained_word in Cell;[|lia].
destruct Seg as[(-> & _)|S];[lia|].
destruct Cache as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ S);lia.
- intros c k S;exact(proj1(proj2(Gap c k S))).
- refine(message_reserve_extra site bs pl rows n bo arr tx log buf msg fence first owns(cache_regions world item) pl0 rows0 n0 bo0 arr0 buf0
_ _ Tables Sub Warm).
+ refine(ordinary_mark_layout_older e site bs pl0 rows0 n0 bo0 arr0 tx log buf0 _ h top Layout _ H Ptr (proj1 Growth) Dom Byte Old).
exact(active_table_frame e site bs pl0 rows0 n0 bo0 arr0 tx log _ h top (proj1 Layout) H Ptr Al Growth
(Globals _ (or_intror(or_introl eq_refl))) Gt Dom Byte Old).
+ intros b len S;pose proof(Fit b len S)as(_ & _ & B);lia.
Qed.
End QNc.

Module QcEH.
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
Import HostMemory.
Import SourceSemantics.
Import Qcx QhU QY Qap QaE Qyu Qbd QNc Qam Qar Qaz Qad Qdo.
Open Scope N_scope.

 
Lemma reserve_high_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item regions:
w2n sponge_frontier<=w2n world ->witness_storage_cache s tx world item ->
cache_placed s world bs ->
(forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\segment_apart log journal_bytes c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
(forall c k,instance_segments item c k ->w2n(block_key_address bs)+64<=w2n c ->regions c k) ->
admission_cache s bs pl rows n bo arr tx log buf.
Proof.
intros Low Cache Placed Gap (Active & _ & Apart) High.
exists world,item;refine(conj Low(conj Cache(conj Placed(conj Gap(conj Active _))))).
pose proof(cache_regions_fit s tx world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
split.
- intros h H b len Region;destruct(Fit _ _ Region)as(L & Size & End).
destruct Active as(top & _ & _ & Ptr & _ & _ & _ & Bound & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia.
- intros h old fresh H Bl Tx Group r I b len c k Region Sg.
destruct(Fit _ _ Region)as(L & _).
assert(Below:w2n b+len<=w2n bs \/regions b len).
{ destruct Region as[(-> & ->)|Seg].
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Placed as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->;left;lia.
- destruct(proj1(Gap _ _ Seg))as[Early|Late];[now left|right;exact(High _ _ Seg Late)]. }
destruct Below as[Early|Late];[|exact(Apart h old fresh H Bl Tx Group r I b len c k Late Sg)].
destruct(proj1 Group r I)as(_ & Away).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)c k).
{ apply Away;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
Qed.
End QcEH.

Module QbYK.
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
Import HostMemory.
Import SourceSemantics.
Import Qcx QhU QY Qap QaE Qyu Qbd QNc Qam Qar Qaz Qad Qdo.
Import QcEH QmB QjS.
Open Scope N_scope.

 
Definition admission_regions (bs world:word 64) item (base:word 64->N->Prop) b len:=
base b len \/ (b=world /\len=w2n bs-w2n world) \/
(instance_segments item b len /\w2n(block_key_address bs)+64<=w2n b).

Lemma admission_region_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item base:
witness_storage_cache s tx world item ->cache_placed s world bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(admission_regions bs world item base)s.
Proof.
intros (_ & (_ & Slot) & _ & Room & _) (_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _)
(_ & Ext & Apart) (Active & Size & Sep).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split;[exact Active|split].
- intros h H b len [B|[(-> & ->)|(Seg & _)]];[exact(Size h H b len B)| |exact(Ext h H b len(or_intror Seg))].
destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min & _).
destruct Active as(top & _ & _ & Ptr & _ & _ & Start & End & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;lia.
- intros h old fresh H Bl Tx Group r I b len c k [B|[(-> & ->)|(Seg & _)]] Sg.
+ exact(Sep h old fresh H Bl Tx Group r I b len c k B Sg).
+ destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min & _).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)c k).
{ apply(proj2(proj1 Group r I));[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
+ exact(Apart h old fresh H Bl Tx Group r I b len c k(or_intror Seg)Sg).
Qed.

Lemma admission_region_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf world item base:
w2n sponge_frontier<=w2n world ->w2n bs<=w2n log ->
witness_storage_cache s tx world item ->cache_placed s world bs ->
(forall c k,instance_segments item c k ->
(w2n c+k<=w2n bs \/w2n(block_key_address bs)+64<=w2n c) /\segment_apart log journal_bytes c k /\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(admission_regions bs world item base)t ->
(forall b len a,admission_regions bs world item base b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a) ->
admission_cache t bs pl rows n bo arr tx log buf.
Proof.
intros Low Log Cache Placed Gap Name Dom Byte Layout Keep.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a L U;apply(Keep world (w2n bs-w2n world)a);[right;left;auto|unfold contained_word;lia|lia]. }
refine(reserve_high_cache t bs pl rows n bo arr tx log buf world item _ Low _ _ Gap Layout _).
- refine(cache_regions_frame s t tx tx world item Cache (N.le_refl _) Name Dom Byte _).
intros b len a [(-> & ->)|Seg] Cell.
+ apply Older;unfold contained_word in Cell;lia.
+ destruct(Gap b len Seg)as([Early|Late] & Sep & _).
* pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
apply Older;unfold contained_word in Cell;lia.
* apply(Keep b len a);[right;right;auto|exact Cell|unfold segment_apart in Sep;unfold contained_word in Cell;lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros a L U;apply Older;lia.
- intros;right;right;auto.
Qed.
End QbYK.

Module Qboo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Qcx QbwN QbG QdK QT Qah QU QQO Qap QcJ QQ Qcc QcO Qyu Q1a QY8 QKD Qx2 Qai QjS Qaf QJ Qc9 Qag QNc QbYK Qaa QN QG Qaz.
Open Scope N_scope.
Definition located_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf:=
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->witness_cache_after_workspaces start world) /\
admission_cache s bs pl rows n bo arr tx log buf.

Lemma located_cache_data {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf c dir floor:
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros M Data Dom Byte Scan (Work & world & item & Low & Cache & Place & Gap & Lc).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
split;[now rewrite Gl|].
exists world,item;refine(conj Low(conj _(conj _(conj Gap _)))).
- refine(cache_regions_frame s t tx tx world item Cache (N.le_refl _) _ Dom Byte _).
+ now rewrite Gl.
+ intros;now rewrite Mem.
- apply(placed_cache_frame s t tx world bs item Cache Place);intros;now rewrite Mem.
- exact(proj1(ordinary_lookup_data s t bs pl rows n bo arr tx log buf _ c dir floor M Data Dom Byte Lc Scan)).
Qed.

Local Definition read_cut:=function_body guestFn_get_account.
Local Definition read_calls:=Eval vm_compute in fwd_iter 22(QcO.callees read_cut).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Lemma read_world_check:
List.forallb(Qah.entry_ok (strlit "ws") read_member)(functions guestAst)=true /\
keeps_key (strlit "ws") read_member read_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Theorem account_located_cache input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key nib value (base:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out read_cut s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n log ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
(forall b len,base b len ->w2n bs<=w2n b) ->
query_owned base key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
evaluate(read_cut,s)=(Some(panSem.Return value),t) ->lower<=clock t ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Out Here Nib NB SB Floor Log Cell Buf Code High Q Name Layout Scan Run Time
(Work & world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & _ & w & K & Bound).
pose proof Nib as AtNib.
rewrite(output_descendant_nibble_origin input ctxt s0 k out s _ D Out Here)in Nib.
change(FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as <-.
set(regions:=admission_regions bs world item base).
assert(Cover:forall b len,regions b len ->w2n w+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ pose proof Cache as(_ & _ & _ & Room & Ready).
intros b len [B|[(-> & _)|(Seg & _)]];[specialize(High b len B);lia|lia|].
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
pose proof(reached_trans _ _ _ _ _ _ Out Here)as At.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ At)as Cs.
pose proof(run_keeps_key _ _ (proj1 read_world_check)(read_cut,s) Cs (proj2 read_world_check) _ t Run)as Gl.
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor regions w key value
D At AtNib NB SB ltac:(lia) ltac:(lia) Cover Cell Buf Code U P
(admission_region_layout s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
Scan Query Name Run Time)as(Lt & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[rewrite Gl;exact Work|].
exact(admission_region_cache s t bs pl rows n bo arr tx log buf world item base Low Log Cache Place Gap Gl Dom Byte Lt
(fun b len a R W _=>Keep b len a R W)).
Qed.
End Qboo.

Module QXA.
Import QhU Qap QjX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QceG QapR QlG QMp Qav Qzr Qhx Qaf6 Qak QaO QaL QQ QYG QaeL QRL Qab Qai Ql9 QcB QJ Qaa QN QG QH9 Qch Qad Qao Qbs Qqh Qdp.
Import QcZd Qboo QNc Qcx QmB Qdo QjS Qc9 QaE Qag QbN Qas Qaz QY QKu Qyu Qam Qar Qbg.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,witness_cache_after_workspaces start world /\
witness_storage_cache m tx world item /\cache_placed m world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)m) ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->
lower<=clock p ->caller_table_links p ->
forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Index Source Head Tail Time Live tx' log' buf' J' B' Group'.
destruct(Source tx' log' buf' J' B' Group')
as(world & item & Work & Cache & Place & GapC & Layout).
destruct Index as(Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap).
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.

rewrite J' in Journal;injection Journal as <-;rewrite B' in Name;injection Name as <-.
pose proof Group' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T' & _).
pose proof Group as(h & _ & _ & H & _ & _ & _ & TxFit & _ & T & _).
rewrite T' in T;injection T as <-.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & hcat & tabcat & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).

destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At ltac:(lia) Head)as(alloc & key & ToAlloc & Hp & Sender & Transfer).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx' log' buf' c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G & C & Words & Move).

pose proof Work as(Sponge & _ & (digits & HpD & Dig) & _).
assert(Digits:digit_workspace_before start world).
{ intros w Hw;unfold heap_ptr_at in HpD,Hw;rewrite HpD in Hw;injection Hw as <-;exact Dig. }
destruct(recovery_cache_words input ctxt s0 k pre m p lower world D U P Root Fresh Time Head Sponge Digits)
as(Gl & Keep).
specialize(Keep alloc key ToAlloc Hp).
pose proof G as(h0 & _ & _ & H0 & _ & _ & _ & TxKey & _).
unfold heap_ptr_at in H0;rewrite Hp in H0;injection H0 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_domain _ _ _ _ A)as Dom.
pose proof(reached_byte_order _ _ _ _ A)as Byte.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx' ->
(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory p a=memory m a).
{ intros a L U0 Away;rewrite Keep by lia;exact(Words h a H Away ltac:(lia)). }
pose proof Cache as(Bind & (_ & Slot) & _ & Room & Ready).
pose proof Place as(loCache & hiCache & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- intros w W;rewrite Gl,Bind in W;injection W as <-;exact Work.
- exists world,item;split;[exact Sponge|split;[|split;[|split]]].
+ refine(cache_regions_frame m p tx' tx' world item Cache (N.le_refl _) Gl Dom Byte _).
pose proof(cache_regions_fit m tx' world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Sponge) Cache)as Fit.
intros b len x S W;pose proof(Fit b len S)as(_ & _ & Top).
destruct S as[(-> & ->)|Seg];unfold contained_word in W.
* apply Older;lia.
* pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg).
pose proof(proj1(proj2(proj2(GapC b len Seg))));apply Older;lia.
+ exists loCache,hiCache;split;[exact Min|].
apply(cache_bounded_frame m p world bs loCache hiCache (table_address item) Forest Eq Room).
intros x L U0;apply Older;lia.
+ intros b len Seg;destruct(GapC b len Seg)as(L & J & _ & Sides);exact(conj L(conj J Sides)).
+ destruct(Transfer bs pl rows n bo arr tx' log' buf' c dir floor _ ltac:(lia) ltac:(lia)
(Move _ Layout) C)as(_ & _ & (Active & Size & Apart) & _).
split;[exact Active|split].
* intros top Ptr0 b len R;exact(Size top Ptr0 b len(or_introl R)).
* intros top old fresh Htop Bl Tr Gr q I b len x k0 R;exact(Apart top old fresh Htop Bl Tr Gr q I b len x k0(or_introl R)).
Qed.
End QXA.

Module Qs1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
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
Import QapR Qcx QhU QbwN Qa3 QlG Qah Qav QQO Qap QE6 QbU Qak QaO QaE QQ QcO Qa2 Qai Qaf QcB QJ Qc9 QXA QN Qam Qar QG Qaz Qdi QiX Qad QaS QbV Qae Qdo.
Open Scope N_scope.

Local Definition fresh_calls:=Eval vm_compute in fwd_iter 12(QcO.callees QcB.fresh_tx_call).
Local Definition fresh_member f:=List.existsb(fun g=>bool_decide(f=g))fresh_calls.
Lemma fresh_world_check:
List.forallb(Qah.entry_ok (strlit "ws") fresh_member)(functions guestAst)=true /\
keeps_key (strlit "ws") fresh_member QcB.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Definition prior_cache (start pre:state 64 HostMemory.HostMemory) (bs bo arr log:word 64) :=
exists hp world item old,heap_ptr_at pre hp /\witness_cache_after_workspaces start world /\
witness_storage_cache pre hp world item /\cache_placed pre world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
List.Forall2(represents_block_row pre bs)(block_rows++[account_index_table])old /\
instance_group pre hp(cache_regions world item)old.




Import Qyu Qas QbN.
Lemma prior_cache_allocate (start pre m:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start QcB.fresh_tx_call pre ->
lower<=clock pre ->evaluate(QcB.fresh_tx_call,pre)=(None,m) ->
prior_cache start pre bs bo arr log ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,witness_cache_after_workspaces start world /\
witness_storage_cache m tx world item /\cache_placed m world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)m.

Proof.
intros M Base U P At Time Fresh Seed Active.
destruct Seed
as(hp & world & item & old & H & Work & Cache & Place & Gap & Bl & Group).
destruct(fresh_call_block_frame start pre m lower M Base At U P Time Fresh)as(tx0 & Ptr & T & (_ & Dom & Byte & Words)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Active as(_ & _ & _ & _ & _ & _ & Bt & _ & _ & T0 & _).
rewrite T in T0;injection T0 as <-.
destruct(fresh_record_geometry start pre m M Base At Fresh)as(addr & stop & Lo & Next & T1 & Q & Al & Span & Tables).
rewrite T in T1;injection T1 as <-.
pose proof Work as(Low & _).
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low).
pose proof(cache_regions_fit pre hp world item Min Cache)as Fit.
pose proof(run_keeps_key _ _ (proj1 fresh_world_check)(QcB.fresh_tx_call,pre)
(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_world_check) _ m Fresh)as Gl.
exists world,item;split;[exact Work|split;[|split;[|split;[exact Gap|]]]].
- refine(cache_regions_frame pre m hp hp world item Cache (N.le_refl _) Gl Dom Byte _).
intros b len x S W;destruct(Fit _ _ S)as(L & _ & Top);unfold contained_word in W;apply Words;lia.
- apply(placed_cache_frame pre m hp world bs item Cache Place);intros;apply Words;unfold sourceBase in Min;lia.
- split;[exact Active|split].
+ intros h Hh b len R;destruct(Fit _ _ R)as(L & Size & Top).
unfold heap_ptr_at in Hh;rewrite Q in Hh;injection Hh as <-;lia.
+ intros h os fs Hh O F0 Gr.
assert(B0:88<=w2n bs).
{ destruct Active as(top & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exact(proj1(Bounds bs 80 (or_introl(or_introl(conj eq_refl eq_refl))))). }
pose proof(block_bindings_older pre m bs hp old B0 Bt Dom Words Bl)as Bm.
pose proof(Fit world 40(or_introl(conj eq_refl eq_refl)))as(_ & _ & Wtop).
destruct(record_instances m hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
pose proof(extend_by_transaction pre m hp stop _ old fresh Group
(fun b len R=>proj2(proj2(Fit b len R)))ltac:(lia) ltac:(lia) Dom Byte Words Layout)as All.
assert(Eo:os=old).
{ refine(bound_instance_list_unique m h stop bs _ os old O Bm _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _ (or_introl I)))). }
assert(Ef:fs=fresh).
{ refine(bound_instance_list_unique m h stop hp _ fs fresh F0 Slots _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _ (or_intror I)))). }
subst os fs;intros r I b len x k0 R;exact(proj2(proj1 All r I)b len x k0(or_introl R)).
Qed.
End Qs1.

Module Qew.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QapR Qcx QhU Qa3 QlG QY Qk1 Qav Qap Qak QaO QQ Qpz Qa2 Qn2 Qai Qbd Qc9 Qs1 QN Qam Qar QG Qad Qap5 Qdo.
Import QmF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
Definition entry_cache (start pre:state 64 HostMemory.HostMemory) (bs arr:word 64):=
exists hp world item,heap_ptr_at pre hp /\witness_cache_after_workspaces start world /\
witness_storage_cache pre hp world item /\cache_placed pre world bs /\
forall b len,instance_segments item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b /\
represented_rows pre bs (fun old=>forall r,List.In r old ->
forall c k,instance_segments r c k ->segment_apart b len c k)).

Definition admission_entry_cache (start e:state 64 HostMemory.HostMemory) lower:=
forall pre m first bs pl rows n bo arr ws cells,
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
entry_cache start pre bs arr.

Import QT QbG QbX QXU QJ.

 
Lemma catalog_entry_prior input ctxt s0 k init p pre bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init init ->reached output_init init p pre ->
prior_withdrawal_catalog pre bo arr pl rows n bs cell ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
entry_cache start pre bs arr ->prior_cache start pre bs bo arr log.
Proof.
intros D start Init To Cat J (hp & world & item & H & Work & Cache & Place & Gap).
destruct Cat as((B & _) & (idx & Journal) & Indexed & top & directory & parts & records & zones & keybuf & floor & _ & _ & _ & _ & _ & Code & _).
destruct Journal as(_ & key & log0 & _ & _ & _ & K & J0 & _ & _ & Before & End & After & _).
rewrite J in J0;injection J0 as <-.
destruct Indexed as(hp0 & log0 & buf & old & r0 & H0 & J0 & _ & _ & _ & _ & Bl & Group & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
pose proof(initialized_output_storage_order input ctxt s0 k init _ pre bs key D Init To B K)as Order.
exists hp,world,item,old;refine(conj H(conj Work(conj Cache(conj Place(conj _(conj Bl _)))))).
- intros b len Seg;destruct(Gap b len Seg)as[Low|[High _]];unfold segment_apart;lia.
- split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready & Away);split;[exact Ready|].
intros b len c size Region Sg.
pose proof Work as(Low & _).
pose proof(cache_regions_fit pre hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache b len Region)as(L & _).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)c size).
{ apply Away;[unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in Prefix|-*;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Region as[(-> & ->)|Seg].
+ destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->;lia.
+ destruct(Gap b len Seg)as[Early|[_ Late]];[lia|exact(Late hp old Bl (fun q InQ=>proj1(proj1 Group q InQ)) r I c size Sg)].
Qed.

Theorem system_entry_prior input ctxt s0 k sys lower bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
lower<=clock sys ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
entry_cache start sys bs arr ->prior_cache start sys bs bo arr log.
Proof.
intros D start U P At Time Cat J Cache.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(observed_block_allocation _ _ start sys lower system_after_record M (declaration_base _ _ _ D) U P At Time)
as(other & init & Bo & Init & Ptr0 & To).
exact(catalog_entry_prior input ctxt s0 k init _ sys bs bo arr pl rows n cell log D Init To Cat J Cache).
Qed.
End Qew.

Module QqT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QrQ Qcx QmB QY QT Qah QU QbX Qap QrY QlE QpC QQ Qai Qaf QcB QJ Qs1 Qew QN Qar QG Qdi QiX Qad Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Lemma sparse_entry_cache (start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
prior_withdrawal_catalog s bo arr pl rows n bs c ->w2n bs<=w2n arr ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
block_words_frame s t hp bs ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep (h & world & item & Ptr & Work & Cache & Place & Gap).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg [L R];specialize(Fit b len Reg).
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_ & _ & (h & log & buf & items & r & H0 & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
unfold heap_ptr_at in H0;rewrite H in H0;injection H0 as <-.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(sparse_frame_block_rows s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.

Theorem ancestor_entry_cache (start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:
mapped s ->evaluate(history_ancestor_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M Run C Before Sep.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir))) b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold heap_ptr_at in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:has_word en(strlit "offset")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(ancestor_return_word_frame en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
refine(sparse_entry_cache start s (set_locals(locals s)last)bs pl rows n bo arr cell hp hp C Before H _ (N.le_refl _) Dom Byte _ _ Sep).
- unfold heap_ptr_at;cbn[set_locals globals];rewrite(proj1(Effects bs ltac:(lia)));exact H.
- cbn[set_locals globals];now rewrite(proj1(Effects bs ltac:(lia))).
- intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem fresh_entry_cache (start s t:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock s ->
reached QG.entry_call start QcB.fresh_tx_call s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->
entry_cache start s bs arr ->entry_cache start t bs arr.
Proof.
intros M B U P Time At Run C Before Cache.
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(h & H & Tx & _ & Dom & Byte & Older).
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & _ & _ & T & Ptr & _ & Cap & _).
rewrite Tx in T;injection T as <-.
refine(sparse_entry_cache start s t bs pl rows n bo arr cell h stop C Before H Ptr ltac:(lia) Dom Byte _ _ Cache).
- exact(run_keeps_key _ _ (proj1 fresh_world_check)(QcB.fresh_tx_call,s)
(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_world_check) _ t Run).
- intros a L E _;exact(Older a L E).
Qed.
End QqT.

Module QcZS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF QXb.
Import QvX.
Import Qcq Qsp Q2y.
Import Qg2 QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.
Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL Qke QJd Qto Qd4.
Import Qa3.
Import QD4.
Import Qhn QkB Qa2.
Import QhL QQb.
Import QaH QjA Qi5 Q21 QbE.

Import QbN QbU Qbd QbV Qgo Qxt QMM Qap Qgn QbX.

Import Qdp QJv QfO.
Import Qfy Qaz.
Lemma scratch_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
pose proof(Apart _ _ _ _ (active_key_region bs pl rows n bo arr tx log builder) Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold segment_apart in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma scratch_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->
(exists hp stop,heap_ptr_at s hp /\heap_ptr_at t stop /\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group BoLo ArrLo (hp & stop & H & P & Le) Dom Byte GB GT Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(scratch_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H BoLo ArrLo I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(scratch_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End QcZS.

Module Qcp0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import QhT Qde QalZ QfI Qby QgF Qog.

Import QJv QfO QjS QaX.

Import QCx Qfy Q0M Qlf QqA QaA4 QPQ QER Qa9 QqR Qx2.
Import panLang.
Import QT Qdu Qj3 QbI.
Local Abbreviation body:=(function_body guestFn_get_code).


Import QUd Q8Q Qit QcZS QclJ Qdp.
Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (ordinary_mark_layout bs pl rows n bo arr tx log buf extra (F:=F)).
Local Abbreviation addr:=(block_key_address bs).
Lemma code_mark_links (s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
caller_table_links s ->caller_table_links t.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Le:layout en)by(change(layout(state_frame en));rewrite Entry;exact Layout).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,extra b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }

apply(caller_table_links_frame fin t Exit).
exact(admission_set_links bs pl rows n bo arr tx log buf extra en fin false row (table_address item) addr (n2w 1) rv
Le (caller_table_links_frame s en Entry Links) ltac:(intro E;discriminate E) Member Se Me T K V Fit Query Body).
Qed.

Theorem code_lookup_links (s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(get_code_storage_key_transition s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- exact(caller_table_links_data s t Data Dom Byte Links).
- pose proof(ordinary_key_scratch_layout s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
apply(caller_table_links_data mid t Final Df Bf).
apply(code_mark_links u mid (path_mapped _ _ _ _ M At) Lu Own Bound K Mark).
pose proof Layout as((h & _ & _ & H & _) & _).
assert(Hu:heap_ptr_at u h)by(unfold heap_ptr_at;now rewrite Gl).
refine(scratch_caller_links s u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low Bound
(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _))))) Dom Byte _ _ (fun h0 x _ _ _=>Around x) Links);now rewrite Gl.
Qed.
End Code.
Import QKu QVM Qn2 QbG Qbb Qcb.
Theorem admission_get_code_links input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(output_storage_key_binding input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
refine(code_lookup_links bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) Layout _ Key ltac:(lia) ltac:(lia) Run Links).
left;split;[apply active_key_region|lia].
Qed.
End Qcp0.

Module Qcfc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.

Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl.
Local Abbreviation mark:=(binding_name "sender").
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import QclG QpK QQO Qc0 Qbr Qkz QaV Qou Qbb Qn2 Qah QbG QakR Qt2.
Local Abbreviation body:=(blob_price_body).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Local Example keep_names:writer_keys_ok price_member names body=true.
Proof. vm_compute;reflexivity. Qed.


Import QaDk Qdp.
Theorem admission_blob_links input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body s ->
w2n bs<=floor ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Cs.
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(owner & ws & B & W & Space).
pose proof Layout as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _ & _ & Bs & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 Qou.block_pointer_after_init) _ _ _ _ Cs
(proj2 Qou.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as <-.
assert(Ws:FLOOKUP(globals s)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st body s Cs eq_refl Full));exact W. }
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)
by(intros a Above;exact(blob_price_high_words start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;
specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run). }
assert(Ht:heap_ptr_at t h)by(unfold heap_ptr_at;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Grp:active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(active_table_frame s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia)
(Names _ (or_intror(or_introl eq_refl))) (Names _ (or_intror(or_intror(or_introl eq_refl))))
Dom Byte (fun a L _=>High a L)). }

exact(older_caller_links s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Grp h h H Ht
(N.le_refl _) Dom Byte (fun _ x _ L _=>High x L)).
Qed.
End Qcfc.

Module Qb6g.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.

Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl.
Local Abbreviation mark:=(binding_name "sender").
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Import Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG.
Import QaBu QazA Qap0 QcDO Qlf Qfy Qn2 Qcb.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control fee_primitive allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.


Import Qcp0 Qcfc Q8Q Qit Qdp.
Theorem linked_admission_suffix input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\caller_table_links u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 key ->w2n tx<=w2n key ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr (L & C & W);split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(caller_table_links_frame u v Fr W)]. }
assert(Calls:lexical_frame_calls checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as(L & Scan & W).
apply(Frame z (state_frame z) eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(function_body guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec)as(Lz & Cz & _);refine(conj Lz(conj Cz _)).

exact(admission_get_code_links input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec W).
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);refine(conj Lz(conj Cz _)).

exact(admission_blob_links input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec W).
- rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);refine(conj Lz(conj Cz _)).

exact(caller_table_links_data en z Data Dom Byte W). }
apply(Frame (state_frame t) t eq_refl).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I (Frame s (state_frame s) eq_refl Initial)).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control checked_account_tail s pair p Sp).
Qed.
End Qb6g.

Module QbEM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.

Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qb6 Qcl.
Local Abbreviation mark:=(binding_name "sender").
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Import Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG.
Import Q5h Q7c Qzr Qcy.
Local Abbreviation check := (function_body guestFn_check_transaction).
Import Q2O QagM QbYr QalD QLS Q8u.
Import QaeY QbYs QbYt QdJ QjX.
Import QcDP QcDQ Qap0 QaPQ.

Import Q8Q Qb6g Qit Qdp.
Theorem price_binding_links input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
has_word p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows p tx h ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links p ->exists bound,child_run admission_binding p after_check bound /\caller_path environment_mark environment_allocation e after_check bound /\

caller_table_links bound.
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Q2O.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q2O.check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_linked_tail input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P (reached_trans _ _ _ _ _ _ Out Here) Run ltac:(lia) SB Floor ltac:(lia) Low Buf ltac:(lia) Se Al HKey Empty Q Lp Ce (caller_table_links_frame p en eq_refl Links))
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm & Live).
pose proof Empty as(_ & Htx & _).
destruct(linked_admission_suffix input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Low Buf Code Tx Al ltac:(lia) End (conj Lm(conj Cm Live)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].

exact(caller_table_links_frame last bound Final Sz).
Qed.
End QbEM.

Module Qdx6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.

Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qcl.
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Import Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG.
Import Q5h Q7c Qzr Qcy.
Import Q2O QpH.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Q5z QaPR QLS Qcg.
Import QbAN QaeY QbI5 QdJ.
Import QbNs QazA Qap0.

Import QbtJ Q8Q Qit Qdp.
End Qdx6.

Module Qbdu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.
Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qcl.
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Import Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QbG.
Import Q5h Qzr.
Import Q2O QpH.
Import Q5z QfZ Qbr QaV Qkz QTJ.
Import Q8O Qaiz Q26 QLS Qah QfE Qbb QH9 Q7c QGp.
Import QaeY Qahi QdJ QjX Qlf Qcb Q8u.
Import QaPQ Qa3i Qbg8 Qap0.
Import Qbg9 QauT QagM.
Import QMp.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaO Qao QcR Qb3 QpU QlE QcB QbX QtE QEN Qms QY Qad Qae QdX Qax.
Import QkJ Qac QIj QRd QG3.
Import Ql9 QhZ QM5 QbN Qas QdK QaL QeC Qa5 Qjr Qbx Qat Q0K Qcy Qbi QaA QaY QbB.
Import Parameters.
Import QbX QH5 QdK QcB QbN Qas Qao QG QN QT QJ Qaf QQ Qab Qaa Qai QaY QbQ Qad QaA.
Import Ql9.
Import Qahl QGp.
Import QaeL Qaf6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Import QapR QbEM Qdp.

Import Qdx6 QFA Qcd.

Import Q2O.
Lemma price_child_unique {F}(p x y:state 64 F):
code p=guest_table ->child_run admission_binding p after_check x ->
child_run admission_binding p after_check y ->x=y.
Proof.
intros M A B.
assert(No:forall ls rt,QJ.entry_call p(strlit "check_transaction")tx_args after_check ls rt ->False).
{ intros ls rt (vs & Args & Look & _).
pose proof(mapped_body p _ _ _ _ _ _ _ _ M ProofBatch0076.Q2O.check_decl Look)as E.
vm_compute in E;discriminate E. }
unfold admission_binding in A,B.
inversion A;subst;[exfalso;eapply No;eassumption|].
inversion B;subst;[exfalso;eapply No;eassumption|].
match goal with E:QJ.entry_call ?st ?f ?args ?a ?ls ?rt,G:QJ.entry_call ?st ?f ?args ?b ?ms ?sh |- _=>
destruct(call_child_deterministic _ _ _ _ _ _ _ _ _ E G)as[? ?];subst end.
congruence.
Qed.
End Qbdu.

Module Qbxo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.

Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qcl.
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Import Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG.
Import Q5h Q7c Qzr Qcy.
Import Q2O QpH.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Import Q5z QaPR QLS Qcg.
Import QbAN QaeY QbI5 QdJ.
Import QbNs QazA Qap0.

Import QbtJ Q8Q Qit Qdp.
Theorem second_account_linked_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links p ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\caller_table_links bound /\
(forall storage,w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Q5z.shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark environment_mark _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge environment_mark environment_allocation e s (strlit "acct") One (strlit "get_account")
[Var Local(strlit "sender")] second_account_tail eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s)) in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
assert(Here:reached output_init out(function_body guestFn_get_account) en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(caller_table_links_data p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Links)as Live.
destruct(admission_account_links input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce (caller_table_links_frame s en eq_refl Live) Q Name Run ltac:(lia))as(Lz & Cz & LinksZ).

split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(caller_table_links_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) eq_refl LinksZ)|]]].
intros storage Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee).
Qed.
End Qbxo.

Module Qbhj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.

Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qcl.
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Import Q3m QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QaA QbG.
Import Q5h Q7c Qzr Qcy.
Import Q2O.
Import QasR Q06 Qa1Q QpH Qbk.
Import QaPR Qa8u.
Import Qblv Qbg7 Q8u QaE Qn2 Qcg.
Import Qa96 Q5z QTu QJ9 Qdy Qcj QLS Q4b QaJ5.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Local Definition edit_name (balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args (balance:bool):list(exp 64):=if balance then [Var Local(strlit "sender");Var Local(strlit "bal")] else [Var Local(strlit "sender")].
Local Definition edit_params (balance:bool):=if balance then [(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])] else [(strlit "addr",One)].
Local Definition allowed f := bool_decide(f=edit_name false) || bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control fee_primitive allowed cut=true /\
(keeps_local(strlit "sender")cut && nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\
FLOOKUP guest_table(edit_name balance)=Some(edit_params balance,(sender_edit_body balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance (caller:state 64 F) args body ls rt key:
code caller=guest_table ->args=edit_args balance ->has_word caller(strlit "sender")key ->
QJ.entry_call caller(edit_name balance)args body ls rt ->
body=sender_edit_body balance /\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C -> S (vs & A & Look & Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold has_word in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as <-|discriminate A].
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as <-;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.


Import Q8Q Qit Qcfc Qdp.
Local Abbreviation watch:=(caller_table_links (F:=HostMemory.HostMemory)).
Theorem admission_edit_links input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->

(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->watch u ->watch v) ->

inv s ->watch s ->inv e /\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wedit Init StartW.
set(pair:=fun u=>inv u /\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Before & Last).
destruct(before_mark_clock _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr ((Lu & Cu & Eu) & Wu);split;[|exact(caller_table_links_frame u v Fr Wu)]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins environment_mark second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 edits_checked) At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia) SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner (proj1(Names _ _ Inner)) Name (conj L(conj Scan Empty)) Exec ltac:(lia) JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
split;[|exact(admission_blob_links input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec Wu)]. exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
split;[|exact(caller_table_links_data en z Data Dom Byte Wu)]. split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1 edits_checked) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init StartW))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.
End Qbhj.

Module Qcfd.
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
Import QbN QpK QY Qah QHG QFE QQO QZ QaE QoG QiL QclG QGr QIk QN Qam Qar QaJ Qad QaS Qdp.
Open Scope N_scope.

Lemma price_journal_keep {F}(en z:state 64 F) result:
code en=guest_table ->evaluate(blob_price_body,en)=(result,z) ->
FLOOKUP(globals z)journal_key=FLOOKUP(globals en)journal_key /\
FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr").
Proof.
assert(Ok:writer_keys_ok price_member [journal_key;strlit "heap_ptr"] blob_price_body=true)
by(vm_compute;reflexivity).
intros C Run;unfold writer_keys_ok in Ok;cbn[List.forallb]in Ok.
apply Bool.andb_true_iff in Ok as(A & Rest);apply Bool.andb_true_iff in Rest as(B & _).
apply Bool.andb_true_iff in A as(Cl & Sf);apply Bool.andb_true_iff in B as(Cb & Sb).
split;[exact(run_keeps_key _ _ Cl(blob_price_body,en) C Sf _ _ Run)
|exact(run_keeps_key _ _ Cb(blob_price_body,en) C Sb _ _ Run)].
Qed.
Local Opaque evaluate guestAst guest_table.

Lemma admission_owner_high {F}(e site:state 64 F)bs pl rows count bo arr tx log builder:
active_block_transaction_tables e bs pl rows count bo arr tx log builder ->
caller_table_links e ->w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n bs<=w2n a ->memory site a=memory e a) ->
owner_journal e tx log ->owner_journal site tx log.
Proof.
intros (hp & _ & _ & Ptr & _ & _ & _ & Bound & Bs & Ts & _) Links Low Below Key Hp D B Mem
(Old & n & Count & Room & Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Last:heap_ptr_at site hp)by(unfold heap_ptr_at;rewrite Hp;exact Ptr).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a)by auto.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(owner_hist_keep_c e site tx log hp n hp n Ptr Count (N.le_refl _) Old Last (N.le_refl _) Next D B _ Cells _).
+ intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & H).
pose proof(reusable_segment_above_address e hp r b len (proj1 T) Seg)as Min.
assert(Floor:w2n tx+72<=w2n(table_address r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields (Build_record_table 16 20 24 32) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 48 32 32 8) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 64 52 56 8) _ ltac:(cbn[tx_rows List.In];tauto) S). }
unfold contained_word in In;apply Keep;lia.
+ intros i off Lt H;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qcfd.

Module QCo.
Import QaV Qcc QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qcfc Qbhj Qit Q8Q Qbl QjU QTu QpK QbG Qdy QlG QdK QY QU Qcg Qav Qzr Qap Qbu Qak Q2L QaO QaE QgO QaL QQ Qyu Q4b QY8 Qa96 Q5z QLS Qx2 Qab Qai QJ QaY Qac Qcfd QGr QJ9 Qaa QN Qam QaJ5 Q8u Qa7 QG Qaz Qao Qdp.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Local Abbreviation cut := (before_mark environment_mark second_account_tail).
Local Abbreviation edit_name:=Qbhj.edit_name.
Local Abbreviation allowed:=Qbhj.allowed.
Local Abbreviation edits_checked:=Qbhj.edits_checked.
Local Abbreviation edits_bound:=Qbhj.edits_bound.

Definition fee_links {F} tx log (s:state 64 F):=caller_table_links s /\owner_journal s tx log.

Theorem admission_edit_tracked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
(forall u v rv,reached admission_binding price blob_price_body u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(blob_price_body,u)=(Some(panSem.Return rv),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->
forall b len a,regions b len ->contained_word b len a ->memory v a=memory u a) ->

w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->fee_links tx log u ->fee_links tx log v) ->

inv s ->fee_links tx log s ->inv e /\fee_links tx log e /\
(forall b len a,regions b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory e a=memory s a).
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Workspace Blob LowJ EndJ0 Wedit Init StartW.
set(kept:=fun u:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory u a=memory s a).
set(pair:=fun u=>inv u /\fee_links tx log u /\kept u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Before & Last).
destruct(before_mark_clock _ _ _ _ _ Path)as(last' & Before' & Clock);rewrite Before in Before';injection Before' as <-.
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia) Bo)
as(scratch & actual & _ & _ & Names).
destruct(Names _ _ Site)as(Js & _);rewrite J in Js;injection Js as <-.
assert(Frame:forall u v,state_frame v=state_frame u ->pair u ->pair v).
{ intros u v Fr ((Lu & Cu & Eu) & Wu & Prior);split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal memory Fr:memory v=memory u);exact(Prior b len a Reg InA Gap)];split;[exact(caller_table_links_frame u v Fr (proj1 Wu))|
refine(admission_owner_high u v bs pl rows n bo arr tx log _ (proj1 Lu) (proj1 Wu) LowJ EndJ0 _ _ _ _ _ (proj2 Wu));
try intros;rewrite ?(f_equal globals Fr:globals v=globals u),?(f_equal memory Fr:memory v=memory u);
try reflexivity;[exact(f_equal memaddrs Fr)|exact(f_equal be Fr)]]]. split;[change(ordinary_mark_layout bs pl rows n bo arr tx log buf regions(state_frame v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(storage_root_cells tx storage(state_frame v));rewrite Fr;exact Eu. }
assert(Calls:lexical_frame_calls cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(lreach_reached _ _ _ _ At)as R;pose proof(enter_observed_call cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(before_mark_call_origins environment_mark second_account_tail s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame (state_frame u) en eq_refl AtU)as((L & Scan & Empty) & Wu & Prior).
apply(Frame z (state_frame z) eq_refl).
pose proof(lreach_code _ _ _ _ (proj1 Ms) At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:has_word u(strlit "sender")key)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 edits_checked) At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu (eq_sym Eq) Addr Call)as(-> & Name).
pose proof(reached_return_time _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo (proj1(Names _ _ Inner)) Workspace SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz & Cz & _ & _ & Sl & Root) & _ & JournalEnd & Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|split;[|intros b len a Reg InA Gap;exact(eq_trans(Words b len a Reg InA Gap)(Prior b len a Reg InA Gap))];exact(Wedit balance en z val Inner (proj1(Names _ _ Inner)) Name (conj L(conj Scan Empty)) Exec ltac:(lia) JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+ apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N || apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+ apply bool_decide_spec in Bl;subst f;destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec)as(Lz & Cz & High).
pose proof L as((h & _ & _ & H & _) & _).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(price_journal_keep en z _ (proj1 Me) Exec)as(Key & Hp).
split;[|split;[|intros b len a Reg InA Gap;exact(eq_trans(Blob en z val Inner L Scan Exec High b len a Reg InA)(Prior b len a Reg InA Gap))];split;[exact(admission_blob_links input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out (reached_trans _ _ _ _ _ _ Price Inner) ltac:(lia) L Scan Exec (proj1 Wu))|
exact(admission_owner_high en z bs pl rows n bo arr tx log _ (proj1 L) (proj1 Wu) LowJ EndJ0 Key Hp Dom Byte High (proj2 Wu))]]. exact(conj Lz(conj Cz(storage_root_older bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia) Above Empty (fun a Lo _=>High a Lo)))).
- destruct Call as(vs & Args & Look & Tick);rewrite Cu in Look;pose proof(arithmetic_reader_sound 8 f Read vs pc ls rt Look en z _ (proj1 Me) Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz).
pose proof(f_equal snd Data:globals z=globals en)as Gl.
split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal fst Data:memory z=memory en);exact(Prior b len a Reg InA Gap)];split;[exact(caller_table_links_data en z Data Dom Byte (proj1 Wu))|
exact(admission_owner_high en z bs pl rows n bo arr tx log _ (proj1 L) (proj1 Wu) LowJ EndJ0
ltac:(rewrite Gl;reflexivity) ltac:(rewrite Gl;reflexivity) Dom Byte
ltac:(intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity) (proj2 Wu))]]. split;[exact Lz|split;[exact Cz|]];unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame (state_frame last)e(eq_sym Last)).
refine(checked_lexical_frame_control _ s pair (proj1 Ms) fee_primitive allowed Calls _ _ (proj1 edits_checked) s last _
(lr0 _ _)Before Logic.I (Frame s (state_frame s) eq_refl (conj Init (conj StartW (fun _ _ _ _ _ _=>eq_refl))))).
intros p Sp;apply frame_at_lexical_site;exact(primitive_frame_control cut s pair p Sp).
Qed.

Theorem admission_edit_journal input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage (regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\storage_root_cells tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->

w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall balance u v r,reached admission_binding price(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
inv u ->evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->fee_links tx log u ->fee_links tx log v) ->

inv s ->fee_links tx log s ->inv e /\fee_links tx log e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR LowJ EndJ0 Wedit Init StartW.
destruct(admission_edit_tracked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(intros en nib At Nib NB b len O;specialize(FloorR b len O);lia)
ltac:(intros u v rv At Layout Scan Run High b len a O CellA;apply High;specialize(FloorR b len O);unfold contained_word in CellA;lia)
LowJ EndJ0 Wedit Init StartW)as(Result & Links & _).
exact(conj Result Links).
Qed.
End QCo.

Module QbS9.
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
Import Qb6 Qah Qax QQO Qb3e Qbu QaE QiL Qxp Qbq QcO Q5z Ql9 QcB QJ QGr Qy5 QN QtD QaJ Qad QvP QaS QeZ Qdp.
Open Scope N_scope.

Local Definition before_fees (p:prog 64):=match p with
| Seq Skip (Dec k _ _ _) => bool_decide(k=strlit "blob_gas_fee")
| _=>false end.
Local Definition pre_fees:=before_mark before_fees(transaction_after_fresh false).
Local Definition fee_calls:=Eval vm_compute in fwd_iter 28(QcO.callees pre_fees).
Local Definition fee_member f:=List.existsb(fun g=>bool_decide(f=g))fee_calls.
Lemma fee_journal_check:
List.forallb(Qah.entry_ok journal_key fee_member)(functions guestAst)=true /\
keeps_key journal_key fee_member pre_fees=true /\
List.forallb(excluded_entry before_fees outside_transaction_entry)(functions guestAst)=true /\
checked_spine before_fees outside_transaction_entry(transaction_after_fresh false)=true /\
before_fees second_account_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Theorem admission_zero_journal {F}(pre mid q:state 64 F):
code pre=guest_table ->evaluate(QcB.fresh_tx_call,pre)=(None,mid) ->
reached(transaction_after_fresh false)mid second_account_tail q ->
FLOOKUP(globals q)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run To.
pose proof(child_code _ _ _ _ C (seq_right_run _ Skip _ _ Run))as Cm.
destruct fee_journal_check as(Closed & Rule & Ex & Check & Mark).
pose proof(spine_caller_path _ _ Ex _ Check _ _ _ Cm To Mark)as Way.
destruct(before_mark_state _ _ _ _ _ Way)as(t & Ev & E).
rewrite <-(f_equal snd E:globals t=globals q).
exact(eq_trans(run_keeps_key _ _ Closed (pre_fees,mid) Cm Rule _ t Ev)
(fresh_discard_resets_count pre mid C Run)).
Qed.

Lemma admission_owner_seed {F}(pre mid q:state 64 F)bs tx log:
code pre=guest_table ->evaluate(QcB.fresh_tx_call,pre)=(None,mid) ->
reached(transaction_after_fresh false)mid second_account_tail q ->
FLOOKUP(globals q)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals q)(strlit "ts")=Some(ValWord tx) ->
w2n log+journal_bytes<=w2n tx ->caller_table_links q ->owner_journal q tx log.
Proof.
intros C Run To Bs Ts End Links.
pose proof(admission_zero_journal pre mid q C Run To)as Zero.
destruct(Links bs tx Bs Ts)as(Floor & Linked & _).
split.
- intros hp count Ptr Name off I;rewrite Zero in Name;injection Name as <-.
assert(Spec:exists r,List.In r tx_rows /\record_offset r=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)
|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];
split;try reflexivity;cbn[tx_rows List.In];tauto. }
destruct Spec as(spec & Member & <-).
destruct(Linked spec Member)as(h & r & H & Slot & Ready).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Floor spec _ Member Slot)as Low.
exists r;exact(conj Slot(conj Ready(conj(journal_before_linked_row q hp log r Ready ltac:(lia))
(retained_keys_empty q log hp r)))).
- exists(n2w 0);exact(conj Zero(conj(N.le_0_l _)(journal_targets_empty q log _))).
Qed.
End QbS9.

Module QbJk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qbdu QapR Qbxo QfZ QbG QfE QlG QdK QT Qah QU Qav Qzr Qap Qaf6 QaV Qak QaO Qbb QaE Qbr QaL QQ Qcc Qyu Q26 QaeL QVM QKu Q8O QaPQ QLS Qn2 Qx2 Qai Qa3i Ql9 Qaf QcB QJ QCo QbS9 Qaa QN Qam QaJ5 Q8u QG Qaz Qao Qdp.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Definition sender_edits_journal (start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
reached QG.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price(sender_edit_body balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->

w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n bo ->
fee_links tx log s ->fee_links tx log t.

Theorem admission_to_environment_journal input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->

child_run admission_binding p after_check bound ->
caller_table_links bound ->

sender_edits_journal start lower ->forall tx log,
FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->fee_links tx log e.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Head Tail Edge0 Links Edits.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start QcB.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Q8O.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold has_word in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0 & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

assert(E:bound0=bound)by exact(price_child_unique p bound0 bound (path_code _ _ (proj1 M) _ _ Rp) Edge Edge0).
subst bound0.
destruct(second_account_linked_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Fit Q Sb Lb Cb Links)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupStorage).
pose proof(reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & actual & ScratchEnd & LogEnd & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia) Floor Order (conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_ & _ & _ & _ & _ & _ & _ & _ & Bq & Tq & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ q bs scratch D Ro
(reached_trans _ _ _ _ _ _ Site Second) Bq (proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(admission_owner_seed pre m q bs tx log PreCode Fresh
(reached_trans _ _ _ _ _ _ A Second) Bq Tq ltac:(lia) Mq)as Old.
assert(StepEdit:forall balance u v r,reached admission_binding p(sender_edit_body balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->has_word u(strlit "addr")key ->
(ordinary_mark_layout bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor /\storage_root_cells tx storage u) ->
evaluate(sender_edit_body balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+journal_bytes<=w2n bo ->
(forall b len a,regions b len ->contained_word b len a ->~(w2n log<=w2n a<w2n log+journal_bytes) ->memory v a=memory u a) ->
fee_links tx log u ->fee_links tx log v).
{ intros balance u v r R Jv ArgName (LayEd & ScanEd & EmEd) BodyEd TimeEd EndJ WordsEd.
exact(Edits out p u v balance r bs pl rows n bo arr tx log buf c dir floor key storage
Ro Site R BoP Jv ltac:(intros en nib R0 Nib NB b0 len [[_ Hi]|[-> ->]];lia)
ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf ltac:(lia) Fit Q ArgName LayEd ScanEd Order EmEd BodyEd TimeEd ltac:(lia) LogEnd).
}
destruct(admission_edit_journal input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order ltac:(intros b0 len [[_ Hi]|[-> ->]];lia) ltac:(lia) ltac:(lia) StepEdit (conj Lq(conj Cq Eq)) (conj Mq Old))
as((((_ & _ & _ & _ & _ & _ & _ & _ & _ & Te & _) & _) & _) & FinalLinks).
intros tx0 log0 T0 J1.
rewrite Te in T0;injection T0 as <-.
rewrite (proj1(Names _ _ (cut_path_reaches _ _ _ _ _ Tail)))in J1;injection J1 as <-.
exact FinalLinks.
Qed.
End QbJk.

Module Qcfe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QTu Qb6 QbG QdK QY Qah QU Qzr QQO Qap Qbu Qak Q1d QaE QcJ QaL QQ Qcc QcO Qyu QVM QKu Q5z QLS QKD Qx2 Qai QjS Qaf QJ Qc9 QNc QCo QbYK QbJk Qaa QN Qam QjX QG Qaz Qad Qao.
Open Scope N_scope.
Local Definition edit_cut:=before_mark environment_mark second_account_tail.
Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(QcO.callees edit_cut).
Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.
Lemma edit_world_check:
List.forallb(Qah.entry_ok (strlit "ws") edit_member)(functions guestAst)=true /\
keeps_key (strlit "ws") edit_member edit_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.
Lemma edit_world_count {F}(e site:state 64 F):
code e=guest_table ->caller_path environment_mark environment_allocation site second_account_tail e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(before_mark_state _ _ _ _ _ Path)as(t & Run & E).
rewrite <-(f_equal snd E:globals t=globals site).
exact(run_keeps_key _ _ (proj1 edit_world_check)(edit_cut,e) C (proj2 edit_world_check) _ t Run).
Qed.

Theorem admission_edit_cache input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let base:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding price ->
reached admission_binding price second_account_tail s ->caller_path environment_mark environment_allocation e second_account_tail s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned base key ->has_word s(strlit "sender")key ->w2n tx+72<=w2n storage ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
sender_edits_journal start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
storage_root_cells tx storage s ->fee_links tx log s ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->witness_cache_after_workspaces start world) ->
admission_cache s bs pl rows n bo arr tx log buf ->
admission_cache e bs pl rows n bo arr tx log buf /\fee_links tx log e.
Proof.
intros base D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
LowJ EndJ Edits Layout Scan Root Links Work (world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & (digits & Hp & Dig) & nib & K & Nib).
assert(Digits:digit_workspace_before start world).
{ intros w Hw;unfold heap_ptr_at in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;exact Dig. }
set(regions:=admission_regions bs world item base).
assert(Cover:forall b len,regions b len ->w2n world<=w2n b).
{ pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
pose proof Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
intros b len [[[_ High]|[-> ->]]|[(-> & _)|(Seg & _)]];try lia.
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W)]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price Site)))as Cs.
destruct(admission_edit_tracked input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Query Sender Above
ltac:(intros en w At W NB b len O;rewrite(output_descendant_nibble_origin input ctxt s0 k out en _ D Out At)in W;change(FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord w))in W;rewrite K in W;
injection W as <-;specialize(Cover b len O);lia)
ltac:(intros u v rv At _ _ Run _ b len x O InX;apply(initialized_blob_words input ctxt s0 k u v world rv D Digits
(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price At))Run);specialize(Cover b len O);unfold contained_word in InX;lia)
ltac:(lia) EndJ
ltac:(intros balance u v r R JU Arg ((Active & Ext & Apart) & Su & Ru) Run Time LogEnd Words;
refine(Edits out price u v balance r bs pl rows n bo arr tx log buf cell dir floor key storage Out Price R Bo JU
_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Arg _ Su Above Ru Run Time LowJ LogEnd);
[intros en w At W NB b len [[_ Hi]|[-> ->]];lia|
split;[exact Active|split;[intros h H b len O;exact(Ext h H b len (or_introl O))|
intros h old fresh H Bl Tr Gr q I b len x k0 O;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(or_introl O))]]])
(conj(admission_region_layout s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)(conj Scan Root)) Links)
as((Le & _) & Result & Keep).
split;[|exact Result].
destruct(before_mark_frame _ _ _ _ _ Path)as(last & Run & Fr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(admission_region_cache s e bs pl rows n bo arr tx log buf world item base Low ltac:(lia) Cache Place Gap
(edit_world_count s e Cs Path) _ _ Le Keep).
- rewrite <-(f_equal memaddrs Fr:memaddrs last=memaddrs e);exact Dom.
- rewrite <-(f_equal be Fr:be last=be e);exact Byte.
Qed.
End Qcfe.

Module QcEI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QbtJ Qit Q8Q QbP QbG Qjr QdK QT QU QbNs Qap Qbg Qak QGZ QaL QQ Qyu QY8 QVM QKu QaPQ Qx2 Qab Qai QJ QaY Qac Qboo Qey Qaa QN Qap0 QG Qaz Qao Qbs Qqh Qdp.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Local Abbreviation mark:=(binding_name "sender").
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Local Abbreviation acct := (function_body guestFn_get_account).
Theorem admission_sender_cached_tail input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
has_word s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows s tx h ->
query_owned regions key ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links s ->exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\
has_word next(strlit "sender")key /\sender_read_before_edit next tx key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\caller_table_links next /\
(w2n bs<=w2n log ->located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start next bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct ProofBatch0124.Q8Q.account_prefix as(Prefix & Pure).
destruct(checked_prefix_path _ _ _ _ Prefix check s s t rv (reached_root _ _) Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(arithmetic_prefix_data _ _ _ _ _ Path Pure (proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:has_word seen(strlit "sender")key)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Sender).
destruct(sender_read_nibble_order input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite ProofBatch0124.Q8Q.account_binding_shape in Sub,Seen.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(reached_return_time _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:sender_empty_rows en tx h).
{ apply(sender_empty_rows_frame s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(first_account_marked_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:caller_table_links en).
{ apply(caller_table_links_frame seen en eq_refl).
exact(caller_table_links_data s seen Data (reached_domain _ _ _ _ Seen)
(Qbg.reached_byte_order _ _ _ _ Seen) Links). }
destruct(admission_account_links input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ At Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|split;[exact(caller_table_links_frame mid q eq_refl Keep)|]].
2:{ intros Log Cache.
pose proof(located_cache_data start s seen bs pl rows n bo arr tx log buf c dir floor Ms Data
(reached_domain _ _ _ _ Seen)(Qbg.reached_byte_order _ _ _ _ Seen) Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en mid lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo SB Floor Log Cell Buf KeyFit
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Q Name Ls Ce Get ltac:(cbn in Time;lia) Lc). }
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcEI.

Module QcEJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Qfy QpK QbG QdK Qlf QT Qah QQO Q1d QQ QcO Qyu Q3m Q5h QVM QKu Qn2 QjS Qaf QJ QbYK Qboo Qaa QN Qam QjX QG Qaz Qad.
Open Scope N_scope.
Local Definition suffix_cut:=Q3m.checked_account_tail.
Local Definition suffix_calls:=Eval vm_compute in fwd_iter 22(QcO.callees suffix_cut).
Local Definition suffix_member f:=List.existsb(fun g=>bool_decide(f=g))suffix_calls.
Lemma suffix_world_check:
List.forallb(Qah.entry_ok (strlit "ws") suffix_member)(functions guestAst)=true /\
keeps_key (strlit "ws") suffix_member suffix_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst guest_table.

Theorem suffix_located_cache input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let base:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out suffix_cut s ->
w2n bs<=floor ->w2n bs<=w2n log ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(suffix_cut,s)=(Some(panSem.Return rv),t) ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros base D start Out Site Floor Log Cell Buf Early End Layout Scan Run
(Work & world & item & Low & Cache & Place & Gap & Lc).
destruct(Work world(proj1 Cache))as(_ & _ & (digits & Hp & Dig) & _).
assert(Digits:digit_workspace_before start world).
{ intros w Hw;unfold heap_ptr_at in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;exact Dig. }
set(regions:=admission_regions bs world item base).
set(saved:=admission_regions bs world item(fun _ _=>False)).
set(watch:=fun u:state 64 HostMemory.HostMemory=>forall b len a,saved b len ->contained_word b len a ->memory u a=memory s a).
assert(Sub:forall b len,saved b len ->regions b len)by(intros b len [Bad|R];[contradiction|right;exact R]).
assert(Code:forall u v r,reached output_init out(function_body guestFn_get_code)u ->mapped u ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->contained_word b len a ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v).
{ intros u v r Here _ L Prev _ Keep b len a R W.
rewrite(Keep b len a (Sub b len R)W);[exact(Prev b len a R W)|].
destruct(output_storage_key_binding input ctxt s0 k out _ u D Out Here)as(block & Name & Key).
destruct L as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ u _ _ D Out Here Bs Key).
destruct R as[Bad|[(-> & ->)|(_ & Later)]];[contradiction| |];unfold contained_word in W;lia. }
assert(Price:forall u v r,reached suffix_cut s blob_price_body u ->
evaluate(blob_price_body,u)=(Some(panSem.Return r),v) ->ordinary_mark_layout bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Here Exec _ _ Prev b len a R W.
rewrite(initialized_blob_words input ctxt s0 k u v world r D Digits
(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))Exec a);[exact(Prev b len a R W)|].
destruct Cache as(_ & _ & _ & Room & Ready).
destruct R as[Bad|[(-> & _)|(Seg & _)]];[contradiction|unfold contained_word in W;lia|].
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);unfold contained_word in W;lia. }
destruct(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End ltac:(intro H;left;left;split;[apply Qfy.active_key_region|exact H])
ltac:(intros u v E Prev b len a R W;rewrite E;exact(Prev b len a R W)) Code Price Run
(conj(admission_region_layout s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
(conj Scan(fun _ _ _ _ _=>eq_refl))))as((Active & Ext & Apart) & _ & Keep).
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _
(reached_trans _ _ _ _ _ _ Out Site))as Cs.
pose proof(run_keeps_key _ _ (proj1 suffix_world_check)(suffix_cut,s) Cs (proj2 suffix_world_check) _ t Run)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[rewrite Gl;exact Work|].
refine(admission_region_cache s t bs pl rows n bo arr tx log buf world item (fun _ _=>False) Low Log Cache Place Gap Gl Dom Byte _
(fun b len a R W _=>Keep b len a R W)).
split;[exact Active|split].
- intros h H b len R;exact(Ext h H b len(Sub b len R)).
- intros h old fresh H Bl Tr Gr q I b len x k0 R;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(Sub b len R)).
Qed.
End QcEJ.

Module Qcff.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qit Qb6g QbG QlG QdK QT QU Qzr Qap QaO QaL Qyu Q2O QVM QKu QaPQ Qx2 Qai Qaf QJ Qac QcEI Qboo QcEJ Qaa QN QG QH9 Qaz Qao Qdp.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Local Abbreviation mark:=(binding_name "sender").
Import extra.
Local Abbreviation check := (function_body guestFn_check_transaction).
Theorem price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out admission_binding p ->
caller_path environment_mark environment_allocation e admission_binding p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
has_word p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->sender_empty_rows p tx h ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links p ->exists bound,child_run admission_binding p after_check bound /\caller_path environment_mark environment_allocation e after_check bound /\

caller_table_links bound /\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(cut_binding_edge environment_mark environment_allocation e p (strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")tx_args after_check eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=guest_table)by(exact(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _
(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(mapped_body p _ _ _ _ _ _ _ _ C ProofBatch0076.Q2O.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q2O.check_sender_argument p vs check ls rt C Args Look)).
assert(Here:reached output_init out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:has_word en(strlit "sender")key)by(unfold has_word;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_cached_tail input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P Out Here Run ltac:(lia) SB Floor ltac:(lia) Low Buf ltac:(lia) Se Al HKey Empty Q Lp Ce (caller_table_links_frame p en eq_refl Links))
as(next & last & Visit & End & Final & Send & Sm & Lm & Cm & Live & FirstCache).
pose proof Empty as(_ & Htx & _).
destruct(linked_admission_suffix input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Low Buf Code Tx Al ltac:(lia) End (conj Lm(conj Cm Live)))as(Lz & Cz & Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in *.
exists bound;split;[exact Edge|split;[exact Tail|]].

split;[exact(caller_table_links_frame last bound Final Sz)|].
intros Log Cache.
change(located_cache start(state_frame z)bs pl rows n bo arr tx log buf).
rewrite Final.
exact(suffix_located_cache input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out (reached_trans _ _ _ _ _ _ Here Visit) Floor Log Low Buf Code Tx Lm Cm End (FirstCache Log Cache)).
Qed.
End Qcff.

Module Qcfg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QbtJ Qit Q8Q QbP QbG QlG QMp QdK QY QT QU Qcg Qzr Qap Qbg Qak QaO QaL QQ Qyu QaPR QY8 QVM QKu Q5z QLS QpH Qx2 Qab Qai QJ Qboo Qaa QN QG QH9 Qaz Qao Qqh Qdp.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Local Abbreviation mark:=(binding_name "acct").
Definition second_account_site:=match first_before mark environment_mark after_check with Some q=>q|None=>Skip end.
Theorem second_account_cached_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out after_check p ->
caller_path environment_mark environment_allocation e after_check p ->lower<=clock e ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n arr ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->has_word p(strlit "sender")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
caller_table_links p ->
exists bound,reached after_check p second_account_tail bound /\
caller_path environment_mark environment_allocation e second_account_tail bound /\
has_word bound(strlit "sender")key /\ordinary_mark_layout bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\caller_table_links bound /\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf) /\
(forall storage,w2n tx+72<=w2n storage ->storage_root_cells tx storage p ->storage_root_cells tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Q5z.shape_checks as(First & Pure & Slots & Shape).
destruct(split_caller_path mark environment_mark _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(arithmetic_prefix_data _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:has_word s(strlit "sender")key)by(unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(cut_binding_edge environment_mark environment_allocation e s (strlit "acct") One (strlit "get_account")
[Var Local(strlit "sender")] second_account_tail eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s)) in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
assert(Here:reached output_init out(function_body guestFn_get_account) en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Send;rewrite Send in Args;injection Args as <-.
destruct(output_nibble_order input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(caller_table_links_data p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Links)as Live.
destruct(admission_account_links input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce (caller_table_links_frame s en eq_refl Live) Q Name Run ltac:(lia))as(Lz & Cz & LinksZ).

split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(caller_table_links_frame z (set_var(strlit "acct")value(set_locals(locals s)z)) eq_refl LinksZ)|]]].
split.
- intros Log Cache.
pose proof(located_cache_data start p s bs pl rows n bo arr tx log buf c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _ (cut_path_reaches _ _ _ _ _ Head)) Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out Here Nib Nlo SB ltac:(lia) Log Low Buf ltac:(lia)
ltac:(intros b len [[_ Hi]|[-> ->]];lia) Q Name Ls Ce Run ltac:(lia) Lc).
- intros storage Above Empty.
assert(Ee:storage_root_cells tx storage en).
{ change(storage_root_cells tx storage s);unfold storage_root_cells,root_known_empty,gas_cell;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ Out Here) Nib Nlo SB ltac:(lia) ltac:(lia) ltac:(intros b len [[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia) U P Ls Ce Q Name Run ltac:(lia) ltac:(lia) Above Ee).
Qed.
End Qcfg.

Module QcZT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QbN Qbdu QapR QfZ QbG QfE Qas QlG Qah QU Qav Qzr Qaf6 QaV Qak QaO Qbb Qbr QaL QQ Q26 QaeL QVM QKu Q8O QaPQ Qn2 Qai Qa3i Ql9 Qaf QcB QJ QNc QCo QbS9 Qcfe QbJk Qboo Qcff Qcfg Qaa QN Q8u QG Qao Qdp.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Theorem admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->

caller_table_links p ->sender_edits_journal start lower ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf) ->
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
located_cache start e bs pl rows n bo arr tx log buf /\fee_links tx log e.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Head Tail PriceLinks Edits SeedCache.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start QcB.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Q8O.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold has_word in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
destruct(price_binding_marked_sender input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0 & Edge & TailB & Sb & Mb & Lb & Cb & CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

destruct(price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs PriceLinks)
as(bound & Edge0 & _ & Links & PriceCache).
assert(E:bound0=bound)by exact(price_child_unique p bound0 bound (path_code _ _ (proj1 M) _ _ Rp) Edge Edge0).
subst bound0.
destruct(second_account_cached_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia) (Low c InC) Buf Fit Q Sb Lb Cb Links)
as(q & Qsite & Final & Sq & Lq & Cq & Mq & LookupCache & LookupStorage).
pose proof(reached_child _ _ _ _ _ _ (reached_root admission_binding p) Edge)as StepB.
pose proof Empty as(_ & Htx & _).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ Root)as PreCode.
destruct OutPre as(hp & sk & block & ref & _ & _ & _ & Arr & (Bo & _) & _).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact Journal. }
destruct(price_journal_and_key start p lower bo M B U P Rp ltac:(lia) BoP)as(scratch & actual & ScratchEnd & LogEnd & Names).
destruct(Names _ _ (reached_root admission_binding p))as(J0 & _);rewrite Jp in J0;injection J0 as <-.
pose proof(CheckStorage storage ltac:(lia) Floor Order (conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=sender_regions(high_account_regions bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_ & _ & _ & _ & _ & _ & _ & _ & Bq & Tq & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ q bs scratch D Ro
(reached_trans _ _ _ _ _ _ Site Second) Bq (proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(admission_owner_seed pre m q bs tx log PreCode Fresh
(reached_trans _ _ _ _ _ _ A Second) Bq Tq ltac:(lia) Mq)as Old.

destruct(LookupCache ltac:(lia) (PriceCache ltac:(lia) (SeedCache tx log buf Journal Name Group)))as(Work & Cache).
destruct(admission_edit_cache input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP (proj1(Names _ _ Second)) ltac:(lia) ltac:(lia) ltac:(lia) Floor ltac:(lia)
(Low c InC) Buf ltac:(lia) Fit Q Sq Order ltac:(lia) ltac:(lia) Edits Lq Cq Eq (conj Mq Old) Work Cache)
as(Result & Live).
exists tx,log,buf;split.
- destruct Result as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & Te & _) & _);exact Te.
- refine(conj(proj1(Names _ _ (cut_path_reaches _ _ _ _ _ Tail)))(conj (conj _ Result) Live)).
intros w W;apply Work;rewrite <- (edit_world_count q e (path_code _ _ (path_code _ _ (proj1 M) _ _ Rp) _ _ Second) Final);exact W.
Qed.
End QcZT.

Module QcEK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF QXb.
Import QvX.
Import Qcq Qsp Q2y.
Import Qg2 QJy Qg0 Qcg.
Import Qar Qbe Quz Qbh.
Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 QbL Qke QJd Qto Qd4.
Import Qa3.
Import QD4.
Import Qhn QkB Qa2.
Import QhL QQb.
Import QaH QjA Qi5 Q21 QbE.

Import QbN QbU Qbd QbV Qgo Qxt QMM Qap Qgn QbX.

Import Qdp QJv QfO.
Import Qfy Qaz.
Import Qb4 QaE.
Lemma admission_journal_region bs pl rows n bo arr tx log builder:
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx log journal_bytes.
Proof. left;right;right;right;left;right;auto. Qed.
Lemma journal_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop (blk:bool) spec item:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s hp ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a) ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds) Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(fresh_instance_is_reusable s hp q Fresh)as Ready.
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
assert(O:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg [L End];pose proof Ready as(Base & W & Str & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
pose proof(Apart _ _ _ _ (admission_journal_region bs pl rows n bo arr tx log builder) Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold segment_apart in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold segment_apart in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma journal_caller_links {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(exists hp stop,heap_ptr_at s hp /\heap_ptr_at t stop /\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,heap_ptr_at s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n log \/w2n log+journal_bytes<=w2n a) ->memory t a=memory s a) ->
caller_table_links s ->caller_table_links t.
Proof.
intros Group BoLo ArrLo (hp & stop & H & P & Le) Dom Byte GB GT Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(transaction_field_floor_frame s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold gas_cell;apply(Older hp _ H);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(journal_index_field s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H BoLo ArrLo I (transaction_field_fits spec I) (conj(proj1 Sl) Sr) Tr Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(journal_index_field s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia) Sb Rb Le Dom Byte (fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End QcEK.

Module Qdx7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import Qyg Qfl Qb4 QaE Qfx QbN Qcr Qbe Qb8 Qa3 QaS Qae Qad QZ Qbd QbU Qam QY QaD.
Open Scope N_scope.
Import QBZ QbV Qar Qbj Qa2 QaX Qby Qbw.
Import QdK Q5A QgF Qd9 Qdq QNl Qcw QfI QalZ QQ.
Import Parameters.

Import Qyu QCx.
Import Ast.
Import Qbg6 Qhr Qx2 QT QdK Qac QN QJ Qaf QU Qb7 Qaz QaJ Qab.

Import QcEK QclJ Qit Qdp.
Theorem admission_jset_links {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 16=Word tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V (Fit & Cover) Run Links.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(returning_jset_writer (function_body guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

apply(caller_table_links_frame fin t Frame).
refine(admission_set_links bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _
ltac:(intro E;discriminate E) Member Se (path_mapped _ _ _ _ M At) Te Ke Ve Fit Cover Body).
refine(journal_caller_links s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low ltac:(lia)
(ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span))))) Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
apply Write;lia.
Qed.
End Qdx7.

Module QcEL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas.
Import Qyg Qfl Qb4 QaE Qfx QbN Qcr Qbe Qb8 Qa3 QaS Qae Qad QZ Qbd QbU Qam QY QaD.
Open Scope N_scope.
Import QBZ QbV Qar Qbj Qa2 QaX Qby Qbw.
Import QdK Q5A QgF Qd9 Qdq QNl Qcw QfI QalZ QQ.
Import Parameters.

Import Qyu QCx.
Import Ast.
Import Qbg6 Qhr Qx2 QT QdK Qac QN QJ QU Qb7 Qaz QaJ Qab.
Import QbI3 QbI4 QtO Qbx QaA Qdu QaS Qaf Qau.
Import extra.

Import Qdx7 Qdp Qit.
Theorem admission_write_links {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(withdrawal_write_call TransactionWrite expr out,s)=(None,t) ->

caller_table_links s ->caller_table_links t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run Links.
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=table_address item)in *.
assert(Dst:eval s(writer_field TransactionWrite)=Some(ValWord tab))
by(exact(withdrawal_field_value s "ts" tx 16 tab Ts Slot)).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).

apply(caller_table_links_frame z (set_locals(locals s)z)eq_refl).
exact(admission_jset_links en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap (proj2 Slot) eq_refl eq_refl eq_refl Q Body
(caller_table_links_frame s en eq_refl Links)).
Qed.
End QcEL.

Module Qcp1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbI Qa3 Qas QdK QY QT QU QFE QZ QbU QaHo QaE QoG QiL QbzF QQ Qa2 Qyu QcBA Qbd ProtectedGlobal QbL QGr QaH QN Qam Qar QaJ Qad Qbe QaS Qb2 Qcbr QbV Qdp Qfl.
Import Qh6 QaX QAt Qy5 Qd4.
Open Scope N_scope.
Lemma key_region_after_insertion {F}(s:state 64 F)hp row key next arrays:
w2n hp<=w2n(array_keys arrays) ->journal_key_region hp row key ->truncate_row s next (replace_arrays row arrays) ->w2n hp<=w2n next ->
journal_key_region next(replace_arrays row arrays)key.
Proof.
intros Start (stop & Ak & Az & End & Top & Apart)((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Grow.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
exists stop;refine(conj Ak(conj Az(conj End(conj (N.le_trans _ _ _ Top Grow) _)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact(N.le_trans _ _ _ Top Start).
- left;cbn[replace_arrays table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[replace_arrays table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
Local Opaque evaluate guest_table guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma admission_set_history (s t:state 64 F) (in_block:bool) row tab key value ret:
ordinary_mark_layout bs pl rows count bo arr tx log buf extra s ->caller_table_links s ->
(in_block=true ->row=account_index_table) ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,extra b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros Layout;pose proof(proj1 Layout)as Active;destruct Layout as((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart).
intros Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:reusable_instance_group s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(fresh_instance_is_reusable s hp r R)|intros b len c k [O|E] Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len [B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,query_words key(record_key_size row)a ->exists b len,combined b len /\contained_word b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold heap_ptr_at in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:truncate_row s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(reusable_address_unique s hp hp item br Ready (proj1 Rb));
pose proof(proj2 Sb);change(gas_cell s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold heap_ptr_at in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(reusable_address_unique s hp hp item r Ready (proj1 Tr));congruence).
now subst item. }
destruct(linked_ordered_insertion s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,combined b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).

intros (Hist & num & Count & Room & Targets).
assert(Check:globals_check journal_key (routine_keeps_global journal_key 16) (function_body guestFn_htab_set)=true)
by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) _ Check s t _ (proj1 M) Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off FitO;unfold gas_cell;apply(proj2 Tframe);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Log:combined log journal_bytes)by(left;left;right;right;right;left;right;auto).
destruct(Range _ _ Log)as(_ & _ & LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt FitO.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply(W _ _ _ Log);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold heap_ptr_at in H0,P;rewrite P in H0;injection H0 as <-.
rewrite Ct in C0;injection C0 as <-.
destruct(Hist hp num H Count off I)as(r & S & Tr & Away & Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->
gas_cell t(journal_slot log i)o=gas_cell s(journal_slot log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(table_address item=table_address r))eqn:Match.
+ apply bool_decide_spec in Match.
assert(E:r=item)by(exact(reusable_address_unique s hp hp r item (proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(replace_arrays item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
* intros b len b' len' [-> ->] Seg;apply(proj2(proj1 Kept (replace_arrays item a) ltac:(apply in_elt))
_ _ _ _ Log Seg).
* refine(retained_keys_transport s t log(w2n num)(w2n num)hp stop item(replace_arrays item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(journal_key_region_grow hp item ky stop Region (proj1 Span)).
-- exact(key_region_after_insertion t hp item ky stop a Fresh Region New (proj1 Span)).
+ assert(Ne:table_address item<>table_address r)by(intro E;assert(Bb:bool_decide(table_address item=table_address r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(retained_keys_transport s t log(w2n num)(w2n num)hp stop r r
(N.le_refl _)eq_refl KeyFrame (fun k R=>journal_key_region_grow hp r k stop R (proj1 Span)) Saved))].
apply(widen_truncate_row t hp stop r (proj1 Span));apply(truncate_row_segments s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec & Mem & Eq).
destruct(row_binding_member s tx _ fresh spec Tx Mem)as(xs & q & ys & E & ((_ & Gq) & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(gas_cell s tx(record_offset spec)=Word(table_address q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)
(fresh_instance_is_reusable s hp q(proj1(proj1 Group q InQ))));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb & ky & val & Cell & K0 & V0 & off & I & D & Sl).
exists tb,ky,val;rewrite !Record by (clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End OrdinaryMarks.
End Qcp1.

Module QaoC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdu Qit Qb7 Qa3 Qas QdK QY QT QU Qj3 QbU QiL Qxp QaD QQ Qyu Qx2 QazU Qbd QJ Qac QCo QGr Qcp1 Qy5 QN Qam Qar Qaz QaJ Qad Qbe QaS Qb2 Qdp.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma admission_journal_frame {F}(s t:state 64 F)tx log:
state_frame t=state_frame s ->owner_journal s tx log ->owner_journal t tx log.
Proof.
intros Frame (Old & n & Count & Room & Target).
split.
- intros h c H C off I.
change(heap_ptr_at(state_frame t)h)in H.
change(FLOOKUP(globals(state_frame t))journal_key=Some(ValWord c))in C.
rewrite Frame in H,C.
destruct(Old h c H C off I)as(r & Sl & Ready & Apart & Keys).
exists r;split;[change(gas_cell(state_frame t)tx off=Word(table_address r));rewrite Frame;exact Sl|].
refine(conj (truncate_row_frame s t h r Frame Ready)(conj Apart _)).
change(retained_journal_keys(state_frame t)log(w2n c)h r);rewrite Frame;exact Keys.
- exists n;split;[rewrite (f_equal globals Frame:globals t=globals s);exact Count|].
split;[exact Room|].
change(journal_targets(state_frame t)log(w2n n)(fun tab _=>exists off,List.In off[16;48;64] /\leaf_table_slot(state_frame t)tx off tab)).
rewrite Frame;exact Target.
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (ordinary_mark_layout bs pl rows count bo arr tx log buf extra).
Lemma journal_record_mark (s t:state 64 F) addr ret :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros M Layout Links Addr [Fit Query] Run Old.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
apply(admission_journal_frame fin t tx log Exit).
exact(admission_set_history bs pl rows count bo arr tx log buf extra ent fin true account_index_table (table_address item) addr (n2w 1) v
L Le (fun _=>eq_refl) In SlotE Me T K V Fit Query Body (admission_journal_frame s ent tx log En Old)).
Qed.
Lemma journal_transaction_mark (s t:state 64 F) addr :
mapped s ->Lyt s ->caller_table_links s ->
has_word s(strlit "addr")addr ->query_owned extra addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
owner_journal s tx log ->owner_journal t tx log.
Proof.
intros M Layout Links Addr [Fit Query] Run Old.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(state_frame ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).

assert(Le:caller_table_links ent)by exact(caller_table_links_frame s ent En Links).
apply(admission_journal_frame fin t tx log Exit).
exact(admission_set_history bs pl rows count bo arr tx log buf extra ent fin false row (table_address item) addr (n2w 1) v
L Le (ltac:(intro E;discriminate E)) In SlotE Me T K V Fit Query Body (admission_journal_frame s ent tx log En Old)).
Qed.
Local Abbreviation opt := (function_body guestFn_get_account_optional).
Local Abbreviation owns_words s t := (forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a).

Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Theorem journal_optional_links (s t:state 64 F) addr rv :
mapped s ->Lyt s ->scan s ->fee_links tx log s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Lyt u ->scan u ->fee_links tx log u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
Lyt v /\scan v /\fee_links tx log v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
Lyt t /\scan t /\fee_links tx log t.
Proof.
intros M L C Links Q Addr Witness Run.
refine(owned_catalog_optional_observer extra (fun u=>Lyt u /\scan u /\fee_links tx log u)
_ _ _ s t addr rv M (conj L(conj C Links)) Q Addr _ Run).
- intros u v Frame (Lu & Cu & W);split.
+ change(Lyt(state_frame v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(caller_table_links_frame u v Frame (proj1 W))(admission_journal_frame u v tx log Frame (proj2 W))).
- intros u v key Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_transaction_mark bs pl rows count bo arr tx log buf extra u v key Mu Lu (proj1 W) K Covered Mark)(journal_transaction_mark u v key Mu Lu (proj1 W) K Covered Mark (proj2 W))))).
- intros u v key r Mu (Lu & Cu & W) Covered K Mark.
destruct(ordinary_record_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(admission_record_mark bs pl rows count bo arr tx log buf extra u v key r Mu Lu (proj1 W) K Covered Mark)(journal_record_mark u v key r Mu Lu (proj1 W) K Covered Mark (proj2 W))))).
- intros u v r Here (Lu & Cu & W) Body Time;exact(Witness u v r Here Lu Cu W Body Time).
Qed.
End OrdinaryMarks.
End QaoC.

Module Qcfh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qit Q8Q QcEL QaA QdK QY QT Q06 QU QNK Qcg QaE QQ Qyu QY8 QbSS Qx2 Qac Qag QCo Qcfd QGr QaoC QfB Qar5 Qaz QaJ Qbe QaS QbIb QLE QtO Qcu.
Open Scope N_scope.
Import Parameters.

Import Ast.
Import extra.
Definition admission_write_history {F}:=
forall (s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value,
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(withdrawal_write_call TransactionWrite expr out,s)=(None,t) ->

fee_links tx log s ->owner_journal t tx log.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Hypothesis Writer:admission_write_history (F:=F).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition history_commit_invariant (s:state 64 F):=
layout s /\scan s /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell s tx 32=Word storage /\ root_known_empty s storage.
Theorem history_sender_commit (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->history_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(function_body guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->history_commit_invariant t /\fee_links tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
set(kept:=fee_links (F:=F) tx log).
set(P:=fun u:state 64 F=>exists v,mapped v /\memory_globals u=memory_globals v /\memaddrs u=memaddrs v /\be u=be v /\history_commit_invariant v /\kept v).
assert(Get:forall u,P u ->history_commit_invariant u /\kept u).
{ intros u (v & Mv & Data & Dom & Byte & (Lv & Cv & J & Cap & Sl & Rt) & W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu & Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
split;[unfold history_commit_invariant,root_known_empty,gas_cell in *;rewrite Mem,Gl;auto 9|].
split;[exact(caller_table_links_data v u Data Dom Byte (proj1 W))|].
exact(admission_owner_high v u bs pl rows n bo arr tx log _ (proj1 Lv) (proj1 W) ltac:(lia) ltac:(lia)
ltac:(rewrite Gl;reflexivity) ltac:(rewrite Gl;reflexivity) Dom Byte ltac:(intros;rewrite Mem;reflexivity) (proj2 W)). }
assert(Build:forall u,mapped u ->history_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:data_stable P).
{ intros u v Mem Gl Dom Be (x & Mx & D & B & E & Invx & W);exists x;unfold memory_globals in *;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(commit_from_journal_and_clear P key Data _ _ s t val ret M (Build s M Inv Links) Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv & Cv & Jv & Capv & Store & Words).
destruct(Store storage Sl)as(Sv & Root).
apply Build;[exact(mapped_preserved _ _ _ _ Write Mu)|unfold history_commit_invariant,root_known_empty;rewrite Root;auto 8|].
split;[exact(admission_write_links u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write (proj1 W))|].
exact(Writer u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write W).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu & Cu & J & Cap & Sl & Rt) & W).
pose proof Lu as((h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & _) & _).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (Access & Field) & _).
assert(Empty:empty_transaction_storage u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl) Rt))).
pose proof(destroy_storage_empty_frame u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D & _ & B & _);apply(Data u v (f_equal fst E)(f_equal snd E) D B Pu).
Qed.
Lemma history_commit_frame (u v:state 64 F):
state_frame v=state_frame u ->history_commit_invariant u ->history_commit_invariant v.
Proof.
intros Frame (Lu & Cu & J & Cap & Sl & Rt);split.
- change(layout(state_frame v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(state_frame v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(state_frame v))(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell(state_frame v) tx 32=Word storage /\root_known_empty(state_frame v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem history_sender_commit_tail (s t:state 64 F) val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
query_owned extra key ->history_commit_invariant s ->has_word s(strlit "addr")key ->has_word s(strlit "a")val ->
evaluate(commit_balance,s)=(Some(panSem.Return ret),t) ->
fee_links tx log s ->history_commit_invariant t /\fee_links tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
destruct(returning_sequence _ _ s t ret (eq_refl:falls_through(withdraw_call(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u & Call & End).
destruct(withdraw_binary s u (strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (function_body guestFn_modify_state_commit) key val
(proj1 M) ltac:(vm_compute;reflexivity) Addr Value Call)as(en & fin & rv & Body & A & V & Entry & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
destruct(history_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(history_commit_frame s en Entry Inv) A V Body (conj(caller_table_links_frame s en Entry (proj1 Links))(admission_journal_frame s en tx log Entry (proj2 Links))))as(I & W).
pose proof(eq_trans(direct_return_frame _ _ _ _ End)Exit)as Last.
split;[exact(history_commit_frame fin t Last I)|].
exact(conj(caller_table_links_frame fin t Last (proj1 W))(admission_journal_frame fin t tx log Last (proj2 W))).
Qed.
End SenderCommit.
End Qcfh.

Module Qcfi.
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
Import QbN QY QHG QFE QZ QaE QoG QiL QGr QIk QN Qam Qar QaJ Qad QaS Qdp.
Open Scope N_scope.

Local Opaque evaluate guestAst guest_table.

Lemma admission_owner_older {F}(e site:state 64 F)bs pl rows count bo arr tx log builder hp top:
active_block_transaction_tables e bs pl rows count bo arr tx log builder ->
caller_table_links e ->w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
heap_ptr_at e hp ->heap_ptr_at site top ->w2n hp<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a) ->
owner_journal e tx log ->owner_journal site tx log.
Proof.
intros (h & _ & _ & Ptr & _ & _ & _ & Bound & Bs & Ts & _) Links Low Below Key H Last Grow D B Keep
(Old & n & Count & Room & Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as Eq;subst h.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->gas_cell site tx off=gas_cell e tx off).
{ intros off Fit;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
gas_cell site(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros i off Lt Fit.
destruct(journal_slot_range log i ltac:(lia) ltac:(pose proof(w2n_lt hp);lia))as(A & Z).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(owner_hist_keep_c e site tx log hp n top n H Count (N.le_refl _) Old Last Grow Next D B _ Cells _).
+ intros off r I S T b len x Seg In.
destruct(row_segment_bounds e hp r b len T Seg)as(L & _ & Upper).
pose proof(reusable_segment_above_address e hp r b len (proj1 T) Seg)as Min.
assert(Floor:w2n tx+72<=w2n(table_address r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields (Build_record_table 16 20 24 32) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 48 32 32 8) _ ltac:(cbn[tx_rows List.In];tauto) S).
- exact(Fields (Build_record_table 64 52 56 8) _ ltac:(cbn[tx_rows List.In];tauto) S). }
unfold contained_word in In;apply Keep;lia.
+ intros i off Lt Fit;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab & key & val & Cell & K & V & off & I & Dom & Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qcfi.

Module Qcfj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qog QbtJ Qit QaDk QbP QbG Qas QdK QT Q06 QU Qap Qbg Qak QaE QQ Qcc Qyu QaPR QCx QLS QpH Qx2 Qab Qai QJ Qa1Q Qac QCo Qcfd Qcfi QGr Qey Qaa QN QaJ5 Qa8u QG Qaz Qad Qao Qdp Qae.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Definition sender_lookup_journal (start:state 64 HostMemory.HostMemory) lower:=
forall s t bs pl rows n bo arr tx log buf cell directory floor (extra:word 64->N->Prop) nib addr rv,
reached QG.entry_call start (function_body guestFn_get_account) s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
caller_table_links s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
owner_journal s tx log ->owner_journal t tx log.

Theorem admission_mutation_journal input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key (regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out(sender_edit_body balance)s ->
(forall en nib,reached output_init out(function_body guestFn_get_account)en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->has_word s(strlit "addr")key ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(sender_edit_body balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
sender_lookup_journal start lower ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
fee_links tx log s ->exists mid fin,reached(sender_edit_body balance)s commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
ordinary_mark_layout bs pl rows n bo arr tx log buf regions mid /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor /\
fee_links tx log mid /\
has_word mid(strlit "addr")key /\ (exists copied,has_word mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->storage_root_cells tx storage s ->storage_root_cells tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut Getter LowJ HighJ (Links & J0).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(sender_edit_body balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs & pc & ls & rt & value & z & fin & Args & Look & Enter & Get & Next & Rest & Exit & Time).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(v & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(output_nibble_order input ctxt s0 k out _ en D Out (reached_trans _ _ _ _ _ _ Site Enter))as(owner & nib & B & Nib & Nlo).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(admission_account_links input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce (caller_table_links_frame s en eq_refl Links) Q Name Get ltac:(lia))
as(Lz & Cz & Kz).
assert(Je:owner_journal en tx log).
{ exact(admission_owner_high s en bs pl rows n bo arr tx log _ (proj1 Layout) Links ltac:(lia) HighJ
eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl) J0). }
pose proof(Getter en z bs pl rows n bo arr tx log buf cell dir floor regions nib key value
(reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce (caller_table_links_frame s en eq_refl Links) Q Name Get ltac:(lia)
LowJ HighJ Je)as Jz.
assert(Amount:sender_amount_width b balance).
{ intros Bal x X;apply(reached_edit_amount start s balance (proj1 M) R Bal x);unfold b in X;cbn [set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group & Bounds & _);pose proof Group as(h & _ & _ & Hp & _ & Limit & _).
destruct(sender_edit_commit_arguments _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid & At & Commit & (G & Old) & Room & Copied & LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=heap_next h(n2w 56))in *.
assert(Ht:heap_ptr_at mid top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbg.reached_byte_order _ _ _ _ At);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align) ltac:(lia) Dm Be (fun a _ E=>Old a E)
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm & Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(ordinary_mark_layout_older b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia) Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+ split;[|refine(admission_owner_older z mid bs pl rows n bo arr tx log _ h top Group Kz ltac:(lia) HighJ
_ Hp Ht ltac:(lia) Dm Be (fun a _ E=>Old a E) Jz);
rewrite G,FLOOKUP_UPDATE;reflexivity].
refine(older_caller_links b mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group Gm h top Hp Ht
ltac:(lia) Dm Be _ (caller_table_links_frame z b eq_refl Kz)).
intros hh x Hh _ Ex;change(heap_ptr_at z hh)in Hh;unfold heap_ptr_at in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Old x Ex).
+ split.
* unfold has_word;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
* split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D (reached_trans _ _ _ _ _ _ R Enter) Nib Nlo SB ltac:(lia) ltac:(lia)
(EF en nib (reached_trans _ _ _ _ _ _ Site Enter) Nib Nlo) Cell Buf Key U P Layout Ce Q Name Get ltac:(lia) Ltx Above Empty)as Ez.
exact(storage_root_older bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez (fun a _ E=>Old a E)).
Qed.
End Qcfj.

Module Qdx8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaDk Qb7 Qas QdK Qn3 Qdq QnV QT Qah QU Qap Qak QaE QiL QQ Qcc Qyu QCx Qx2 Qab Qai Qaf QJ QCo Qcfi QaoC Qaa QN QG Qaz QaJ Qad Qlq Qe4 Qfk Qhc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Theorem admission_witness_history input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
(fee_links tx log en ->fee_links tx log last).
Proof.
intros D start At Nib NB SB NF SF EF U P (G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Run Cut LowJ EndJ.
set(builder:=BuilderKeyBuffer buf)in *.
pose proof G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len R);lia)
Run Cut)as(next & Grow & Out & Tables & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).

split.
- exact(ordinary_mark_layout_older en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart)) Group (proj1 Dir)(proj1 Out) Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj (N.le_trans _ _ _ Bound Grow) Regions)))))|].
intros (Links & OldJournal);split.
2:{ assert(Check:List.forallb(Qah.entry_ok journal_key ws_member)(functions guestAst)=true /\
keeps_key journal_key ws_member after_block_read=true)by(vm_compute;split;reflexivity).
exact(admission_owner_older en last bs pl rows n bo arr tx log builder hp next G Links LowJ EndJ
(run_keeps_key _ _ (proj1 Check)(after_block_read,en) C (proj2 Check) _ _ Run) (proj1 Dir)(proj1 Out) Grow Dom Byte Old OldJournal). }
refine(older_caller_links en last bs pl rows n bo arr tx log builder G Group hp next (proj1 Dir)(proj1 Out) Grow Dom Byte _ Links).
intros h0 x Ph;unfold heap_ptr_at in Ph;rewrite(proj1 Dir)in Ph;injection Ph as <-;exact(Old x).
Qed.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Theorem admission_optional_history input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=w2n log ->w2n log+journal_bytes<=w2n tx ->fee_links tx log s ->query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
fee_links tx log t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C LowJ EndJ Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(journal_optional_links bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib. }
destruct(admission_witness_history input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia) LowJ EndJ)as(Lv & Cv & W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End Qdx8.

Module QcEM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qog Qit QaA QdK QT Qah QU Qav Qak QiL QQ Qyu Qab QbQ Qaf QJ Qac Qcfi Qcfj QaoC Qdx8 Qey QfB QN Qmk QG QwU.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import extra.
Import panLang.
Local Abbreviation account := (function_body guestFn_get_account).

Theorem sender_lookup_history input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
sender_lookup_journal (set_clock k s0) lower.
Proof.
intros D s t bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv
At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut LowJ EndJ Old.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=ordinary_mark_layout (F:=HostMemory.HostMemory) bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog (F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,state_frame v=state_frame u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E [W S];split;[change(Layout(state_frame v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite get_account_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl (conj LayoutS C))as(Le & Ce).
destruct(admission_optional_history input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce ltac:(lia) EndJ (conj (caller_table_links_frame s en eq_refl Links) (admission_journal_frame s en tx log eq_refl Old)) Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
pose proof(caller_table_links_frame z b eq_refl (proj1 Saved))as LbLinks.
pose proof(admission_journal_frame z b tx log eq_refl (proj2 Saved))as Jb.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
apply(admission_journal_frame mid t tx log Result).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Jb].
assert(E:reached QG.entry_call start empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
E Ptr Align Hi ltac:(lia) Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
assert(Check:List.forallb(Qah.entry_ok journal_key empty_account_family)(functions guestAst)=true /\
keeps_key journal_key empty_account_family empty_sender_call=true)by(vm_compute;split;reflexivity).
exact(admission_owner_older b mid bs pl rows n bo arr tx log _ hp top Group LbLinks ltac:(lia) EndJ
(run_keeps_key _ _ (proj1 Check)(empty_sender_call,b) (path_code _ _ (proj1 M) _ _ E) (proj2 Check) _ _ Call)
Hp Top (proj1 Span) Dom Byte (fun a _ H=>Keep a H) Jb).
Qed.
End QcEM.

Module QbtO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qit Qav Qak QaO QQ Qn2 Qab Qai Qcfh QbJk QcEM Qcfj QaoC Qaa QN Q8u QG.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import panLang.
Import extra.
Theorem sender_edits_from_writes input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_write_history (F:=HostMemory.HostMemory) ->sender_edits_journal start lower.
Proof.
intros D start U P Writer out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut LoJ EndJ Links.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(admission_mutation_journal input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia) Cell Buf Code Fit Q Addr Layout Scan Run Cut (sender_lookup_history input ctxt s0 k lower D) LoJ ltac:(lia) Links)
as(mid & fin & Visit & Commit & Exit & Time & Lm & Cm & Words & A & (copied & V) & Root).
destruct(price_journal_and_key start price lower bo M (declaration_base _ _ _ D) U P Rp
ltac:(pose proof(path_clock_bound _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia) Bo)
as(scratch & actual & Order & Before & Globals).
destruct(Globals _ _ Site)as(Js & Cs & Sk);rewrite Journal in Js;injection Js as <-.
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & B & _) & _).
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _ (reached_trans _ _ _ _ _ _ Site Visit))as(Jm & Cap & _).
destruct(Root storage ltac:(lia) Above Empty)as(Slot & Zero).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(history_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage Writer mid fin copied rv Mm
ltac:(lia) ltac:(lia) Tx Floor Cell Buf Code Q (conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero))))) A V Commit Words)
as(Ifin & W).

exact(conj(caller_table_links_frame fin t Exit (proj1 W))(admission_journal_frame fin t tx log Exit (proj2 W))).
Qed.
End QbtO.

Module QcZU.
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
Import Qaj QaD Qcg QQ9 Qaf Qat Qag Qbl Qf8 QT QCE QY.
Import QG Qaa Qsh QcM Qbt QaM Qau QaY.
Import Qauj Qbx Qcu QFa QcA Qao QaA Qa0.
Import Qoi QaG QZ QaI.
Import QBQ.
Import QU Qba QaE QaFO QaEN QoG Quy QaL QQ QJ Qac QN QaU Qad Qae.
Import alignment.
Import QZ.
Import QAt QcU QcF QaD Qat.
Import Qbl QaA QT Q06 QU QaE QoG QQ Qbp QJ Qac Qey QN Qad Qae.

Import Qy5.
Import QBQ Qbbc QbcX Qass Qbbb QanA Quy Qag Qj4 QoW Qar Qhw Qb2 Qaf QfB Qq5 QY.
Import QaC0 QbsD Qb3a QbL3 Qfx Qql Qbs.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QcP8.
Theorem guarded_append_all_key_frames {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->
reached root start(guarded_storage_append deleting tail)s ->evaluate(guarded_storage_append deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s journal_key_length=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit /\heap_ptr_at z(heap_next hp bytes) /\(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)(heap_next hp bytes)outer) /\journal_older_frame s z hp log /\globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes)).
Proof.
intros M H Fit LogEnd J N Room T O Align At Run.
unfold guarded_storage_append in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell mid(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)Bound)as(Pos & End).
unfold gas_cell;apply W;left;rewrite frame_slot_offset by lia;lia. }
destruct(published_journal_payload_frame root start mid done_ deleting tail log n (panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z & fin & Next & Pub & Fz & Names & (Target & Copy & _ ) & Keep & Away).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold heap_ptr_at;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
split;[|split;[|exact(eq_trans Names G)]].
2:{ intros a Low Out;rewrite(Away a);[exact(W a(or_introl Low))|].
unfold journal_record_cells;destruct(journal_slot_range log n Room Bound);lia. }
intros outer Row Past i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key & K0 & Reg);exists key;split.
+ rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+ exact(journal_key_region_grow hp outer key(heap_next hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(newly_copied_journal_key s hp outer (heap_next hp bytes) Row Align).
+ unfold heap_next;apply aligned_align.
+ rewrite Id in T;rewrite <-(journal_lookup_key_width s hp outer bytes Row T Read);exact Span.
Qed.
Theorem jset_records_all_key_frames {F} root(start s t:state 64 F)hp log n tab ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
aligned 3 hp ->
reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)top outer) /\journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top).
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_set_shape in Run,At.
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
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(guarded_append_all_key_frames root start b last false publish_journal hp log n tab (Word x)(Word y)ret Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe & Older & Globals).
assert(Post:(forall outer,truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->retained_journal_keys z log(w2n n+1)(heap_next hp bytes)outer) /\journal_older_frame s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes))).
{ split;[intros r Row Past;apply(Safe r (truncate_row_data s b hp r Mem Dom Byte Row));unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(reached_domain _ _ _ _ Next')(eq_sym(reached_domain _ _ _ _ At)))|split;[exact(eq_trans(Qql.reached_byte_order _ _ _ _ Next')(eq_sym(Qql.reached_byte_order _ _ _ _ At)))|rewrite Globals,G;reflexivity]]. }
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Post))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End QcZU.

Module QcZV.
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
Import QT Qax QQO QoG QcO QJ QN QeZ.
Open Scope N_scope.

Local Definition publication (p:prog 64):=match p with
| Seq (Assign Global k _) (Seq (Call _ f _) _) =>
(bool_decide(k=strlit "journal_n") && bool_decide(f=strlit "htab_set"))%bool
| _=>false end.
Local Definition calls:=Eval vm_compute in fwd_iter 24(QcO.callees(function_body guestFn_jset)).
Local Definition member f:=List.existsb(fun g=>bool_decide(f=g))calls.
Lemma publication_unique {F}(s u v:state 64 F):
code s=guest_table ->
reached(function_body guestFn_jset)s publish_journal u ->
reached(function_body guestFn_jset)s publish_journal v ->u=v.
Proof.
assert(Closed:List.forallb(excluded_entry publication member)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Path:checked_spine publication member(function_body guestFn_jset)=true)by(vm_compute;reflexivity).
intros C A B;exact(spine_site_unique publication member Closed _ s u v publish_journal Path C eq_refl A B).
Qed.
End QcZV.

Module QcZW.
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
Import QaA QY QT QU QHc QZ QaE QcZU Qfx QcxO QiL Qass QaD QQ QJ Qac QGr QcZV Qhr QN QcA Qad Qau Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Theorem sender_jset_writer {F}(s t:state 64 F)hp tx log tab key val ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
aligned 3 hp ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n hp ->leaf_table_slot s tx 16 tab ->owner_journal s tx log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en /\
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\state_frame t=state_frame fin /\clock t=clock fin /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\w2n n<journal_capacity /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\journal_older_frame s en hp log /\ owner_journal en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Slot (Hist & num & Count & CapN & Targets) Run.
set(root:=function_body guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(jset_before_publication_frame root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(jset_records_all_key_frames root start s t hp log n tab ret M H Fit ltac:(lia) J Cap Count T Al0 At Run)
as(top & other & _ & Reach & _ & _ & _ & _ & _ & Ph & Retained & Older & _).
pose proof(publication_unique s z other (proj1 M) Site Reach)as <-.
unfold heap_ptr_at in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(jset_publishes_catalog root start s t hp log n tab ret
(fun tb _=>exists off,List.In off[16;48;64] /\leaf_table_slot s tx off tb)
M H Fit ltac:(lia) J Cap Count T (ex_intro _ 16(conj(or_introl eq_refl)Slot)) Targets At Run)
as(_ & zz & _ & Reach2 & _ & _ & _ & _ & _ & _ & NewTargets).
pose proof(publication_unique s z zz (proj1 M) Site Reach2)as <-.
pose proof Count as N.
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
assert(SiteEn:reached (function_body guestFn_jset) s(function_body guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists [ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(journal_capacity)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(owner_hist_at_entry s z en tx log hp next n Hist Count H Older D B
ltac:(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size) Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+ change(FLOOKUP(globals z |+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+ rewrite frame_slot_offset by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb & ky & val0 & Cell & K0 & V0 & off & I & Dom & Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
* assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
* change(gas_cell z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell;rewrite Older;[exact Sl| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcZW.

Module Qbxp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QcEK Qit Qas QdK QY QT QU QZ QaE QaD QQ Qyu Qbg6 Qx2 Qab QCo QGr Qcfh Qcp1 QaoC QcZW Qar Qaz QaJ Qad Qbe QaS Qau QtO.
Open Scope N_scope.
Import Parameters.

Import Ast.
Theorem sender_jset_history {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
leaf_table_slot s tx 16 tab ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
query_owned extra key ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->

fee_links tx log s ->owner_journal t tx log.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V (Fit & Cover) Run (Links & Old).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & Bounds & _).
destruct(sender_jset_writer s t hp tx log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia) J Cap T K V A ltac:(lia) TxFit Slot Old Run)
as(en & fin & rv & next & count & At & Body & Frame & _ & Te & Ke & Ve & Al & Span & _ & Gl & Dom & Byte & Write & Je).
assert(Hn:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm [<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le & Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:gas_cell en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact(proj2 Slot)| |];
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }

apply(admission_journal_frame fin t tx log Frame).
refine(admission_set_history bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _
ltac:(intro E;discriminate E) Member Se (path_mapped _ _ _ _ M At) Te Ke Ve Fit Cover Body Je).
refine(journal_caller_links s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) (proj1 Layout) Low ltac:(lia)
(ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span))))) Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
apply Write;lia.
Qed.
Import extra.
Theorem sender_write_history {F}:admission_write_history (F:=F).
Proof.
intros s t bs pl rows n bo arr tx log buf cell dir floor extra expr out key value
M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run (Links & Old).
pose proof Layout as((hp & old & fresh & H & A & Limit & BsFit & TxFit & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member _ _ _ _ _ Tr Member)as(xs & item & ys & Eq & Slot & _).
set(tab:=table_address item)in *.
assert(Dst:eval s(writer_field TransactionWrite)=Some(ValWord tab))
by(exact(withdrawal_field_value s "ts" tx 16 tab Ts Slot)).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).

apply(admission_journal_frame z (set_locals(locals s)z) tx log eq_refl).
exact(sender_jset_history en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap Slot eq_refl eq_refl eq_refl Q Body
(conj(caller_table_links_frame s en eq_refl Links)(admission_journal_frame s en tx log eq_refl Old))).
Qed.
End Qbxp.

Module QcZX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QapR Qzr QaL Qai Ql9 QJ QCo QbJk QbtO Qbxp QN QG Qao Qdp.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Theorem environment_owner_history input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->

child_run admission_binding p after_check bound ->
caller_table_links bound ->

forall tx log,
FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->fee_links tx log e.
Proof.
intros D start U P Path Head Tail Edge Links.
exact(admission_to_environment_journal input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links (sender_edits_from_writes input ctxt s0 k lower D U P sender_write_history)).
Qed.
End QcZX.

Module Qbjm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QceG QapR Qas QlG QMp Qav Qzr Qhx Qaf6 Qbg Qak QaO QaL QQ QYG QaeL QRL Qab Qai Ql9 QcB QJ Qaa QN QG QH9 Qch Qad Qao Qbs Qqh Qdp.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Local Example admission_sender_local:spine_slot environment_mark(strlit "sender")admission_binding=true.
Proof. vm_compute;reflexivity. Qed.

 

Theorem admission_price_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_table_links m ->
exists p,caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m /\
caller_path environment_mark environment_allocation e admission_binding p /\lower<=clock p /\caller_table_links p.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Links.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start QcB.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding)by(vm_compute;reflexivity).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path First)as(p & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & hcat & tabcat & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).

destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At ltac:(lia) Head)as(alloc & key & ToAlloc & Hp & Sender & Transfer).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G & C & Words).
pose proof(cut_path_reaches _ _ _ _ _ ToAlloc)as R.
pose proof Group as(h & _ & _ & H & _ & Limit & _ & _ & Bg & Tg & _).
destruct(observed_output_floor (mark_bind "sender" "alloc") _ m alloc sender_allocation (w2n h)
(proj1(proj2 alloc_observers)) (proj1(path_mapped _ _ _ _ M At)) (proj1 alloc_floor_checks)
ltac:(exists h;split;[exact H|lia]) R eq_refl)as(key0 & Hk & Lh & _).
unfold heap_ptr_at in Hk;rewrite Hp in Hk;injection Hk as <-.
destruct Im as((hh & sk & hdr & tab & _ & _ & _ & Ord & _) & _).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor ltac:(lia) ltac:(lia) G C)as(Fit & _ & (Live & Bounds & _) & Sc & Keep).
pose proof Live as(stop & _ & _ & Pstop & _ & _ & _ & _ & Bp & Tsp & _).
pose proof(Bounds stop Pstop key 24 (or_intror(conj eq_refl eq_refl)))as(_ & _ & KeyEnd).
exists p;split;[exact Head|split;[exact Tail|split;[lia|]]].
assert(Grow:w2n h<=w2n stop)by lia.
refine(admission_caller_links m p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) Group (Gap _ _ _ Group)
Margin ltac:(lia) (ex_intro _ h(ex_intro _ stop(conj H(conj Pstop Grow))))
(reached_domain _ _ _ _ A) (reached_byte_order _ _ _ _ A) _ _ _ Links).
- now rewrite Bp,Bg.
- now rewrite Tsp,Tg.
- intros h0 x Ph Lx Ex Away;unfold heap_ptr_at in Ph;rewrite H in Ph;injection Ph as <-.
rewrite Keep by lia;exact(Words h x H Away Ex).
Qed.
End Qbjm.

Module QcZY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qyu Qx2 QnV Qn3 Qdq Qcw QdK Qd9 Qlq Qfk Qe4 Qcc Qap Qak Qai QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbV Qb8 Qbd QaS QaJ QbU Qa3 Qcr Qar Qam Qaz Qas QbN QZ QY QaD Qac QU Qae Qab Qb7 QaG.
Import panLang.
Import QCx QVL QYl Qqh QLa QV8 QcW Qav QWm QWT QfF Qbg QbI QT.
Import QaO QKu Qag.
Import QWJ Ql4 QYF QXR QH9 QaL Qkc Ql9 Qay Qby Qog Qat ProtectedGlobal QaW Qao QwV QbH.
Import QY7 QIy QY6 QWI QoR Qv9 QJv QfO QqH QaC QkD QAx QlG Qcl.
Import QZB QZC QGp QhZ QnM Qdr Qms.
Import Q0O QRL QY8 QVM QMp Qb6 Q0y Qbu.
Import QYG QO6 Qey Q1a QGZ QbP Qjr QaY.
Import extra.
Import Q3m Q4b QUd Qbl Q2L QgO Qa7 QpK QdL QeX QjU Qbp QbG.
Import Q5h Qzr.
Import Q2O QpH.
Import Q5z QfZ Qbr QaV Qkz QTJ.
Import Q8O Qaiz Q26 QLS Qah QfE Qbb QH9 Q7c QGp.
Import QaeY Qahi QdJ QjX Qlf Qcb Q8u.
Import QaPQ Qa3i Qbg8 Qap0.
Import Qbg9 QauT QagM.
Import QMp.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qak Qbc Qaf Qai Qcj QaO Qao QcR Qb3 QpU QlE QcB QbX QtE QEN Qms QY Qad Qae QdX Qax.
Import QkJ Qac QIj QRd QG3.
Import Ql9 QhZ QM5 QbN Qas QdK QaL QeC Qa5 Qjr Qbx Qat Q0K Qcy Qbi QaA QaY QbB.
Import Parameters.
Import QbX QH5 QdK QcB QbN Qas Qao QG QN QT QJ Qaf QQ Qab Qaa Qai QaY QbQ Qad QaA.
Import Ql9.
Import Qahl QGp.
Import QaeL Qaf6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

 

Import QapR QbEM Qdp.
Theorem admission_after_price input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(binding_name "price")admission_binding p(transaction_after_fresh false)m ->
caller_path environment_mark environment_allocation e admission_binding p ->
caller_table_links p ->
exists bound,child_run admission_binding p after_check bound /\
caller_path environment_mark environment_allocation e after_check bound /\caller_table_links bound.
Proof.
intros D start U P (Root & Fresh & Path & Cut & Mf & Catalog & Receipt & Seed & Sp & Cells & Low & Initial & Ptr & Gap) Head Tail Links.
pose proof Cells as(c & InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
pose proof Initial as(OutPre & PreCats).
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
destruct(fresh_transaction_catalog_with_journal start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx & log & buf & dir & floor & Journal & Step & Cm & Floor & BufLow & Al & Buf & Group & Scan & Name).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im & FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start QcB.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_ & _ & Pl & _) & _ & _ & h & tab & parts & records & zones & kb & lo & _ & _ & _ & _ & _ & Code & _).
destruct Receipt as(pub & rcs & count & _ & _ & _ & Margin & Rc & End & _).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key & storage & Sender & Fit & Q & L & Cs & Sl & Rt & Order).
destruct ProofBatch0117.Q8O.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(admission_sender_empty_rows input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia) Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia) Margin Ptr Gap FreshSite Fresh)
as(key0 & hi & Sender0 & KeyAlign & Fit20 & HKey & Ts & Empty).
unfold has_word in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as <-.
exact(price_binding_links input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia) ltac:(lia) Code ltac:(lia) (Low c InC) Buf Fit Q Sender KeyAlign HKey Empty L Cs Links).
Qed.
End QcZY.

Module QNz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qbdu QapR Qbxo QfZ QbG QfE QlG QdK QT Qah QU Qav Qzr Qap Qaf6 QaV Qak QaO Qbb QaE Qbr QaL QQ Qcc Qyu Q26 QaeL QVM QKu Q8O QaPQ QLS Qn2 Qx2 Qai Qa3i Ql9 Qaf QcB QJ QCo QbS9 Qaa QN Qam QaJ5 Q8u QG Qaz Qao Qdp.
Import QHW.
Open Scope N_scope.
Definition indexed_admission (start site e:state 64 HostMemory.HostMemory) lower :=
admission_route start site e lower /\
exists pre mid first bs pl rows n bo arr ws cells,
admission_index_path start pre mid e first lower bs pl rows n bo arr ws cells.

Local Opaque guestAst guest_table.

 

Import QGr QcZX Qbjm QcZY Qgn.
Theorem indexed_environment_owner input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->
forall tx log,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->owner_journal e tx log.
Proof.
intros D start U P Path Index tx log Ts J.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells M
(declaration_base _ _ _ D) U P Path Index)as Fresh.
destruct(admission_price_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path Fresh)
as(p & Head & Tail & Time & Live).
destruct(admission_after_price input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)
as(bound & Edge & Post & Links).
exact(proj2(environment_owner_history input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links tx log Ts J)).
Qed.
End QNz.

Module QcEN.
Import Qao Qaa.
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
Import HostMemory.
Import Qaw QfF Qcx QhU QbwN Qb6 Qas QaAe QlG Qah Qzr QQO Qap Qbu QaE Q8N QaL QQ QcO Qyu QCx QjS Ql9 Qaf QJ QHW Qli QcEG Qco Qa5 QN Qam Qar QG QH9 Qaz Qad QzL Qdo.
Open Scope N_scope.

Import QNc Qew QMM QbN QmF Qa3 Qbj Qa2 QbV Qbe Qcr Qk1 Qhh QaG Qc9 Qac.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem warming_entry_cache (start e site:S)bs arr:
code e=guest_table ->caller_path process_message_binding invoke_message site environment_allocation e ->
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) ->
warming_state_frame e site ->
(forall h x,heap_ptr_at e h ->w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
entry_cache start e bs arr ->entry_cache start site bs arr.
Proof.
intros Code Tail Rows ((h & top & H & Ptr & Grow) & _ & Dom & Byte & _) Keep
(hp & world & item & P & Work & Cache & Place & Gap).
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit e h world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
specialize Keep with (h:=h).
exists top,world,item;refine(conj Ptr(conj Work(conj _(conj _ _)))).
- refine(cache_regions_frame e site h top world item Cache (proj1 Grow) (warm_world_count e site Code Tail) Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_ & _ & B).
apply(Keep a H);unfold contained_word in Cell;[|lia].
destruct Seg as[(-> & _)|Sg];[lia|].
destruct Cache as(_ & _ & _ & Room & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Sg);lia.
- apply(placed_cache_frame e site h world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- intros b len Seg;destruct(Gap b len Seg)as[Old|[New Sep]];[now left|right;split;[exact New|]].
exact(Rows _ Sep).
Qed.

Import QoR QIy QvP QeZ Qax QNz QHW.
End QcEN.

Module Qzp.
Import Qab.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qbdu QapR Qbxo QfZ QbG QfE QlG QdK QT Qah QU Qav Qzr Qap Qaf6 QaV Qak QaO Qbb QaE Qbr QaL QQ Qcc Qyu Q26 QaeL QVM QKu Q8O QaPQ QLS Qn2 Qx2 Qai Qa3i Ql9 Qaf QcB QJ QCo QbS9 Qaa QN Qam QaJ5 Q8u QG Qaz Qao Qdp.
Import QHW.
Open Scope N_scope.
Import Qboo QcZT QNc QcZX QbtO Qbxp Qbjm Qgn QbN Qas.


Import QXA Qs1 Qew Qcx Qdo Qar QbV Qpz Qap5 Qbd.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma located_entry_cache (start e:S) bs pl rows n bo arr tx log buf:
located_cache start e bs pl rows n bo arr tx log buf ->entry_cache start e bs arr.
Proof.
intros (Work & world & item & Low & Cache & Place & Gap &
(hp & old & fresh & H & _ & _ & _ & Fit & _ & _ & Block & Tx & _ & Group & _) & _ & Apart).
exists hp,world,item;refine(conj H(conj (Work world(proj1 Cache))(conj _(conj Place _)))).
- exact(cache_regions_frame e e tx hp world item Cache ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- intros b len Seg;destruct(proj2(proj2(Gap b len Seg)))as[Early|Late];[now left|right;split;[exact Late|]].
intros top xs Slots Ready r In c k Sg.
assert(Eq:xs=old).
{ apply(bound_instance_list_unique e top hp bs _ xs old Slots Block Ready).
intros q I;exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl I)))). }
subst xs;exact(Apart hp old fresh H Block Tx Group r (in_or_app _ _ _ (or_introl In)) b len c k (or_intror Seg) Sg).
Qed.

Theorem indexed_entry_to_environment input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start pre m e first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs ->entry_cache start pre bs arr ->
entry_cache start e bs arr /\
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Path Index Cache.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof Path as(Root & Fresh & Route & Cut & _ & _ & _ & _ & _ & (cell & InC) & _ & (_ & Cats) & _).
assert(At:reached QG.entry_call start QcB.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock pre)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(observed_block_allocation _ _ start pre lower ProofBatch0119.Qap5.transaction_output_observer M Base U P Root Time)
as(other & init & Bo & Init & Ptr0 & To).
pose proof(admission_fresh_index start pre m e first lower bs pl rows n bo arr ws cells M Base U P Path Index)as LiveIndex.
destruct(admission_price_links input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path LiveIndex)
as(p & Head & Tail & Tp & Live).
pose proof(fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p D U P Path
(fun tx log buf J Name Active=>prior_cache_allocate start pre m lower bs pl rows n bo arr tx log buf M Base U P At Time Fresh
(catalog_entry_prior input ctxt s0 k init _ pre bs bo arr pl rows n cell log D Init To (Cats cell InC) J Cache) Active)
Head Tail Tp Live)as Price.
destruct(admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p
D U P Path Head Tail Live (sender_edits_from_writes input ctxt s0 k lower D U P sender_write_history) Price)
as(tx & log & buf & Ts & J & Located & _).
split;[|exists tx,log,buf;exact(conj Ts(conj J(proj2 Located)))].
exact(located_entry_cache start e bs pl rows n bo arr tx log buf Located).
Qed.

Import QcEN QNz QmF QH9 QaAe QMM Qa5.

Definition admission_links (start:S) lower:=
forall pre m env first bs pl rows n bo arr ws cells,
admission_index_path start pre m env first lower bs pl rows n bo arr ws cells ->
linked_block_index pre bs.

Definition admission_packet (start site:S) lower bs :=
exists e pl rows n bo arr tx log buf,admission_route start site e lower /\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.

Definition admitted_invocation (start en site:S)lower bs arr:=
(exists e,indexed_admission start site e lower) /\
(admission_links start lower ->entry_cache start en bs arr ->entry_cache start site bs arr /\admission_packet start site lower bs).

Theorem admission_cache_at_invocation input ctxt s0 k en m e site first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
admission_index_path start en m e first lower bs pl rows n bo arr ws cells ->
caller_path process_message_binding invoke_message site(transaction_after_fresh false)m ->
admission_route start site e lower ->
(forall prop,represented_rows e bs prop ->represented_rows site bs prop) ->
admitted_invocation start en site lower bs arr.
Proof.
intros D start U P Index Path Via Rows.
split.
{ exists e;split;[exact Via|exists en,m,first,bs,pl,rows,n,bo,arr,ws,cells;exact Index]. }
intros Links Cache.
destruct(indexed_entry_to_environment input ctxt s0 k en m e first lower bs pl rows n bo arr ws cells
D U P Index (Links en m e first bs pl rows n bo arr ws cells Index) Cache)as(Ready & tx & log & buf & Ts & J & Layout).
split.
2:{ exists e,pl,rows,n,bo,arr,tx,log,buf;split;[exact Via|].
destruct Via as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Keys) & _).
rewrite (Keys (strlit "ts")(or_introl eq_refl)),
(Keys (strlit "journal")(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
exact(conj Ts(conj J Layout)). }
destruct Index as(R & Fresh & PathE & _).
assert(First:first_before environment_mark process_message_binding(transaction_after_fresh false)=Some environment_allocation)
by(vm_compute;reflexivity).
destruct(split_caller_path environment_mark process_message_binding _ _ _ _ _ Path First)as(other & Head & Tail).
pose proof(caller_path_deterministic _ _ _ _ _ _ Head PathE)as ->.
destruct Via as(_ & _ & _ & _ & _ & _ & _ & _ & Frame & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(mapped_preserved _ _ _ _ Fresh (path_mapped _ _ _ _ M R))as Mm.
exact(warming_entry_cache start e site bs arr (path_code _ _ (proj1 Mm) _ _ (cut_path_reaches _ _ _ _ _ PathE)) Tail Rows Frame Keep Ready).
Qed.
End Qzp.

Module QanT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qaw Qcx Qas QY QHG QaD Qdh Qyu QN Qam Qar QbV Qdo.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
Lemma cache_separated_message {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ak ws item:
active_message_tables s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions ws item)s ->
leaf_table_slot s msg 152 first ->leaf_table_slot s msg 160 ak ->w2n first+88<=w2n ak ->
sourceBase<=w2n ws ->witness_storage_cache s tx ws item ->
exists hp old fresh warm,
runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm /\
(forall r,List.In r((old++fresh)++warm) ->apart_from(cache_regions ws item)r).
Proof.
intros Active (_ & _ & Away) (_ & A) (_ & K) Gap Base Cache.
destruct Active as(hp & old & fresh & warm & H & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj W(conj _ (conj ND Bounds))))))))))))))).
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(R & Clear).
exact(conj(fresh_instance_is_reusable s hp r R)Clear).
- intros r I;apply in_app_or in I as[Old|New].
+ refine(Away hp old fresh H Bl Tr _ r Old).
split.
* intros x X;destruct(proj1 Group x (in_or_app _ _ _ (or_introl X)))as(R & Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
* intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
+ assert(Higher:w2n first<=w2n(table_address r)).
{ unfold message_access_rows in W.
inversion W as[|a u aa us U Tail];subst.
inversion Tail as[|b v bb vs V Rest];subst.
inversion Rest;subst.
pose proof(proj2(proj1 U))as E;pose proof(proj2(proj1 V))as E'.
change(gas_cell s msg 152=panSem.Word(table_address u))in E.
change(gas_cell s msg 160=panSem.Word(table_address v))in E'.
rewrite A in E;rewrite K in E';injection E as Eq;injection E' as Eq'.
destruct New as[<-|[<-|[]]];[rewrite <-Eq;lia|rewrite <-Eq';lia]. }
intros b k c len J Seg.
pose proof(cache_regions_fit s tx ws item Base Cache b k J)as(_ & _ & Bound).
pose proof(proj1(proj1 Group r(in_or_app _ _ _ (or_intror New))))as R.
pose proof(reusable_segment_above_address s hp r c len(fresh_instance_is_reusable s hp r R)Seg).
unfold segment_apart;lia.
Qed.
End QanT.

Module QaYa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QbI Qcx QmB QhU Qas QY Qah QU QbU QQ Qyu Qbd Qac QN Qam Qar QkW Qh1 QaJ Qad Qbe QaS Qdo.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import Qj3 Qa3 QT.
Definition address_mark_run {F}(s t:state 64 F):=
evaluate(mark_read_call 8 "addr",s)=(None,t) \/
exists ret,evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t).

 
Definition cache_query (bs addr:word 64)(extra:word 64->N->Prop):=
(96<=w2n addr /\w2n addr+20<=w2n bs) \/
(w2n addr+20<=dimword 64 /\
forall x,query_words addr 20 x ->exists b l,extra b l /\contained_word b l x).

Section Reserve.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
Local Abbreviation all_regions := (fun b k=>regular b k \/extra b k).
Local Abbreviation layout := (ordinary_mark_layout bs pl rows n bo arr tx log buf).

Lemma layout_with_regular (s:state 64 F):
layout extra s ->layout all_regions s.
Proof.
intros(G & Fit & Apart);split;[exact G|split].
- destruct G as(h & _ & _ & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound).
intros hp H b k [R|X];[|exact(Fit hp H b k X)].
unfold heap_ptr_at in H;rewrite P in H;injection H as <-;exact(Bound b k R).
- intros hp old fresh H Bl Tr Gr r I b k c l [R|X];[exact(proj2(proj1 Gr r I)b k c l R)|exact(Apart hp old fresh H Bl Tr Gr r I b k c l X)].
Qed.

Lemma mark_reserved_address (s t:state 64 F) addr:
mapped s ->layout extra s ->
cache_query bs addr extra ->has_word s(strlit "addr")addr ->address_mark_run s t ->
layout extra t /\owns_kept all_regions s t.
Proof.
intros M Layout Query Addr Run.
pose proof(proj1 Layout)as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
assert(Site:exists (block:bool) row tab en fin rv,
List.In row(if block then block_rows++[account_index_table] else tx_rows) /\
record_key_size row=20 /\gas_cell s (if block then bs else tx)(record_offset row)=Word tab /\
has_word en(strlit "t")tab /\has_word en(strlit "key")addr /\has_word en(strlit "value")(n2w 1) /\
state_frame en=state_frame s /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin).
{ destruct Run as[TxRun|(ret & BlockRun)].
- set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item)addr (proj1 M) Ts Slot Addr TxRun)
as(en & fin & rv & E).
exists false,row,(table_address item),en,fin,rv;exact(conj Member(conj eq_refl(conj(proj2 Slot)E))).
- assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot BlockRun)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
exists true,account_index_table,(table_address item),en,fin,rv.
exact(conj Member(conj eq_refl(conj(proj2 Slot)(conj T(conj K(conj V(conj Entry(conj Body Exit)))))))). }
destruct Site as(block & row & tab & en & fin & rv & Member & Width & Slot & T & K & V & Entry & Body & Exit).
assert(Ge:layout all_regions en).
{ change(layout all_regions(state_frame en));rewrite Entry;exact(layout_with_regular s Layout). }
assert(Se:gas_cell en (if block then bs else tx)(record_offset row)=Word tab)
by(change(gas_cell(state_frame en)(if block then bs else tx)(record_offset row)=Word tab);rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Room:w2n addr+20<=dimword 64)by(destruct Query as[[_ U]|[U _]];lia).
assert(Cover:forall x,query_words addr 20 x ->exists b l,all_regions b l /\contained_word b l x).
{ intros x Q;destruct Query as[(Low & High)|(_ & Extra)].
2:{ destruct(Extra x Q)as(b & l & R & C);exists b,l;exact(conj(or_intror R)C). }
destruct(preblock_query_covered bs pl rows n log bo arr builder tx addr 20 Low High Fit x Q)as(b & l & R & C).
exists b,l;exact(conj(or_introl R)C). }
destruct(ordinary_record_set bs pl rows n bo arr tx log buf all_regions en fin block row tab addr (n2w 1) rv
Ge Member Se Me T K V ltac:(rewrite Width;lia) ltac:(rewrite Width;exact Cover) Body)as(Done & Words).
- split.
+ change(layout extra(state_frame t));rewrite Exit.
destruct Done as(G & Range & Away);split;[exact G|split].
* intros h P b l X;exact(Range h P b l(or_intror X)).
* intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
+ intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Reserve.

Lemma mark_cache_address {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item addr (extra:word 64->N->Prop):
(forall b len,cache_regions ws item b len ->extra b len) ->
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
witness_storage_cache s tx ws item ->cache_placed s ws bs ->
cache_query bs addr extra ->has_word s(strlit "addr")addr ->address_mark_run s t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
witness_storage_cache t tx ws item /\cache_placed t ws bs.
Proof.
intros Incl M Layout Cache Place Query Key Run.
destruct(mark_reserved_address bs pl rows n bo arr tx log buf extra s t addr M Layout Query Key Run)as(Next & Keep).
assert(Keys:memaddrs t=memaddrs s /\be t=be s /\FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ destruct Run as[R|(ret & R)];destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _);refine(conj D(conj B _)).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(mark_read_call 8 "addr",s)(proj1 M)ltac:(vm_compute;reflexivity) _ t R).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(function_body guestFn_record_pre_state_read,s)(proj1 M)ltac:(vm_compute;reflexivity) _ t R). }
destruct Keys as(Dom & Byte & Gl).
split;[exact Next|split].
- refine(cache_regions_frame s t tx tx ws item Cache (N.le_refl _) Gl Dom Byte _).
+ intros p k a J C;exact(Keep p k a(or_intror(Incl _ _ J))C).
- destruct Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp & _ & _ & Ptr & _).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QaYa.

Module QcZZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfy Qcx QmB QhU QY QT Qah QQ Qyu QUd QaYa QN Qam Qar QkW Qaz Qdo.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Lemma system_cache_code {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item rv (extra:word 64->N->Prop):
(forall b len,cache_regions ws item b len ->extra b len) ->
let key:=block_key_address bs in
mapped s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
witness_storage_cache s tx ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len -> w2n b+len<=w2n bs \/w2n key+64<=w2n b) ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
witness_storage_cache t tx ws item /\cache_placed t ws bs.
Proof.
intros Incl key M Layout Cache Place Gap K Low High Run.
pose proof(layout_with_regular bs pl rows n bo arr tx log buf extra s Layout)as Full.
destruct(ordinary_code_lookup bs pl rows n bo arr tx log buf _ s t rv M Full
(or_introl(active_key_region bs pl rows n bo arr tx log _)) K Low High Run)as(Done & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- destruct Done as(G & Range & Away);split;[exact G|split].
+ intros h P b l X;exact(Range h P b l(or_intror X)).
+ intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
- pose proof Cache as(_ & (_ & Slot) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
+ refine(cache_regions_frame s t tx tx ws item Cache (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(function_body guestFn_get_code,s)(proj1 M)ltac:(vm_compute;reflexivity) _ t Run).
* intros b len a J C;apply(Keep b len a(or_intror(Incl _ _ J))C).
fold key;destruct C as[L R];destruct J as[(-> & ->)|Seg];[lia|specialize(Gap b len Seg);lia].
+ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp & _ & _ & Ptr & _).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep (n2w 88)(w2n bs+80-88)a).
* left;left;right;right;right;right;right;split;reflexivity.
* unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
* fold key;lia.
Qed.
End QcZZ.

Module QcZ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qys Qcx QmB QhU Qb7 Qas QY QT Qah QHG QjK Qyu QCx Qai Qaf QJ Qc9 Qcf Qaa QN Qar QG QkW QbV Qe4 Qfk Qdo.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem system_cache_witness input ctxt s0 k sys s t rv lower bs pl rows n bo arr tx log buf ws item (extra:word 64->N->Prop):
(forall b len,cache_regions ws item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_block_read s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
witness_cache_after_workspaces start ws ->witness_storage_cache s tx ws item ->cache_placed s ws bs ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
witness_storage_cache t tx ws item /\cache_placed t ws bs.
Proof.
intros Incl D start Sys At U P Layout (Sp & _ & _ & nib & K & Low) Cache Place Run Cut.
pose proof Layout as((hp & old & fresh & Ptr & Al & Hi & BT & TH & _ ) & Bounds & _).
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ Site)as C.
pose proof(eq_trans(initialized_system_nibble_origin input ctxt s0 k sys _ s D Sys At)K)as Nib.
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a A B;apply(witness_word_kept s t a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib a lower rv D Site Ptr Hi B Nib ltac:(lia) ltac:(lia) U P Run Cut). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- destruct(returning_marked_heap_floor after_block_read s t(w2n hp)rv C eq_refl eq_refl eq_refl
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
pose proof(active_witness_return input ctxt s0 k sys s t lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) rv
D Sys At U P (proj1 Layout) ltac:(lia) Run Cut)as Group.
refine(ordinary_mark_layout_older s t bs pl rows n bo arr tx log buf _ hp next Layout Group Ptr H ltac:(lia) Dom Byte _).
intros;apply Keep;lia.
- split.
+ refine(cache_regions_frame s t tx tx ws item Cache (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 decoder_keeps_ws)(after_block_read,s)C ltac:(vm_compute;reflexivity) _ t Run).
* intros b len a J [L R];pose proof(Bounds hp Ptr b len(Incl _ _ J))as(_ & _ & Bound).
apply Keep;[|lia]. destruct J as[(-> & _)|Seg];[lia|].
pose proof(reusable_segment_above_address s tx item b len(fresh_instance_is_reusable _ _ _ Ready)Seg);lia.
+ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia.
Qed.
End QcZ0.

Module QcZ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcx QhU Qb7 QT QU Qak QQ Qyu Qab Qai Qhy QJ QaY Qc9 Qac QaYa QcZ0 Qaa QN QG Qdo.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Theorem system_cache_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf ws item target rv (extra:word 64->N->Prop):
(forall b len,cache_regions ws item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra st ->
witness_cache_after_workspaces start ws ->witness_storage_cache st tx ws item ->cache_placed st ws bs ->
has_word st(strlit "addr")target ->cache_query bs target extra ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
witness_storage_cache last tx ws item /\cache_placed last ws bs.
Proof.
intros Incl D start Sys Site U P Layout Work Cache Place Addr Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
set(Packet:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf extra u /\
witness_storage_cache u tx ws item /\cache_placed u ws bs).
assert(G:Packet st)by exact(conj Layout(conj Cache Place)).
change(Packet last).
destruct(block_lookup_frame_reached_read _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- change(Packet(state_frame last));rewrite Eq;exact G.
- assert(MarkG:Packet en)by(change(Packet(state_frame en));rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct MarkG as(L & C & B).
pose proof(mark_cache_address en fin bs pl rows n bo arr tx log buf ws item target extra Incl Me L C B Query Key (or_intror(ex_intro _ v Mark)))as Fin.
assert(Gw:Packet before)by(change(Packet(state_frame before));rewrite Next;exact Fin).
pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Run,Read in End;cbn[snd]in End.
destruct Gw as(Lw & Cw & Bw).
change(Packet(state_frame last));rewrite Exit.
exact(system_cache_witness input ctxt s0 k sys before done_ rv lower bs pl rows n bo arr tx log buf ws item extra Incl
D Sys(reached_trans _ _ _ _ _ _ Site AtW)U P Lw Work Cw Bw Read ltac:(lia)).
Qed.
End QcZ1.

Module Qcp2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qdu QbN QfF Qcx QmB QhU Qas QY QT Qah Qtb QU Qav Qwa Qak Qcb QI5 QQ QGz Qyu QCx Qab Qai Qdc QJ QaY Qc9 Qac QcZZ QcZ1 QaYa Qbx QbII Qaa QN Qar QG QkW Qaz Qdo.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem reserved_address_cache input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev (extra:word 64->N->Prop):
(forall b len,cache_regions world item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra ex ->
has_word ex(strlit "addr")target ->cache_query bs target extra ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra ef /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros Incl D start At SiteEx U P Time Bs Lo EndTx Work Cached Placed Gap Init KeyEx Query Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(declaration_base _ _ _ D)as Bs0.
pose proof(path_mapped _ _ _ _ Ms SiteEx)as Mex.
destruct(ext_return_code_memory _ _ _ _ target ev(reached_root _ ex)(proj1 Mex) KeyEx Call)
as(mark & after & result & value & lookup & codefin & cv & Addr & Frame & Mark & AfterAt & After & Site & Code & CodeKey & Ef & Credit & Slice & Memory & Carry).
set(Packet:=fun u:state 64 HostMemory.HostMemory=>ordinary_mark_layout bs pl rows n bo arr tx log buf extra u /\
witness_storage_cache u tx world item /\cache_placed u world bs).
assert(Step:forall x y,mapped x ->Packet x ->has_word x(strlit "addr")target ->
evaluate(mark_read_call 8 "addr",x)=(None,y) ->Packet y).
{ intros x y Mx (L & C & Q) A R.
exact(mark_cache_address x y bs pl rows n bo arr tx log buf world item target extra Incl Mx L C Q Query A (or_introl R)). }
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Frame;exact Mex).
assert(Pm:Packet mark)by(change(Packet(state_frame mark));rewrite Frame;exact(conj Init(conj Cached Placed))).
pose proof(Step mark after Mm Pm Addr Mark)as Pa.
pose proof(mapped_preserved _ _ _ _ Mark Mm)as Ma.
assert(AddrA:has_word after(strlit "addr")target).
{ destruct(returning_local_call mark after None _ _ Mark)as(pc & l & sh & v & m & Ent2 & Ev & Eq & Names);unfold has_word;rewrite Names;exact Addr. }
assert(Result:Packet result).
{ destruct(optional_mark_branches _ _ after result target value AfterAt (proj1 Ma) AddrA After)
as[Hit|(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final)].
- change(Packet(state_frame result));rewrite Hit;exact Pa.
- assert(M2:mapped second)by(change(mapped(state_frame second));rewrite Entry;exact Ma).
assert(P2:Packet second)by(change(Packet(state_frame second));rewrite Entry;exact Pa).
destruct(Step second st M2 P2 SecondAddr Second)as(Layout & Ready & Place).
assert(AddrS:has_word st(strlit "addr")target).
{ destruct(returning_local_call second st None _ _ Second)as(pc & l & sh & v & m & Ent2 & Ev & Eq & Names);unfold has_word;rewrite Names;exact SecondAddr. }
pose proof(reached_return_time _ _ _ _ St)as Tst;rewrite Call,Read in Tst;cbn[snd]in Tst.
change(Packet(state_frame result));rewrite Final.
exact(system_cache_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf world item target rv extra Incl
D At (reached_trans _ _ _ _ _ _ SiteEx St) U P Layout Work Ready Place AddrS Query Read ltac:(lia)). }
destruct Result as(Lr & Cr & Pr).
pose proof(proj1 Lr)as Gr.
pose proof Gr as(hp2 & old2 & fresh2 & Ptr2 & Al2 & Hi2 & Fit2 & TFit2 & B2 & _).
destruct(Memory hp2 Mex Ptr2 Hi2)as(next & Hn & Span2 & Ts2 & Dom & Byte & Keep).
pose proof(reached_trans _ _ _ _ _ _ SiteEx Site)as SiteM.
pose proof(reached_trans _ _ _ _ _ _ At SiteM)as CodeAt.
assert(Aln:aligned 3 next)by(exact(reached_code_heap_alignment start lookup next M Bs0 CodeAt Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B2,<-Bs;exact(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (function_body guestFn_process_unchecked_system_transaction) sys _ lookup (proj1 Ms) eq_refl SiteM)). }
assert(Gl:active_block_transaction_tables lookup bs pl rows n bo arr tx log (BuilderKeyBuffer buf)).
{ apply(active_table_frame result lookup bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp2 next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D At SiteM)as(owner2 & B3 & Buf).
pose proof Gl as(h3 & o3 & f3 & _ & _ & _ & _ & _ & BG & _);rewrite BG in B3;injection B3 as <-.
pose proof(ordinary_mark_layout_older result lookup bs pl rows n bo arr tx log buf _ hp2 next Lr Gl Ptr2 Hn (proj1 Span2) Dom Byte (fun a _ H=>Keep a H))as Ll.
assert(W:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms) system_keeps_cache_pointer SiteM)).
rewrite(run_keeps_key _ _ (proj1 decoder_keeps_ws) (after_account_mark(function_body guestFn_get_account_optional),after)
(proj1 Ma) ltac:(vm_compute;reflexivity) _ result After).
symmetry;exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ (proj1 Ms) system_keeps_cache_pointer (reached_trans _ _ _ _ _ _ SiteEx AfterAt))). }
assert(Cl:witness_storage_cache lookup tx world item).
{ refine(witness_cache_word_frame result lookup tx tx world item Cr (N.le_refl _) Dom Byte W _).
intros;apply Keep;lia. }
assert(Pl:cache_placed lookup world bs).
{ destruct Pr as(lo & hi & Min & Forest).
pose proof Forest as(tab0 & _ & _ & _ & _ & Eq & End & _).
pose proof Cr as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame result lookup world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia. }
pose proof(system_cache_code lookup codefin bs pl rows n bo arr tx log buf world item cv extra Incl (path_mapped _ _ _ _ M CodeAt)
Ll Cl Pl Gap Buf Lo EndTx Code)as Fin.
change(Packet(state_frame ef));rewrite Ef;exact Fin.
Qed.

Theorem system_address_cache input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n tx ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)ex ->
has_word ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)ef /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros D start At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key Low High Call.
exact(reserved_address_cache input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev
(cache_regions world item) (fun _ _ H=>H) D At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key
(or_introl(conj Low High)) Call).
Qed.
End Qcp2.

Module Qdx9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qcx QhU Qas QT QbX Qav QaJ2 Qak QaE QQ Qyu Qai QcB QJ Qc9 Qs1 Qew QN Qam Qar QG Qaz Qdo.
Import Qad QiX.
Import QI5 Qaf Qac Qah Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
Theorem system_cache_allocate input ctxt s0 k sys m lower bs bo arr pl rows n cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
lower<=clock sys ->prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
entry_cache start sys bs arr ->
evaluate(QcB.fresh_tx_call,sys)=(None,m) ->
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache m tx world item /\cache_placed m world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)m.

Proof.
intros D start U P At Time Cat Cache Fresh.
pose proof Cat as((B & _ & _ & Low & End & _) & _ &
(hp & log & buf & items & r & H & J & Kb & Al & AB & Space & Bind & Group & Unique & Bounds & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as Base.
assert(Site:reached QG.entry_call start QcB.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(fresh_entry_tables start sys m lower bs pl rows n bo arr log (BuilderKeyBuffer buf) M Base Site U P Time Fresh
ltac:(lia) B (ex_intro _ hp(ex_intro _ items(conj H(conj Bind(conj Group(conj Unique Bounds)))))))as(tx & Active).
exists tx,log,buf;split.
{ pose proof Active as(stop & old & new & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(fresh_call_block_frame start sys m lower M Base Site U P Time Fresh)as(v & Hv & Tv & _).
unfold heap_ptr_at in H,Hv;rewrite H in Hv;injection Hv as <-;rewrite Ts in Tv;injection Tv as <-.
destruct Cat as(_ & _ & _ & hh & dir & parts & records & zones & kb & floor & _ & _ & _ & _ & _ & Span & _);lia. }
split;[exact J|split;[exact Kb|]].
destruct(prior_cache_allocate start sys m lower bs pl rows n bo arr tx log buf M Base U P Site Time Fresh
(system_entry_prior input ctxt s0 k sys lower bs bo arr pl rows n cell log D U P At Time Cat J Cache) Active)as(world & item & Work & Ready & Place & Gap & Layout).
exists world,item;refine(conj Work(conj _ (conj Ready(conj Place(conj _ Layout))))).
2:{ intros b len Seg;destruct(Gap b len Seg)as(K & J0 & A & _);exact(conj K(conj J0 A)). }
destruct(fresh_tx_site_heap start sys QcB.fresh_tx_call M Base eq_refl Site)
as(h & Ptr & Low0 & High0 & Align).
destruct(fresh_call_block_frame start sys m lower M Base Site U P Time Fresh)as(v & Hv & Tv & _ & Dom & Byte & Words).
pose proof Active as(stop & old & new & _ & _ & _ & _ & _ & _ & Ts & _).
unfold heap_ptr_at in Hv;rewrite Ptr in Hv;injection Hv as <-;rewrite Ts in Tv;injection Tv as <-.
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)).
exists tx;refine(conj Ptr(conj Align(conj High0(conj Min _)))).
refine(witness_cache_word_frame m sys tx tx world item Ready (N.le_refl _) (eq_sym Dom)(eq_sym Byte) _ _).
- symmetry;exact(run_keeps_key _ _ (proj1 fresh_world_check)(QcB.fresh_tx_call,sys)
(path_code _ _ (proj1 M) _ _ Site)(proj2 fresh_world_check) _ m Fresh).
- intros a L U0;symmetry;apply Words;unfold sourceBase in Min;lia.
Qed.
End Qdx9.

Module QanU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QhU QT QU QbX Qav QLB Qak QaE QDp QQ Qyu Qab Qai QcB QJ Qhp Qc9 Qew Qcp2 Qdx9 Qbx QN Qam Qar QG Qaz QlX Qm0 Qm1 Qdo.
Import Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem system_cache_ext input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock sys ->
lower<=clock ef ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
evaluate(QcB.fresh_tx_call,sys)=(None,mid) ->
QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](function_body guestFn_ext_code_of)ls rt ->
evaluate(function_body guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(panSem.Return ev),ef) ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid ->
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache (set_var(strlit "code")ev(set_locals(locals mid)ef)) tx world item /\cache_placed (set_var(strlit "code")ev(set_locals(locals mid)ef)) world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)(set_var(strlit "code")ev(set_locals(locals mid)ef)).

Proof.
intros D start At U P Cut Time Cat Cache Lo Fresh Ent Call Rmid.
pose proof(proj1(proj1 Cat))as Bs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(declaration_base _ _ _ D)as Bs0.
pose proof(mapped_preserved _ _ _ _ Fresh Ms)as Mm.
destruct(ext_entry_target mid ls rt(proj1 Mm)Ent)as(target & Key & KeyEx).
assert(KeyS:has_word sys(strlit "target")target).
{ destruct(returning_local_call sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names).
unfold has_word in Key|-*;rewrite Names in Key;exact Key. }
destruct(system_target_origin start sys target (proj1 M) At KeyS)as(g & Member & Actual).
destruct(system_static_target start sys g M Bs0 At Member)as(ptr & G & TLo & _);rewrite Actual in G;injection G as <-.
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At KeyS)as(owner0 & B & THi);rewrite Bs in B;injection B as <-.
assert(SiteEx:reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)(set_locals ls(dec_clock mid))).
{ eapply reached_child;[exact Rmid|change system_after_new with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail);exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]. }
destruct(system_cache_allocate input ctxt s0 k sys mid lower bs bo arr pl rows n cell
D U P At Cut Cat Cache Fresh)as(tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Ready & Place & Gap & Layout).
pose proof(system_address_cache input ctxt s0 k sys (set_locals ls(dec_clock mid)) ef lower bs pl rows n bo arr tx log buf world item target ev
D At SiteEx U P Time Bs Lo EndTx Work Ready Place (fun b len I=>proj1(Gap b len I)) Layout KeyEx
ltac:(unfold sourceBase in TLo;lia) ltac:(lia) Call)as(L & C & Q).
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;exact(conj Work(conj OriginCache(conj C(conj Q(conj Gap L))))).
Qed.
End QanU.

Module QanH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA QhU QT QbX QaE Qyu Qai Qaf QcB QJ QaY Qhp Qc9 Qac Qew QanU QfB QN Qam Qar QG Qaz QlX Qao Qdo.
Import Qcx.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem system_cache_ready input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists ready last,reached(function_body guestFn_process_unchecked_system_transaction)sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return ret),last) /\state_frame fin=state_frame last /\lower<=clock last /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache ready tx world item /\cache_placed ready world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
ordinary_mark_layout bs pl rows n bo arr tx log buf(cache_regions world item)ready.

Proof.
intros D start At U P Cut Run Cat Cache Lo.
pose proof(evaluate_clock _ _ _ _ Run)as Time.
pose proof(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ At)as C.
pose proof Run as SeqRun.
change(evaluate(Seq QcB.fresh_tx_call system_after_new,sys)=(Some(panSem.Return ret),fin))in SeqRun.
destruct(returning_sequence QcB.fresh_tx_call _ _ _ _ eq_refl SeqRun)as(mid & Fresh & Tail).
assert(Mid:reached (function_body guestFn_process_unchecked_system_transaction)sys system_after_new mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]system_ext_tail,mid)=(Some(panSem.Return ret),fin))in Tail.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs & pc & ls & rt & ev & ef & last & Args & Look & SiteEx & Call & Post & Running & Exit).
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ C _ _ Mid) Fn Look)as ->.
assert(Tick:clock mid<>0).
{ intro Z;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite Args,Look,Z in Tail;discriminate Tail. }
pose proof(reached_return_time _ _ _ _ SiteEx)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(reached_return_time _ _ _ _ Post)as E;rewrite Run,Running in E;cbn[snd]in E.
exists (set_var(strlit "code")ev(set_locals(locals mid)ef)),last;split;[exact Post|split;[exact Running|split;[exact Exit|split;[lia|]]]].
exact(system_cache_ext input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef
D At U P ltac:(lia) ltac:(lia) Cat Cache Lo Fresh (ex_intro _ vs(conj Args(conj Look Tick))) Call Mid).
Qed.
End QanH.

Module QakE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qaw QkM QmB QhU Qas QY QT Qah QHG QGP QU QbX QbH Qav Qax Qap Qbg Qak QaE QI5 QQ QcZ QCx Qab Qai QJ Qhp Qc9 Qac Qkf QanT Qew QanH QL6 Qaa QN Qam Qar QG QkW Qaz QKn QLA Qad Qbk QbV Qxr Qdo.
Import Qcx.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init system_ext_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_cache_wrapper input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists wrapper end_ msg fence first,
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return ret),end_) /\state_frame fin=state_frame end_ /\
lower<=clock end_ /\has_word wrapper(strlit "m")msg /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache wrapper tx world item /\cache_placed wrapper world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
cache_prefix wrapper world item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(system_cache_ready input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(ready & last & Ready & Ext & Exit & Time & tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Place & Gap & Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready last ret returning_system_constructor_path Ext)
as(wrapper & end_ & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof(proj1 Layout)as Gr.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & BT & TF & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.

pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- exact(reached_byte_order _ _ _ _ From).
}

pose proof(frame_block_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp next Gr Fr)as G.
destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
pose proof(ordinary_mark_layout_older ready wrapper bs pl rows n bo arr tx log buf _ hp next Layout G Ptr Hn ltac:(lia) Dom Byte (fun a _ H=>Keep a H))as New.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Mr) constructor_keeps_cache_pointer From))as WsKeep.
assert(Cw:witness_storage_cache wrapper tx world item).
{ refine(witness_cache_word_frame ready wrapper tx tx world item Cached (N.le_refl _) Dom Byte WsKeep _).
intros;apply Keep;lia. }
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
pose proof Cached as(_ & (_ & Slot) & _ & Room & R).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Pl:cache_placed wrapper world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame ready wrapper world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)).
pose proof(cache_regions_fit ready tx world item Base Cached)as Fit.
exists wrapper,end_,msg,hp,first;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cw|split;[exact Pl|split;[exact Gap|split;[exact Active|]]]]].
split.
- intros b len Seg;split;[exact(proj1(Gap b len Seg))|].
pose proof(proj2(proj2(Fit b len(or_intror Seg))));unfold segment_apart;lia.
- intros kb Small;split.
+ exists next;refine(conj Hn(conj Aln(conj _ (conj Base _))));[lia|].
exact(cache_regions_frame wrapper wrapper tx next world item Cw ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
+ split.
* intros b len Jb;unfold segment_apart;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(proj1(Gap b len Seg));lia.
* split.
-- intros b len Jb;unfold segment_apart;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(reusable_segment_above_address ready tx item b len(fresh_instance_is_reusable _ _ _ R)Seg);lia.
-- exact(cache_separated_message wrapper bs pl rows n bo arr tx log buf msg hp first ak world item Active New P1 P2 GapF Base Cw).
Qed.
End QakE.

Module QW2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbN Qaw Qcx QkM QmB QhU QY QI5 Qdh Qam Qar Qad Qbk Qdo.
Open Scope N_scope.

Lemma message_block_projection {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder.
Proof.
intros(hp & old & fresh & warm & H & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh;split;[exact H|split;[exact Al|split;[exact Cap|split;[exact BT|split;[lia|]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|]]]].
split;[rewrite map_app in ND;exact(NoDup_app_remove_r _ _ ND)|].
split;[|intros b k O;exact(Bounds b k(or_introl O))].
split.
- intros x X;destruct(proj1 Group x (in_or_app _ _ _ (or_introl X)))as(R & Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
- intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
Qed.

Lemma prefix_table_heap_frame {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
table_heap_frame x y hp stop ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C [H Ptr Al Bounds Bs Ts D B Keep] Ws.
pose proof C as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
+ exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame x y hp stop ws item Ready (proj1 Bounds) Ws D B _).
intros base len a R W;apply Keep.
pose proof(cache_regions_fit x hp ws item Low Ready base len R);unfold contained_word in W;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds Bs Ts D B _).
intros a Cell;apply Keep;exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Lemma placed_cache_frame {F}(s t:state 64 F) hp stop tx bs ws item:
table_heap_frame s t hp stop ->w2n tx<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
witness_storage_cache s tx ws item ->cache_placed s ws bs ->w2n bs<=w2n tx ->
witness_storage_cache t tx ws item /\cache_placed t ws bs.
Proof.
intros [H Ptr Al Bounds Bs Ts D B Keep] Limit W Ready (lo & hi & Min & Forest) Low.
split.
- refine(witness_cache_word_frame s t tx tx ws item Ready (N.le_refl _) D B W _).
intros;apply Keep;lia.
- pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
destruct Ready as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t ws bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia.
Qed.
End QW2.

Module QaoD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qaw QkM QmB QhU Qas QY QT Qah QHG QGP QU QbX QbH Qav Qax Qap Qbg Qak QaE QI5 QQ QcZ QCx Qab QJ Qhp Qc9 Qac Qkf QanT Qew QanH QL6 Qaa QN Qam Qar QG QkW QKn QLA Qad Qbk QbV Qxr Qdo.
Import Qcx.
Import Qaz.
Import QaY.
Import Qai.
Import words.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdc.
Import Qac.
Import Qcb.
Import QaS.
Import Qbd.
Import QbN.
Import Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7.
Import QfF Qtb.
Import QvX QcZ.
Import option.
Import asm.
Import list.
Import alist.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import words.
Import panProps.
Import QG.
Import asm.
Import Qbp QU.
Import QcZ Qa0.
Import QQ.
Import Qbq.
Import QiX Qaz.
Import QaY.
Import Qai.
Import words.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdc.
Import Qac.
Import Qcb.
Import QaS.
Import Qbd.
Import QbN.
Import Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import Qwa.
Import QqR Qsq Qb7.
Import QfF Qtb.
Import asm.
Import QcZ.
Import Qhp QcB.
Import Qaz.
Import QaY.
Import Qai.
Import words.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdc.
Import Qac.
Import Qcb.
Import QaS.
Import Qbd.
Import QbN.
Import Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7.
Import QfF Qtb.
Import QvX QcZ.
Import QiX.
Import asm.
Import QbN QfF Qcb Qwa QqR.
Import QaY.
Import Qai.
Import words.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdc.
Import Qac.
Import Qaz.
Import Qcb.
Import QaS.
Import Qbd.
Import QbN.
Import Qb7.
Import QfF.
Import Qys QoA Qhy.
Import asm.
Import Qbx.
Import QlX.
Import alist.
Import Qys Qhy.
Import QFD.
Import QaO QLB QanU QakE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")outside_state_init system_ext_tail=true.
Proof. vm_compute;reflexivity. Qed.

Import QaD.

 
Theorem prefix_cache_wrapper input ctxt s0 k sys wrapper lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route wrapper ->lower<=clock wrapper ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists msg fence first,has_word wrapper(strlit "m")msg /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache wrapper tx world item /\cache_placed wrapper world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
cache_prefix wrapper world item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) /\
leaf_table_slot wrapper msg 152 first.
Proof.
intros D start At U P W Tw Cat Cache Lo.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(system_prefix_of_route sys wrapper(proj1 Ms)W)as(mid & ls & rt & ev & ef & Fresh & Ent & Call & Rmid & Ready & Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)ef))in *.
assert(Time:lower<=clock ef).
{ pose proof(path_clock_bound _ _ _ _(route_reaches _ _ _ _ _ Route))as K;change(clock wrapper<=clock ef)in K;lia. }
pose proof(path_clock_bound _ _ _ _ W)as Tsys.
destruct(system_cache_ext input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef
D At U P ltac:(lia) Time Cat Cache Lo Fresh Ent Call Rmid)
as(tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Place & Gap & Layout).
fold ready in Cached,Place,Layout.
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof(proj1 Layout)as Gr.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & BT & TF & _).
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M (declaration_base _ _ _ D) (reached_trans _ _ _ _ _ _ At W) Hn)as Aln.

destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D (reached_trans _ _ _ _ _ _ At W) U P ltac:(lia) Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- exact(reached_byte_order _ _ _ _ From).
}

pose proof(frame_block_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp next Gr Fr)as G.
destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
pose proof(ordinary_mark_layout_older ready wrapper bs pl rows n bo arr tx log buf _ hp next Layout G Ptr Hn ltac:(lia) Dom Byte (fun a _ H=>Keep a H))as New.
pose proof(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _
(proj1 Mr) constructor_keeps_cache_pointer From))as WsKeep.
assert(Cw:witness_storage_cache wrapper tx world item).
{ refine(witness_cache_word_frame ready wrapper tx tx world item Cached (N.le_refl _) Dom Byte WsKeep _).
intros;apply Keep;lia. }
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
pose proof Cached as(_ & (_ & Slot) & _ & Room & R).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Pl:cache_placed wrapper world bs).
{ exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame ready wrapper world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)).
pose proof(cache_regions_fit ready tx world item Base Cached)as Fit.
exists msg,hp,first;split;[exact Name|].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cw|split;[exact Pl|split;[exact Gap|split;[exact Active|]]]]].
split.
- intros b len Seg;split;[exact(proj1(Gap b len Seg))|].
pose proof(proj2(proj2(Fit b len(or_intror Seg))));unfold segment_apart;lia.
- split;[|exact P1].
intros kb Small;split.
+ exists next;refine(conj Hn(conj Aln(conj _ (conj Base _))));[lia|].
exact(cache_regions_frame wrapper wrapper tx next world item Cw ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
+ split.
* intros b len Jb;unfold segment_apart;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(proj1(Gap b len Seg));lia.
* split.
-- intros b len Jb;unfold segment_apart;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(reusable_segment_above_address ready tx item b len(fresh_instance_is_reusable _ _ _ R)Seg);lia.
-- exact(cache_separated_message wrapper bs pl rows n bo arr tx log buf msg hp first ak world item Active New P1 P2 GapF Base Cw).
Qed.
End QaoD.

Module Q4B.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qaw QkF QkM Qco QaH QaQ Qtd Qad QbV.
Open Scope N_scope.

 
Lemma message_recover_ownership {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first owns ->
message_tables_owning s bs tx msg fence first owns.
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
(hp & old & fresh & warm & Ptr & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->reusable_instance_ready s hp r).
{ intros r I;exact(fresh_instance_is_reusable s hp r (proj1(proj1 Group r I))). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)
by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(reusable_rows_unique s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(reusable_rows_unique s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(reusable_rows_unique s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst os fs ws.
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _ (conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;exact(conj(proj1(proj1 Group r I))(proj2(proj1 G r I))).
Qed.

Lemma message_cache_ownership {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first world item kb:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix s world item kb bs pl rows n bo arr tx log builder msg fence first ->
message_tables_owning s bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log builder fence first).
Proof.
intros Active Prefix.
exact(message_recover_ownership s bs pl rows n bo arr tx log builder msg fence first _ Active
(cache_owns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix)).
Qed.
End Q4B.

Module QapS.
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
Import QmB QhU QY Qah Qca QR1 QaDI Qayz QZ Qaq QI5 QQ Qai Qfa Qaf QJ Qco Qaa QN Qar QG QkW Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma cache_heap_words {F}(s t:state 64 F) tx bs world item:
witness_storage_cache s tx world item ->cache_placed s world bs ->w2n bs<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
witness_storage_cache t tx world item /\cache_placed t world bs.
Proof.
intros C (lo & hi & Min & Forest) Low D B W Keep.
split;[exact(witness_cache_word_frame s t tx tx world item C (N.le_refl _) D B W Keep)|].
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
destruct C as(_ & (_ & Slot) & _ & Room & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame s t world bs lo hi (table_address item) Forest Eq Room).
intros;apply Keep;lia.
Qed.

Lemma after_delegation_cache {F}(start en s t:state 64 F)lower child bs tx msg fence first (owns:word 64->N->Prop) rv world item:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start dispatch_body en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->
gas_cell en child 112=panSem.Word msg ->reached dispatch_body en after_delegation_test s ->
owns fence(w2n first-w2n fence) ->message_tables_owning s bs tx msg fence first owns ->
witness_storage_cache s tx world item ->cache_placed s world bs ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
message_tables_owning t bs tx msg fence first owns /\witness_storage_cache t tx world item /\cache_placed t world bs.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G C Place Run Time.
split;[exact(finished_dispatch_tables start en s t lower child bs tx msg fence first owns rv M B U P Root Ev Cells Fr Link At Reg G Run Time)|].
destruct G as(h & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine(cache_heap_words s t tx bs world item C Place ltac:(lia) D Byte _ _).
- exact(run_keeps_key _ _ (proj1 decoder_keeps_ws) (after_delegation_test,s)
(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root At)) ltac:(vm_compute;reflexivity) _ t Run).
- intros a _ End;change(w2n h<=scratchStart)in Max.
refine(final_dispatch_heap_word start en s t lower child msg rv a M B U P Root Ev Cells Fr Link At ltac:(lia) _ _ Run Time);
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QapS.

Module QcEO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qaw Qas Qyu QW2 Qco Qar Qad QbV.
Open Scope N_scope.

 
Lemma message_mark_reservation {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first (owns:word 64->N->Prop):
(forall b k,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b k ->owns b k) ->
message_tables_owning s bs tx msg fence first owns ->
ordinary_mark_layout bs pl rows n bo arr tx log buf owns s.
Proof.
intros Incl (hp & old & fresh & warm & Ptr & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds).
set(regular:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(Group:instance_group s hp regular ((old++fresh)++warm)).
{ split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R & Clear).
split;[exact R|intros b k c len J;exact(Clear b k c len(Incl _ _ J))]. }
split.
- apply(message_block_projection s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj Group(conj ND _))))))))))))))).
intros b len O;exact(Bounds b len(Incl _ _ O)).
- split.
+ intros h H b len O;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;exact(Bounds b len O).
+ intros h os fs H O F' Other r I b k c len X.
assert(Sub:instance_group s hp regular (old++fresh)).
{ split.
- intros x J;apply(proj1 Group);apply in_or_app;now left.
- intros x y X0 Y;apply(proj2 Group);apply in_or_app;now left. }
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs regular _ Bl Tr Sub O F' Other)as(<- & <-).
exact(proj2(proj1 G r(in_or_app _ _ _ (or_introl I)))b k c len X).
Qed.
End QcEO.

Module QbTa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbI QkF QhU Qas QT QU QJs QOq Qap Qa6 Qai Qfa QJ QaY Qc9 Qaw Qcx QaYa QcEO Qcp2 Qco Qaa QN Qam Qar QG Qaz Qbe Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_reserved_cache input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
(forall b len,cache_regions world item b len ->owns b len) ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->
reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning ex bs tx msg fence first owns ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo & EndTx).
destruct(dispatch_ext_code_words input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns
Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post & Keep).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Hit.
pose proof(reached_return_time _ _ _ _ Hit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(message_mark_reservation ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(reserved_address_cache input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl
D At Hit U P ltac:(lia) Bs Lo EndTx Work Cached Placed Gap Layout Key (or_intror(conj Room Q)) Run)as(_ & Ready).
exact(conj Post(conj Keep Ready)).
Qed.

Theorem dispatch_recipient_cache input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->
reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning ex bs tx msg fence first owns ->
has_word ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo & EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A.
destruct(preblock_query_covered bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia) a A)as(b & len & R & C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(dispatch_reserved_cache input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns
D (fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O) At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia) Q Run).
Qed.
End QbTa.

Module Qcfk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import QkF QhU Qas QT QU QOF QahV Qbn Qap Qak QQ Qa6 Qab Qai Qfa Qakp QJ Qc9 Qac QbTa Qco Qaa QN Qar QG QuU Qaz Qdo.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Theorem delegated_code_cache input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
let builder:=BuilderKeyBuffer buf in
let base:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
let owns:=add_interval base key stop in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start world ->witness_storage_cache warmed tx world item ->cache_placed warmed world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\
message_tables_owning post bs tx msg fence first owns /\witness_storage_cache post tx world item /\cache_placed post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(dispatch_reserved_cache input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns
D (fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O)) Sys Active (reached_trans _ _ _ _ _ _ At Entry) U P Time Bs Order Floor Work Cache Place Away G eq_refl
ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as(End & _ & Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End Qcfk.

Module Qcfl.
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
Import QkF QhU QxF Qas QY QT Qah Qca QiQ QU QJs Qpy Quc Qcm QZp Qap QZ Qaq Qak QaD QQ Qa6 Qab Qai Qh7 Qfa Qaf QJ Qc9 Qac QbTa Qco QFa Qaa QN Qam QhK Qar QG Qaz QlX QGO Qdo.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent guest_table.

Theorem dispatch_guard_cache input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->
message_warm_handle en child msg ->system_recipient_inputs en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start world ->witness_storage_cache en tx world item ->cache_placed en world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning en bs tx msg fence first owns ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
exists gate z,reached dispatch_body en delegation_guard_tail gate /\
evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),z) /\state_frame ended=state_frame z /\
message_warm_handle gate child msg /\message_tables_owning gate bs tx msg fence first owns /\
witness_storage_cache gate tx world item /\cache_placed gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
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
assert(Prefix:state_frame ex=state_frame en)by now rewrite Frame,Eq.
assert(Gx:message_tables_owning ex bs tx msg fence first owns)
by(change(message_tables_owning(state_frame ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:witness_storage_cache ex tx world item)
by(change(witness_storage_cache(state_frame ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:cache_placed ex world bs)by(change(cache_placed(state_frame ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
destruct(dispatch_recipient_cache input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val
D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia) ltac:(lia) Call)
as(Ge & Word & Ce & Pe).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
destruct(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)
as(gate & z & Gate & _ & Gp & R & Z).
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
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:state_frame gate=state_frame ef)by now rewrite Gp,FramePost.
change(message_tables_owning(state_frame gate)bs tx msg fence first owns /\
witness_storage_cache(state_frame gate)tx world item /\cache_placed(state_frame gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End Qcfl.

Module Qdya.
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
Import QbI QY QU QOF Qpl QauC QZ Qaq QaD QQ QaNl QJ Qac Qco QN Qam QbLF.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

 
Theorem finished_warming_owned {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 tab ->gas_cell copied msg 152=Word tab ->message_tables_owning copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
pose proof G as(h & _ & _ & _ & _ & _ & Hi & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ranges).
change(w2n h<=scratchStart)in Hi.
set(P:=fun s:state 64 F=>forall b len a,owns b len ->contained_word b len a ->memory s a=memory copied a).
assert(FeeKeep:forall (u v:state 64 F) fee, mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->
evaluate(fee_for fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_ & _ & Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by
(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(finished_warming_tables_observer copied last child tab key bs tx msg fence first owns P P
M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _ (fun _ H=>H) Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_ & _ & Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
destruct(warm_message_words u v child tab key bs tx msg fence first owns Mu Ku Eu Su Vu Gu Bs Tx Reg Fit Query Heat)
as(_ & _ & Keep).
rewrite(Keep a);[exact(Before b len a Seen Cell)|left;exists b,len;exact(conj Seen Cell)].
Qed.
End Qdya.

Module QcEP.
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
Import QkF Qcx QmB QhU Qas QY Qah QiQ QU QapW QOF QahV Qpl Qbn Qaq Qbg QaD QQ Qab Qbz Qbd QJ Qac Qdya Qco QFa Qaa QN Qam Qar QkW Qad Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma warm_delegation_cache {F}(gate copied last:state 64 F) child bs pl rows n bo arr tx log buf msg fence first world item key stop:
let base:=cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base key stop in
mapped gate -> frame_record child -> message_tables_owning gate bs tx msg fence first base ->
message_warm_handle gate child msg -> witness_storage_cache gate tx world item ->cache_placed gate world bs ->
reached delegation_guard_tail gate dispatch_copy_rest copied ->has_word copied(strlit "daddr")key ->
aligned 3 key ->w2n key+24<=w2n stop ->delegation_copy_observation gate copied key stop ->
message_tables_owning copied bs tx msg fence first owns ->evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
witness_storage_cache warmed tx world item /\cache_placed warmed world bs.
Proof.
intros base owns Mg Fr Group Handle Cache Place Where Key Al Gap Copy Gc Rest.
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)
as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)
by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(finished_warming_owned copied last child tab key bs tx msg fence first owns
Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;left;auto) ltac:(left;left;left;right;auto)
(or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & WarmKeep).
exists warmed,fin;split;[exact Warm|split;[exact Tail|split;[exact Eq|split;[exact Kw|split;[exact Gw|]]]]].
pose proof(reached_trans _ _ _ _ _ _ Where Warm)as Site.
destruct Copy as(Hp & _ & Keep).
destruct Group as(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Both:forall b len a,base b len ->contained_word b len a ->memory warmed a=memory gate a).
{ intros b len a R C;rewrite(WarmKeep b len a(or_introl R)C).
apply Keep;left;pose proof(proj2(proj2(Fit b len R)));unfold contained_word in C;lia. }
split.
- refine(cache_regions_frame gate warmed tx tx world item Cache (N.le_refl _) _
(eq_trans(proj2(path_mapped _ _ _ _ Mg Site))(eq_sym(proj2 Mg))) (reached_byte_order _ _ _ _ Site) _).
+ exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) delegation_guard_tail gate _ warmed (proj1 Mg) ltac:(vm_compute;reflexivity) Site)).
+ intros b len a R C;exact(Both b len a(or_intror R)C).
- destruct Cache as(_ & (_ & SlotW) & _ & Room & _).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(t & _ & _ & _ & _ & E & End & _).
unfold gas_cell in SlotW;rewrite E in SlotW;injection SlotW as ->.
exists lo,hi;split;[exact Min|].
apply(cache_bounded_frame gate warmed world bs lo hi (table_address item) Forest E Room).
pose proof(proj1(Fit world 40(or_intror(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Both _ _ a Prefix).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcEP.

Module QarW.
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
Import QkF QhU QxF Qas QT Qah Qca QiQ Qaqt Qav Qbn QarA Qap QZ Qaq Qak QaD QQ Qa6 Qab Qai Qh7 Qfa QXO Qaf Qakp QJ QaY Qc9 Qac QapS Qcfk Qcfl QcEP Qco Qaa QN QhK Qar QG QkW Qaz Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem dispatch_return_cache input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->
message_warm_handle en child msg ->system_recipient_inputs en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start world ->witness_storage_cache en tx world item ->cache_placed en world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning en bs tx msg fence first owns ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
message_tables_owning ended bs tx msg fence first owns /\witness_storage_cache ended tx world item /\cache_placed ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(dispatch_guard_cache input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)
as(gate & end_ & At & Ret & Exit & Hw & G & C & Pl).
change(message_tables_owning(state_frame ended)bs tx msg fence first base /\
witness_storage_cache(state_frame ended)tx world item /\cache_placed(state_frame ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab & Ev & _).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Visit At))as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(finished_delegated_buffer gate end_ false rv bs tx msg fence first base Mg G Ret)
as[(_ & Next & End)|(arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Next & End)].
- exact(after_delegation_cache start en gate end_ lower child bs tx msg fence first base rv world item
M (declaration_base _ _ _ D) U P Root Ev Cells Fr Field (reached_trans _ _ _ _ _ _ At Next) Reg G C Pl End Tm).
- destruct(warm_delegation_cache gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop
Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Cw & Pw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_code_cache input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gp & Cp & Pp).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
set(owns:=add_interval base key stop).
pose proof(delegated_result_tables en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post (or_introl Reg) Gp Done)as Gz.
pose proof Gp as(h & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a (memory post a) Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite frame_slot_offset in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite frame_slot_offset in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (delegated_result_tail,post)
(path_code _ _ (proj1 Me) _ _ Post) ltac:(vm_compute;reflexivity) _ z Done)as Ws.
destruct(cache_heap_words post z tx bs world item Cp Pp ltac:(lia) Dom Byte Ws Keep)as(Cz & Pz).
assert(E:state_frame arm=state_frame z)by now rewrite Frame,Eq,Back.
refine(after_delegation_cache start en arm end_ lower child bs tx msg fence first base rv world item
M (declaration_base _ _ _ D) U P Root Ev Cells Fr Field (reached_trans _ _ _ _ _ _ At Next) Reg _ _ _ End Tm).
+ change(message_tables_owning(state_frame arm)bs tx msg fence first base);rewrite E.
exact(narrow_message_tables z bs tx msg fence first owns base (fun b l O=>or_introl O) Gz).
+ change(witness_storage_cache(state_frame arm)tx world item);now rewrite E.
+ change(cache_placed(state_frame arm)world bs);now rewrite E.
Qed.
End QarW.

Module QasC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qaw QkF QkM QhU QxF QY QiQ Qsd Qbg QAE QaD QQ QaR Qd2 Qet Qk0 Qab Qbz Qh7 Qfa QJ Qac Qag QW2 Q4B Qco QeO Qaa QN Qad Qbk Qdo.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem opened_dispatch_owning_cache {F}(s t:state 64 F) child msg te bs pl rows n bo arr tx log builder fence first ws item kb:
mapped s ->opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->
empty_message s msg te ->system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
witness_storage_cache s tx ws item ->cache_placed s ws bs ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended finish rv,
reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised rv,ended) /\
(journal_child_exit raised s finish t (ValWord child) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\
state_frame finish=state_frame ended /\
witness_storage_cache dispatch tx ws item /\cache_placed dispatch ws bs /\
cache_prefix dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first /\
message_tables_owning dispatch bs tx msg fence first
(cache_ownership ws item bs pl rows n bo arr tx log builder fence first) /\
active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\
leaf_table_slot dispatch child 112 msg /\
exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\
memory_globals dispatch=memory_globals s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Place Prefix Run.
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
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold heap_ptr_at;rewrite G;exact Ptr.
- intros;now rewrite Data. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia) Ws Cache Place ltac:(lia))as(Ready & Pl).
pose proof(prefix_table_heap_frame s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix Fr Ws)as Next.
pose proof(frame_message_tables s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(message_cache_ownership dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact Pl|split;[exact Next|split;[exact Own|split;[exact Act|]]]]].
split;[unfold system_recipient_inputs,gas_cell in *;now rewrite Data|split].
- unfold message_warm_handle,gas_cell in *;now rewrite G,Data.
- split;[now rewrite G|].
split.
+ change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+ exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold memory_globals;now rewrite Data,G.
Qed.
End QasC.

Module Qasi.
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
Import Parameters.
Import Qaw QkF QkM QhU QxF Qas QY QT Qca QiQ Qav Qap QZ Qbg Qak QAE QQ QaR Qa6 Qet QtW Qk0 Qab Qai Qbz QJ Qc9 Qac QapS Q4B QarW QasC Qco QeO Qaa QN QhK Qar QG Qaz Qdo.
Open Scope N_scope.
Local Opaque evaluate guestAst. Local Transparent guest_table.

Theorem prepared_system_cache input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s tx ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,journal_child_exit true s finish t (ValWord child)) \/
exists post,reached process_child_tail s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
message_tables_owning post bs tx msg fence first owns /\witness_storage_cache post tx ws item /\cache_placed post ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
assert(M:mapped start).
{ split;[change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(declaration_domain guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->
message_tables_owning finish bs tx msg fence first owns ->
witness_storage_cache finish tx ws item ->cache_placed finish ws bs ->
journal_child_exit false s finish t (ValWord child) ->
exists post,reached process_child_tail s prepared post /\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
message_tables_owning post bs tx msg fence first owns /\witness_storage_cache post tx ws item /\cache_placed post ws bs).
{ intros finish Domain Byte G C Pl (post & At & Eq & Ret).
exists post;split;[exact At|split;[exact Ret|]].
assert(Dom:memaddrs post=memaddrs finish)by(now rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms)).
assert(B:be post=be finish)by(now rewrite(reached_byte_order _ _ _ _ At),Byte).
split;[exact(owned_message_same_data finish post bs pl rows n bo arr tx log builder msg fence first owns
(fun _ _ O=>or_introl O) G Eq Dom B)|].
destruct G as(h & _ & _ & _ & _ & _ & _ & BT & _).
refine(cache_heap_words finish post tx bs ws item C Pl ltac:(lia) Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(opened_dispatch_owning_cache s t child msg te bs pl rows n bo arr tx log builder fence first ws item kb
Ms Layout Link Empty Input Warm Group Cache Place Prefix0 Run)as[Skip|(raised & dispatch & ended & finish & rv & Path & Eval & (Exit & Outcome) &
Data & Cached & Pl & _ & Own & Active & Args & Handle & Ev & Slot & depth & Prep & ToDepth & Prefix & At & DispatchData)].
- right;exact(Ready s eq_refl eq_refl (message_cache_ownership s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)
Cache Place Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Record);
[lia|reflexivity|lia|reflexivity]. }
assert(U:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Root Prep)
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) Layout ToDepth Prefix At).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
destruct(dispatch_return_cache input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr tx log buf msg fence first ws item
D Sys Site Prior Saved Time Cells Record Slot Handle Args Bs Work Cached Pl Away Own Order Floor Ord Eval)as(G & C & Q).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
refine(Ready finish _ _ _ _ _ Exit).
+ change(memaddrs(state_frame finish)=memaddrs s);rewrite Data;change(memaddrs ended=memaddrs s).
now rewrite Dom,(proj2 Md),(proj2 Ms).
+ change(be(state_frame finish)=be s);rewrite Data;change(be ended=be s).
now rewrite Byte,(reached_byte_order _ _ _ _ Path).
+ change(message_tables_owning(state_frame finish)bs tx msg fence first owns);now rewrite Data.
+ change(witness_storage_cache(state_frame finish)tx ws item);now rewrite Data.
+ change(cache_placed(state_frame finish)ws bs);now rewrite Data.
Qed.
End Qasi.

Module Qasj.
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
Import Parameters.
Import Qaw QkF QkM QhU Qb6 QxF Qas Qjr QY QT QiQ Qap QZ Qbg QAE QaL QaR Qvi Qa6 QuC QRZ Qet Qk0 Qai QgK Qaf QJ Qc9 Qac QapS Qasi Qco Qcn QeO QgT Qaa QN Qar QSI QG Qaz Qad Qbs Qae Qdo.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem launch_system_cache input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
lower<=clock t ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s tx ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,journal_child_exit true s finish t (ValWord child)) \/
exists u fin,reached process_child_tail s process_launch_tail u /\
evaluate(process_launch_tail,u)=(Some(panSem.Return(ValWord child)),fin) /\state_frame t=state_frame fin /\
message_tables_owning u bs tx msg fence first owns /\witness_storage_cache u tx ws item /\cache_placed u ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
destruct(prepared_system_cache input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb
D Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Bs Work Cache Place Away Prefix0 Run)
as[Fail|(post & Ready & Done & Tables & Cached & Pl)].
- now left.
- right.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u & fin & Path & Launch & _ & End).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ End)as(z & Back & Final);rewrite Done in Back;injection Back as <-.
exists u,fin;split;[exact Launch|split;[exact End|split;[exact Final|]]].
assert(U:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Visit Ready))as Site.
pose proof(evaluate_clock _ _ _ _ Done)as Credit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_preparation_origin start post C Site)
as(x & en & op & z & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Prep).
assert(At:reached QG.entry_call start preparation en)
by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(preparation_record_bounds input ctxt s0 k lower en D U P At ltac:(lia))
as(rec & Cur & Bottom & Room).
pose proof(normal_preparation_keys en post (path_code _ _ C _ _ At) Prep (strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(last & Snap & Data).
destruct(snapshot_effect post last rec (path_code _ _ C _ _ Site) Key Snap)as(G & Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals post)by congruence.
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Words:forall a,w2n a+8<=w2n hp ->memory u a=memory post a).
{ intros a Bound;rewrite <-Mt;apply Keep;intro Eq;subst a.
rewrite frame_slot_offset in Bound by lia;change(w2n heap_limit)with scratchStart in Hi;lia. }
pose proof(path_visits _ _ _ _ _ Path _ _ (reached_root prepared post))as PathU.
pose proof(reached_domain _ _ _ _ PathU)as Dom.
pose proof(Qbg.reached_byte_order _ _ _ _ PathU)as Byte.
split.
+ refine(owned_message_tables_frame post u bs tx msg fence first owns hp hp Tables Hp _ Al (conj(N.le_refl _)Hi) _ _ Dom Byte Words).
* unfold heap_ptr_at;now rewrite Gl.
* now rewrite Gl.
* now rewrite Gl.
+ refine(cache_heap_words post u tx bs ws item Cached Pl ltac:(lia) Dom Byte _ _).
* now rewrite Gl.
* intros;apply Words;lia.
Qed.
End Qasj.

Module Qdyb.
Import Qas.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import Qco.
Import QFh QyR Qe4 Qfk Q4I QhK Qfa Qam.
Import QvZ Qbd.
Import QJs.

 
Theorem dispatch_block_lookup_words_with_older_local input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l) target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch block_lookup_tail st ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
message_tables_owning st bs tx msg fence first owns ->w2n sponge_frontier<=w2n bs ->
has_word st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
message_tables_owning last bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory last a=memory st a) /\
(forall a,older_witness_word start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv LocalSite (proj1 Ms) Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- split;[|split;intros a _;change(memory(state_frame last)a=memory st a);now rewrite Eq].
change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:message_tables_owning en bs tx msg fence first owns)by(change(message_tables_owning(state_frame en) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
destruct(owned_mark_message_block_read_words en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin & Kept).
assert(Gw:message_tables_owning before bs tx msg fence first owns)by(change(message_tables_owning(state_frame before) bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(reached_return_time _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(owned_message_witness_return input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(message_tables_owning(state_frame last) bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,framed_table_word owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(state_frame last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(state_frame before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(state_frame en)a=memory st a);now rewrite Entry. }
split.
+ intros a Obs;apply Chain.
* exact(proj1(message_external_region en bs tx msg fence first owns a MarkG
(Cover _ _ (or_intror(conj eq_refl eq_refl))) (forget_recipient_order _ _ _ Obs))).
* exact(dispatch_witness_table_word input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a
D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+ intros a Older;apply Chain.
* left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
-- unfold contained_word;change(w2n(n2w 88:word 64))with 88.
pose proof(older_witness_word_min _ _ _ Older);pose proof(proj1(proj2 Older));lia.
* pose proof Gw as(hp & old & fresh & warm & Hp & _ & Max & BsFit & TxFit & Fence & Message & Header & _).
exact(returning_witness_keeps_older_word input ctxt s0 k sys before done_ lower hp bs a rv
D Sys SysW U P Hp Max ltac:(lia) Older Read ltac:(lia)).
Qed.
End Qdyb.

Module QcEQ.
Import Qas.
Import QyR QGJ Qaw.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import Qiq Qe6 Qan Qcv QcC Qc2 Qcf Qe4 Qfk Qcc Qb7 Qic.
Import alignment.
Import QfF.
Import Qys QoA Qhy.
Import QN0 QFh QuC Qa6 QGz Qsq Qwa Qcb Qtb Qfy.
Import Qbx.
Import Qco.
Import QJs QyR QVQ QT0 Qfa.
Import QvZ Qbd QvX Q80.
Import QOq Qdyb.

 
Theorem dispatch_ext_code_words_with_older_local input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
(forall a,older_witness_word start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Gm:message_tables_owning mark bs tx msg fence first owns)by(change(message_tables_owning(state_frame mark) bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(owned_mark_message_transaction_words mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm (or_introl eq_refl) Addr Fit Query Mark)as(Ga & Wa).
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
assert(Rpair:message_tables_owning result bs tx msg fence first owns /\forall a,protected a ->memory result a=memory after a).
{ destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & A & Fm & W & Where & Read & Final)].
- split;[|intros a _;change(memory(state_frame result)a=memory after a);now rewrite Hit].
change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:message_tables_owning m bs tx msg fence first owns)by(change(message_tables_owning(state_frame m) bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
destruct(owned_mark_message_transaction_words m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2 (or_introl eq_refl) A Fit Query W)as(G3 & Wz).
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ W)as(pc & l & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact A).
destruct(dispatch_block_lookup_words_with_older_local input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active (reached_trans _ _ _ _ _ _ LocalSite Where) U P G3 Floor K3 Fit Query Read Time)as(End & Wb & Earlier).
split;[change(message_tables_owning(state_frame result) bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(state_frame result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(state_frame m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr & Wr).
pose proof Gr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & MsgBase & MsgTop & FirstBound & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof G as(h & o & f & warm0 & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qdc.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Gl:message_tables_owning lookup bs tx msg fence first owns).
{ apply(owned_message_tables_frame result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(owned_message_code_return_words lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv (path_mapped _ _ _ _ M Root) Gl Buf (proj1 Order)(proj2 Order) Code)as(End & Wc).
pose proof(proj2(active_code_return_with_older_words lookup codefin bs pl rows n bo arr tx log builder cv
(path_mapped _ _ _ _ M Root) (message_group_block_rows lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)
Buf (proj1 Order)(proj2 Order) Code))as CodeOlder.
split;[change(message_tables_owning(state_frame ef) bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->
memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(state_frame ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(state_frame mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(forget_recipient_order _ _ _ O))|].
destruct O as[(_ & Limit)|(High & _)];[apply Old;lia|].
exact(matched_account_return_mark input ctxt s0 k (function_body guestFn_ext_code_of) ex result lookup a
D (reached_trans _ _ _ _ _ _ Sys Site) Matched High).
- intros a Earlier;apply Chain;[now right| |].
+ exact(CodeOlder a (older_witness_word_min _ _ _ Earlier) (proj1(proj2 Earlier))).
+ apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.

Theorem dispatch_ext_code_words_local input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first (owns:word 64->N->Prop)(Cover:forall b l,message_table_regions bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
message_tables_owning ex bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
message_tables_owning ef bs tx msg fence first owns /\forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(dispatch_ext_code_words_with_older_local input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover
D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final & Keep & _).
exact(conj Final Keep).
Qed.
End QcEQ.

Module QcZ2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbI QkF QhU Qas QT QU QJs QOq Qap Qa6 Qai Qfa QJ QaY Qc9 Qaw Qcx QaYa QcEO Qcp2 Qco Qaa QN Qam Qar QG Qaz Qbe Qdo.
Import QbTa QcEQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


 
Theorem dispatch_reserved_cache_local input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
(forall b len,cache_regions world item b len ->owns b len) ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->
reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning ex bs tx msg fence first owns ->
has_word ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo & EndTx).
destruct(dispatch_ext_code_words_local input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns
Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post & Keep).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Hit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(message_mark_reservation ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(reserved_address_cache input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl
D At Hit U P ltac:(lia) Bs Lo EndTx Work Cached Placed Gap Layout Key (or_intror(conj Room Q)) Run)as(_ & Ready).
exact(conj Post(conj Keep Ready)).
Qed.

Theorem dispatch_recipient_cache_local input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->
reached dispatch_body dispatch (function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
witness_cache_after_workspaces start world ->witness_storage_cache ex tx world item ->cache_placed ex world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning ex bs tx msg fence first owns ->
has_word ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
message_tables_owning ef bs tx msg fence first owns /\
(forall a,dispatch_recipient_word dispatch msg a ->memory ef a=memory ex a) /\
witness_storage_cache ef tx world item /\cache_placed ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo & EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,query_words target 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A.
destruct(preblock_query_covered bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia) a A)as(b & len & R & C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(dispatch_reserved_cache_local input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns
D (fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O) At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia) Q Run).
Qed.
End QcZ2.

Module Qdyc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import QkF QhU Qas QT QU QOF QahV Qbn Qap Qak QQ Qa6 Qab Qai Qfa Qakp QJ Qc9 Qac QbTa Qco Qaa QN Qar QG QuU Qaz Qdo.
Import Qcfk QcZ2.
Open Scope N_scope.
Local Opaque evaluate guestAst.


 
Theorem delegated_code_cache_local input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
let builder:=BuilderKeyBuffer buf in
let base:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
let owns:=add_interval base key stop in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start world ->witness_storage_cache warmed tx world item ->cache_placed warmed world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning warmed bs tx msg fence first owns ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\
message_tables_owning post bs tx msg fence first owns /\witness_storage_cache post tx world item /\cache_placed post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(dispatch_reserved_cache_local input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns
D (fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O)) Sys Active (reached_trans _ _ _ _ _ _ At Entry) U P Time Bs Order Floor Work Cache Place Away G eq_refl
ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Call)as(End & _ & Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End Qdyc.

Module Qdyd.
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
Import QkF QhU QxF Qas QY QT Qah Qca QiQ QU QJs Qpy Quc Qcm QZp Qap QZ Qaq Qak QaD QQ Qa6 Qab Qai Qh7 Qfa Qaf QJ Qc9 Qac QbTa Qco QFa Qaa QN Qam QhK Qar QG Qaz QlX QGO Qdo.
Import Qcfl QcZ2.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent guest_table.


 
Theorem dispatch_guard_cache_local input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,en))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->
message_warm_handle en child msg ->system_recipient_inputs en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start world ->witness_storage_cache en tx world item ->cache_placed en world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning en bs tx msg fence first owns ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
exists gate z,reached dispatch_body en delegation_guard_tail gate /\
evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),z) /\state_frame ended=state_frame z /\
message_warm_handle gate child msg /\message_tables_owning gate bs tx msg fence first owns /\
witness_storage_cache gate tx world item /\cache_placed gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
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
assert(Prefix:state_frame ex=state_frame en)by now rewrite Frame,Eq.
assert(Gx:message_tables_owning ex bs tx msg fence first owns)
by(change(message_tables_owning(state_frame ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:witness_storage_cache ex tx world item)
by(change(witness_storage_cache(state_frame ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:cache_placed ex world bs)by(change(cache_placed(state_frame ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
destruct(dispatch_recipient_cache_local input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val
D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia) ltac:(lia) Call)
as(Ge & Word & Ce & Pe).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
destruct(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail)
as(gate & z & Gate & _ & Gp & R & Z).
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
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:state_frame gate=state_frame ef)by now rewrite Gp,FramePost.
change(message_tables_owning(state_frame gate)bs tx msg fence first owns /\
witness_storage_cache(state_frame gate)tx world item /\cache_placed(state_frame gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End Qdyd.

Module Qatf.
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
Import QkF QhU QxF Qas QT Qah Qca QiQ Qaqt Qav Qbn QarA Qap QZ Qaq Qak QaD QQ Qa6 Qab Qai Qh7 Qfa QXO Qaf Qakp QJ QaY Qc9 Qac QapS Qcfk Qcfl QcEP Qco Qaa QN QhK Qar QG QkW Qaz Qdo.
Import QarW Qdyc Qdyd.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


 
Theorem dispatch_return_cache_local input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,en))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->
message_warm_handle en child msg ->system_recipient_inputs en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start world ->witness_storage_cache en tx world item ->cache_placed en world bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
message_tables_owning en bs tx msg fence first owns ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
dispatch_order en(child+n2w 168)%w ->
evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
message_tables_owning ended bs tx msg fence first owns /\witness_storage_cache ended tx world item /\cache_placed ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(dispatch_guard_cache_local input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)
as(gate & end_ & At & Ret & Exit & Hw & G & C & Pl).
change(message_tables_owning(state_frame ended)bs tx msg fence first base /\
witness_storage_cache(state_frame ended)tx world item /\cache_placed(state_frame ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab & Ev & _).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(reached_return_time _ _ _ _ At)as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(finished_delegated_buffer gate end_ false rv bs tx msg fence first base Mg G Ret)
as[(_ & Next & End)|(arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Next & End)].
- exact(after_delegation_cache start en gate end_ lower child bs tx msg fence first base rv world item
M (declaration_base _ _ _ D) U P Root Ev Cells Fr Field (reached_trans _ _ _ _ _ _ At Next) Reg G C Pl End Tm).
- destruct(warm_delegation_cache gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop
Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Cw & Pw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_code_cache_local input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gp & Cp & Pp).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
set(owns:=add_interval base key stop).
pose proof(delegated_result_tables en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post (or_introl Reg) Gp Done)as Gz.
pose proof Gp as(h & _ & _ & _ & _ & _ & Max & BT & TF & FM & MF & FH & _).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom & _ & Byte & _).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a (memory post a) Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite frame_slot_offset in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite frame_slot_offset in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(run_keeps_key _ _ (proj1 decoder_keeps_ws) (delegated_result_tail,post)
(path_code _ _ (proj1 Me) _ _ Post) ltac:(vm_compute;reflexivity) _ z Done)as Ws.
destruct(cache_heap_words post z tx bs world item Cp Pp ltac:(lia) Dom Byte Ws Keep)as(Cz & Pz).
assert(E:state_frame arm=state_frame z)by now rewrite Frame,Eq,Back.
refine(after_delegation_cache start en arm end_ lower child bs tx msg fence first base rv world item
M (declaration_base _ _ _ D) U P Root Ev Cells Fr Field (reached_trans _ _ _ _ _ _ At Next) Reg _ _ _ End Tm).
+ change(message_tables_owning(state_frame arm)bs tx msg fence first base);rewrite E.
exact(narrow_message_tables z bs tx msg fence first owns base (fun b l O=>or_introl O) Gz).
+ change(witness_storage_cache(state_frame arm)tx world item);now rewrite E.
+ change(cache_placed(state_frame arm)world bs);now rewrite E.
Qed.
End Qatf.

Module Qas1.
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
Import Qaw QkF QhU QT QZ QbM QaK Qak Qmn QbS QVs QQ QaR QuC Qab Qai QasA QfA QXO QJ Qac QapS Qco Qapx Qcn Qaa QN QG Qjt Qad Qdo.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent guest_table.

Theorem quiet_launch_driver_owned_cache input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->message_tables_owning s bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log builder fence first) ->
quiet_system_message s child ->cache_placed s ws bs ->
witness_storage_cache s tx ws item ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists en mid rv head last out,
reached process_launch_tail s (function_body guestFn_frame_start)en /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached process_launch_tail s driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
message_tables_owning head bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log builder fence first) /\
witness_storage_cache head tx ws item /\cache_placed head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run.
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(Tables:active_message_tables s bs pl rows n bo arr tx log builder msg fence first).
{ exact(narrow_message_tables s bs tx msg fence first owns
(message_table_regions bs pl rows n bo arr tx log builder fence first)(fun _ _ W=>or_introl W) Own). }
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
{ exact(installed_frame_words input ctxt s0 k QG.entry_call (function_body guestFn_frame_start)en
(strlit "evm_empty") D At ltac:(cbn;auto)). }
pose proof(f_equal (@globals _ _) Start:globals en=globals s)as Gl.
assert(Ev:active_child en child)by(unfold active_child;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite Start).
pose proof Own as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(quiet_start_keeps_witness_cache en mid child rec rv tx ws item
M Empty Ev Rec Frame Floor Gap Q Bound
(witness_cache_state_frame s en tx ws item Start Cache) Body)as(Cached & _ & Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|
split;[exact Drive|split;[exact End|]]]]].
change(message_tables_owning(state_frame head)bs tx msg fence first owns /\
witness_storage_cache(state_frame head)tx ws item /\cache_placed(state_frame head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite Gl;exact Hp).
split.
- destruct(quiet_start_table_words en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys & Keep).
change(message_tables_owning mid bs tx msg fence first owns).
apply(owned_message_tables_frame en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact He.
+ lia.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros a Limit;apply Keep;destruct Frame as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
* intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
* intro Eq;subst a;rewrite frame_slot_offset in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:cache_placed en ws bs)by(change(cache_placed(state_frame en)ws bs);now rewrite Start).
pose proof(witness_cache_state_frame s en tx ws item Start Cache)as Ce.
refine(proj2(cache_heap_words en mid tx bs ws item Ce Pe ltac:(lia) Dom Byte _ (fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.
End Qas1.

Module Qcp3.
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
Import QkF Qcx QkM QhU QhY Q2B Qas Qre Qdl QaBv QaE QdF Qkf Qb5U QIC QpP QeB Qam Qar Qad QaX.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

 



Theorem storage_head_bounded {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb address:
let s:=initial_frames head in
root_structure s ->beacon_packet_fields head ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n tx) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
cache_placed s ws bs ->cache_record_gaps bs tx msg item ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
w2n log<=w2n tx ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
forall ev rec tail,current_chain s ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail).
Proof.
intros s Root Fields Bound Prefix Place New Journal End (prior & State & Floor) ev rec tail Chain.
assert(Before:forall w q,live_cache s w q ->forall b len,instance_segments q b len ->w2n b+len<=w2n tx).
{ intros w q Live b len Seg.
destruct(live_cache_unique s ws item w q (proj1 Prefix) Live)as(-> & ->).
exact(Bound b len Seg). }
split.
- exists ws,item;refine(conj New(conj Place(conj(proj1 Prefix) _))).
exact(cache_owns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix).
- split;[intros w q Live;destruct(live_cache_unique s ws item w q (proj1 Prefix) Live)as(-> & ->);exact Journal|].
split.
+ intros _ w q Live p r I b len Rel.
pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Rel);lia.
+ exists address,(w2n tx),prior;refine(conj (N.le_refl _)(conj State(conj Floor _))).
intros h q Top ReadyQ Reg b len c k [(_ & p & r & I & Rel)|(Above & w & it & Live & Seg)] S.
* pose proof(receipt_packet_start head b Root Fields ev rec tail Chain p r I b len Rel);lia.
* pose proof(Before w it Live b len Seg);lia.
Qed.

Theorem storage_head_inherited {F}(old head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb hp oldTx oldMsg address:
let s:=initial_frames head in
root_structure s ->beacon_packet_fields head ->
live_cache old ws item ->heap_ptr_at old hp ->w2n hp<=w2n tx ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
cache_placed s ws bs ->cache_record_gaps bs oldTx oldMsg item ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
w2n log<=w2n tx ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
forall ev rec tail,current_chain s ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail).
Proof.
intros s Root Fields (top & H & _ & _ & Low & Ready) Ptr Early Prefix Place Gaps Journal End
Live ev rec tail Chain.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
pose proof Prefix as(_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & TF & FM & _) & _).
pose proof(receipt_cache_fresh_tx old hp bs oldTx oldMsg tx msg item Gaps
(proj2(proj2(proj2(proj2 Ready)))) Early ltac:(lia))as New.
refine(storage_head_bounded head bs pl rows n bo arr tx log buf msg fence first ws item kb address
Root Fields _ Prefix Place New Journal End Live ev rec tail Chain).
intros b len Seg.
pose proof(cache_regions_fit old hp ws item Low Ready b len (or_intror Seg))as(_ & _ & Fit);lia.
Qed.
End Qcp3.

Module Qdye.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QkF Qcx QkM QhU Qas QY QHG Qa6 QdF Qco Qam Qar Qaz QbV Qdo.
Open Scope N_scope.

Lemma system_head_cache_prefix {F}(head:state 64 F) world item kb bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
let s:=initial_frames head in
message_tables_owning head bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log builder fence first) ->
witness_storage_cache head tx world item ->cache_placed head world bs ->
sourceBase<=w2n world ->w2n kb+32<=w2n world ->storage_key_order bs tx ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
cache_prefix s world item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder s Group Cache Place Base Small (Lo & Hi) Gap.
assert(Post:message_tables_owning s bs tx msg fence first (cache_ownership world item bs pl rows n bo arr tx log builder fence first)).
{ exact(owned_message_same_data head s bs pl rows n bo arr tx log builder msg fence first _ (fun _ _ W=>or_introl W) Group eq_refl eq_refl eq_refl). }
pose proof Post as(h & old & fresh & warm & Ptr & Al & Cap & BT & TF & FM & MF & FH & B & T & Bl & Tr & Wr & G & ND & Bounds).
pose proof Cache as(_ & (_ & Slot) & _ & Room & R).
destruct Place as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
apply(cache_owned_return s world item kb bs pl rows n bo arr tx log builder msg fence first).
- exists h;refine(conj Ptr(conj Al(conj Cap(conj Base _)))).
exact(cache_regions_frame head s tx h world item Cache ltac:(lia) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
- intros b len J;unfold segment_apart;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Gap b len Seg);lia.
- intros b len J;unfold segment_apart;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(reusable_segment_above_address head tx item b len(fresh_instance_is_reusable _ _ _ R)Seg);lia.
- exists h,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _ (conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(Ready & Apart).
exact(conj(fresh_instance_is_reusable _ _ _ Ready)Apart).
Qed.
End Qdye.

Module Qas2.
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
Import Qbj QkF QhU Q2B Qas Qre Qdl QaE Qa6 QdF Qkf QpP Qcp3 Qdye Qco QeB Qam Qar Qaz Qdo.
Open Scope N_scope.
Import ListNotations.

Theorem system_storage_head {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first world item address:
let s:=initial_frames head in
root_structure s ->beacon_packet_fields head ->
message_tables_owning head bs tx msg fence first
(cache_ownership world item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) ->
witness_storage_cache head tx world item ->cache_placed head world bs ->
sourceBase<=w2n world ->storage_key_order bs tx ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
cache_record_gaps bs tx msg item ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
w2n log<=w2n tx ->
floored_live s bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n tx) ->
forall ev rec tail,current_chain s ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first s ((ev,rec)::tail).
Proof.
intros s Root Fields Group Cache Place Base Order Gap Records Journal End Live ev rec tail Chain.
pose proof(system_head_cache_prefix head world item (n2w 0) bs pl rows n bo arr tx log buf msg fence first
Group Cache Place Base ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia) Order Gap)as Prefix.
refine(storage_head_bounded head bs pl rows n bo arr tx log buf msg fence first world item (n2w 0) address
Root Fields _ Prefix _ Records Journal End Live ev rec tail Chain).
- intros b len Seg;exact(proj2(instance_span head tx item b len (proj2(proj2(proj2(proj2 Cache)))) Seg)).
- exact Place.
Qed.
End Qas2.

Module QasD.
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
Import QkF QhU QEf Q2B Qas QY Qdl QaK QaE QaR Qa6 QdF Qai QfA QJ Qac Qkf Qas1 QpP Qas2 Qco Qcn QeB QN Q4c Qam Qar QG Qdo.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem quiet_launch_storage input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->message_tables_owning s bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) ->
quiet_system_message s child ->cache_placed s ws bs ->
witness_storage_cache s tx ws item ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
sourceBase<=w2n ws ->storage_key_order bs tx ->
cache_record_gaps bs tx msg item ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
exists head last out,reached process_launch_tail s driver head /\
evaluate(driver,head)=(Some(panSem.Return out),last) /\state_frame t=state_frame last /\
witness_storage_cache head tx ws item /\
forall address,launch_rollback_seed head tx log address ->
root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run Base Order Gaps Journal.
destruct(quiet_launch_driver_owned_cache input ctxt s0 k lower s t child bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item
D Prior Saved Site Time Active Own Quiet Place Cache Run)
as(en & mid & rv & head & last & out & Entry & Body & Driver & Drive & End & Group & Cached & Pl).
exists head,last,out;split;[exact Driver|split;[exact Drive|split;[exact End|split;[exact Cached|]]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Before & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(beacon_live_init bs pl rows n bo arr tx log buf address msg fence first (w2n tx) head _
Group (fun _ _ H=>or_introl H) ltac:(lia) Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(system_storage_head head bs pl rows n bo arr tx log buf msg fence first ws item address
Root Fields Group Cached Pl Base Order (fun b len Seg=>proj1(Gaps b len Seg)) Gaps Journal ltac:(lia)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n tx) head (initial_frames head) eq_refl Live)
ev rec tail Chain).
Qed.
End QasD.

Module QaMS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import words.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qdu QbN Qfy QfF Qhn Qbj QbI Qb7 QbG Qa3 Qby Qas QdK Qn3 Qdq QhT Qlf Q0M Qbgo Qbwa QnV Qbiu QfI Qng QalZ Qd9 QY QT Qah QU Qde Qap QbU Qak Qvm QQ Qcc Qa9 Qa2 Qn2 Qab Qai Qbd QdB Qaf QJ Qac QrE Qaa QN Qam Qar QG Qaz QaJ Qad QaX Qbe QaS QbV Qe4 Qae Qfk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem active_catalog_older_frame_within {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder M Group (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,OldHp;rewrite OldHp in H;injection H as <-.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsEnd & TxEnd & _ & _ & _ & _ & _ & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite OldHp in Ptr;injection Ptr as <-.
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Part a (Lo & End).
destruct(directory_piece_bounds s hp directory parts records zones Dir b len Part)as(Begin & _ & Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;right;right;left;reflexivity).
split.
- exact(active_table_frame s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl) _ _).
* apply Names;right;right;left;reflexivity.
* exact DirectoryKeep.
+ split.
* refine(proj1(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg (Lo & End).
destruct(proj1(proj1 All r Mem))as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
* split.
-- exact(separated_index_older_frame s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
apply(catalog_reads_within_frame s t hp top directory parts parts records zones area index
Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
Qed.

Theorem withdrawal_catalog_owned_record_set_within {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop) area:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group (hp & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions & Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsFit & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
destruct Snap as(os & fs & B & Y & Gr & Sep).
destruct(catalog_owned_record_set_snapshot s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query (ExtBounds hp (proj1 Dir)) ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep) Run)
as(top & more & Grow & Progress & Final & Tables & Retains & Keep & DirKeep).
destruct(catalog_index_owned_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index (proj1 Progress) Run)
as(Index' & h & dest & index & OldHp & NewHp & Name & Same & Old & New).
unfold heap_ptr_at in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(catalog_address_floor_after_growth hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(withdrawal_scan_regions_grow hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia) TxFit ltac:(lia) ltac:(lia) ltac:(lia) Regions).
- apply(catalog_reads_within_frame s t hp top directory parts more records zones area index
Dir Reads (fun b len D a C=>DirKeep b len a D C) Name Same Old New).
Qed.

Theorem catalog_code_mark_within {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
let addr:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(withdrawal_catalog_within_same_frame s en bs pl rows n bo arr tx log buf cell directory floor area Entry Catalog)as Before.
pose proof(proj1(active_record_set en fin bs pl rows n bo arr tx log builder false row _ addr (n2w 1) rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(withdrawal_catalog_owned_record_set_within en fin bs pl rows n bo arr tx log buf cell directory floor
false row (table_address item) addr(n2w 1)rv (fun _ _=>False) area Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction) ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction) Body)as(Final & _).
split.
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(withdrawal_catalog_within_same_frame fin t bs pl rows n bo arr tx log buf cell directory floor area Exit Final).
Qed.

Lemma active_catalog_storage_key_within {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:
let builder:=BuilderKeyBuffer buf in
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n key)52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder key M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h & old & fresh & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
pose proof Regions as(_ & _ & _ & _ & Covered & Disjoint).
assert(DirKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H).
pose proof(catalog_pieces_apart s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered (proj1 Disjoint) (proj2 Disjoint) b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(active_storage_key_frame s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(catalog_directory_storage_key_frame s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(catalog_snapshot_frame s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(separated_storage_key_index_frame s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Full & _).
destruct(Ix hp os fs (proj1 Dir) Bs Tx Full)as(item & Name & _ & Order & Ready & _).
refine(catalog_reads_within_frame s t hp hp directory parts parts records zones area item
Dir Reads DirKeep Name ltac:(now rewrite Globals) Ready _).
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Content (N.le_refl _) Width eq_refl Domain Byte).
intros b len a Seg (Lo & Hi);pose proof(instance_span s hp item b len Ready Seg)as(L & H).
apply Around;right;lia.
Qed.

Theorem output_active_catalog_get_code_within input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor area:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_get_code)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t (block_key_address bs) rv Ms Sk Fit Run)
as[(Data & Domain & Byte)|(u & mid & At & Key & Globals & Domain & Byte & Around & Mark & Final & DomainFinal & ByteFinal)].
- exact(active_catalog_storage_key_within s t bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia) ltac:(lia) Early (f_equal snd Data) Domain Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(active_catalog_storage_key_within s u bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia) ltac:(lia) Early Globals Domain Byte Around)as(Gr & Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(catalog_code_mark_within u mid bs pl rows n bo arr tx log buf cell directory floor area
Mu Gr Before Cell Buf ltac:(lia) Key Mark)as(Marked & Done).
pose proof(mapped_preserved _ _ _ _ Mark Mu)as Mm.
exact(active_catalog_storage_key_within mid t bs pl rows n bo arr tx log buf cell directory floor area
Mm Marked Done ltac:(lia) ltac:(lia) Early (f_equal snd Final) DomainFinal ByteFinal (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.

Theorem returning_catalog_witness_within input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
withdrawal_catalog_within en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
withdrawal_catalog_within last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct C as(hp & parts & records & zones & Dir & Snap & Ix & Address & Bound & Regions & Reads).
pose proof G as(h & old & fresh & Ptr & _ & Hi & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Geo:forall b len,directory_read_piece en hp directory parts records zones b len ->
w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top & Span & Final & Snapshot & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,directory_read_piece en hp directory parts records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a (Lo & End).
destruct(Geo b len Piece)as(Nibble & Sponge).
pose proof(directory_piece_bounds en hp directory parts records zones Dir b len Piece)as(_ & _ & Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Group & _).
destruct(Ix hp os fs (proj1 Dir) Bs Tx Group)as(item & Name & _ & _ & Ready & Apart & _).
assert(SameName:FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false)).
{ exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) Code
(proj2 witness_preserves_index) _ _ Run). }
apply(catalog_reads_within_frame en last hp top directory parts parts records zones area item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last hp top _ _ _ (table_lanes item) _ Content Span Width eq_refl Domain Byte).
intros b len a Seg (Lo & End).
pose proof(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End QaMS.

Module QaPm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Base Classical.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import words alignment.
Import panLang.
Import QbN Qaw QxF Qby Qas QY QiQ QU QZ Qak QHT QaD Qa0 QaL QQ Qh5 Qfi QaR Q80 Qlc QuC Qet Qk0 Qbi QAr Qqp Qab Qai Qaxk QXO Qaf QJ Qac QrE QaMS Qco QeO Qaa QN QG Qdd Qad Qbk Qbs Qae Qpo QuL QSA QajI.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem owned_catalog_heap_frame_within {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cover M Tables Catalog [Old Top Align Span Bs Ts Dom Byte Keep] Accounts Index.
split.
- exact(owned_message_tables_frame s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(active_catalog_older_frame_within s t hp top bs pl rows n bo arr tx log buf cell directory floor
area M Group Catalog Old Top Align Span Dom Byte (fun a _=>Keep a) _)).
intros k [<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.

Theorem process_open_within_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_within after bs pl rows n bo arr tx log buf cell directory floor area /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(narrow_message_tables s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(active_process_open_read_frame_and_globals input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) D U P Site Name Empty Group Run Time)
as(after & last & At & Body & Exit & Cur & (Child & Message) & Layout & Packet & Field & Env & Active & hp & Frame & Keys & Handles).
pose proof(message_before_frame s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(system_recipient_inputs_frame s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Keys;cbn;tauto).
pose proof(owned_catalog_heap_frame_within s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns Cover Ms Tables Catalog Frame Account Index) as Owned.
destruct Frame as [Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first).
{ intros [MappedSlot W];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact W|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter & Final).
assert(MessageFields:forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i).
{ intros i Offset;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.

Theorem process_open_preserves_owned_within input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_within after bs pl rows n bo arr tx log buf cell directory floor area /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(process_open_within_message input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after & last & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);intros a Bound;apply Keep;lia.
Qed.

Theorem returning_wrapper_process_catalog_within {F}(en ret:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg ptr out area:
mapped en ->has_word en(strlit "msg")msg ->allocated_region en msg ->gas_cell en msg 24=Word ptr ->
sourceBase<=w2n ptr ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_within en bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(message_wrapper,en)=(Some(panSem.Return(ValWord out)),ret) ->
exists entry mid frame hp stop,
reached message_wrapper en process_body entry /\evaluate(process_body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word entry(strlit "msg")msg /\table_heap_frame en entry hp stop /\
active_block_transaction_tables entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within entry bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Msg Reg Cell Low G C Run;pose proof(proj1 M)as Code.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper en) Run)
as(route & last & Path & Visit & _ & RouteRun).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps.
change(follows_route out_path route_body en route_site route)in Steps.
destruct(output_prefix_target en route route_site msg ptr Code Msg Reg Cell Steps)as(_ & Arg & Read & _).
destruct(ProofBatch0056.QajI.ordinary_route_frame route last _ msg Arg (path_code _ _ Code _ _ Visit)
(system_guard_on_return route last msg ptr _ Arg Read Low RouteRun) RouteRun)
as(entry & mid & packet & frame & _ & At & Body & Frame & Message).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Full.
destruct Reg as(hp & fp & sp & Arena & Ord & Fit).
destruct(output_prefix_heap en route route_site hp fp sp Code Arena Ord Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next hp(n2w 96))in *.
assert(Hp:heap_ptr_at en hp)by exact(proj1 Arena).
assert(Top:heap_ptr_at entry stop)
by(change(heap_ptr_at(state_frame entry)stop);rewrite Frame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n hp<=w2n stop<=w2n heap_limit)by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Dom:memaddrs entry=memaddrs en)by exact(reached_domain _ _ _ _ Full).
pose proof(QHT.reached_byte_order _ _ _ _ Full)as Byte.
assert(Words:forall a,w2n a+8<=w2n hp ->memory entry a=memory en a).
{ intros a End;change(memory(state_frame entry)a=memory en a);rewrite Frame;exact(Keep a End). }
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals entry)key=FLOOKUP(globals en)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(state_frame entry))key=FLOOKUP(globals en)key);rewrite Frame.
exact(prefix_keeps_key key(Reflected key In) en route route_site hp fp sp Code Arena Ord Steps). }
pose proof(active_catalog_older_frame_within en entry hp stop bs pl rows n bo arr tx log buf cell directory floor area
M G C Hp Top Align Bound Dom Byte (fun a _ H=>Words a H) Keys)as Done.
assert(Fr:table_heap_frame en entry hp stop).
{ constructor;try assumption;[apply Keys;left;reflexivity|apply Keys;right;left;reflexivity]. }
exists entry,mid,frame,hp,stop;exact(conj Full(conj Body(conj Message(conj Fr Done)))).
Qed.
End QaPm.

Module QaAr.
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
Import QIc Qby Qjr QY Qah QU Qbn QgZ QHT Qa0 QaL QQ Qh5 Qda Qfi Qlc Qbi Qqp QJ Qac Qco QaQ QN Qad Qbk Qbs QpB Qae Qpo QuL QSA Qacg.
Open Scope N_scope.
Lemma payment_alloc_keys:forall k,List.In k storage_globals ->alloc_key k.
Proof.
assert(K:List.forallb(fun k=>List.forallb(Qah.entry_ok k in_alloc)(functions guestAst))storage_globals=true)
by(vm_compute;reflexivity).
rewrite List.forallb_forall in K;exact K.
Qed.
Local Opaque evaluate guest_table.

Theorem payment_registered_route {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=Word ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists route last stop,
reached message_wrapper s route_site route /\evaluate(route_site,route)=(Some(panSem.Return(ValWord packet)),last) /\
state_frame t=state_frame last /\has_word route(strlit "msg")msg /\gas_cell route msg 24=Word ptr /\
has_word route(strlit "out")packet /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
table_heap_frame s route packet stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\
(forall key,List.In key storage_globals ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\runtime_tables_owning route bs tx msg fence first(add_interval owns packet stop) /\
runtime_registered_packet route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)
as(route & last & Path & Visit & Slots & E).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route)in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(returns_local_sound (strlit "out") route_site ltac:(vm_compute;reflexivity) route last _ out Out E)).
injection Ret as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(message_buffer_allocated s t (ValWord packet) C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold heap_ptr_at in H;rewrite Heap in H;now injection H).
subst hp.
destruct(output_prefix_heap s route route_site packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(prefix_keeps_key key(Reflected key In) s route route_site packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(reached_domain _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
split;[intros key H;exact(prefix_keeps_key key(payment_alloc_keys key H) s route route_site packet fp sp C Arena Ordered Steps)|].
exact(wrapper_prefix_registered s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End QaAr.

Module Qajy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaj Qaf QU.
Import QgN QaV QeW Qbp Qcy QaL Qag.
Import Qcz Qcp Qa5.
Import QcZ Qbm QkT QaO.
Local Opaque guest_table guestAst evaluate.
Import QxF.
Import Qaw.
Import QaR.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG Qbm QQ Qag Qaj.
Import SourceSemantics.
Import Qab Qak QaD.
Import lemmas.
Import QY Qap.
Import alignment.
Import Qk0.
Import QeO Qet.
Import QiQ Qa6.
Import QgK.
Import Qcn QfA.
Import extra.
Import option.
Import Qcg.
Import QaI QgT QaC.
Import asm.
Import list.
Import alist.
Import Qsf.
Import Qtk Q15.
Import Q1w.
Import Q5W.
Import QgN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcn QaR QG Qag.
Import asm.
Import QgT Qaj QU.
Import QgN.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import Qos QfA Qsf Qdg.
Import QgN Q7K Qaj QaI QaC QgK.
Import Q5W.
Import QaR.

Import Qcy.
Import Qbm.

Import QaV Qan.
Import Qbp.


Import Qcn.
Import QbY.
Import Qfi.

Import Qdd.


Import QiQ.
Import QgT.


Import QyM.
Import QbE.
Import Q1S.

Import QkT Q6S Q15.
Import QZ.
Import Qbk Qaw.
Import Qaz.
Import QaY.
Import QN QT QJ Qaf Qah Qbi QU.
Import QG Qag QQ.
Import Qaa QbH Qa0 Qa5 Qad Qae.
Import Qab Qak Qa3 QaJ.
Import Qdi.
Import Qav QY Qap Qdc.
Import QaO.
Import Qay.
Import Qb0.
Import Qc4 QcR Qac.
Import Qa2 Qar Qcb.
Import QaS.
Import QbU Qbd.
Import QbN.
Import QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq.
Import QfF Qtb.
Import QGP QKn QLA QvX QcZ.
Import Qk0 QFG Q2M QmM.
Import Q07 QeO Qet.
Import QaW.
Import Qas Qh5.
Import Qxr.
Import QeW.
Import Qlc.
Import Qqp.
Import Qpo.
Import Qc5 Q8h.

Import Qou.
Import QXQ.
Import Q78.
Import ffi.


Import Qwa.







Import QaY.
Import Qbi.

Import Qaa QbH Qa0 Qad Qae.
Import Qak Qa3 QaJ.
Import Qdi.
Import Qav QY.

Import Qay.
Import Qb0.
Import Qac.
Import Qaz.
Import Qa2 Qar Qcb.
Import QaS.
Import QbU QiX.
Import QAe.


Import QcB.
Import QE6 Qhh Qbd QbN.
Import QFD QLB.

Import Qah.
Import Qbb QQ.
Import Qab.
Import Qap Qdc.
Import Qc4 QcR QdN.
Import Qhp.
Import QbX Qas.
Import QahX Qazz.


Import Qax Qan QbY Qcn QaR QeV Qao.
Import Qcl QgT Qaj.
Import QgN QaV QeW Qbp Qcy QaL Qag.
Import Qcz Qcp Qa5.
Import QcZ Qbm QkT.
Import QN QT QJ Qaf QU.
Import QpT.
Import QaM.
Import Qc2 QbR Qjh QG.
Import Qjs QcC Qbo.
Import Qaba QaJ2 QaQW Qvi QaO.
Open Scope N_scope.

Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaR QG Qag.
Import asm.
Import QU.
Import QeW Qcy.
Import Qbm.
Import Qaf.
Import Parameters.
Import QaV Qa0 Qa5 Qan.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qbp.
Import QcZ.
Import QeO.
Import Qcn.
Import extra.
Import option.
Import list.
Import QbY.
Import Qfi.

Import Qdd.
Import Qai.
Import QY.
Import Qk0.
Import Qet.
Import QiQ.
Import QgT.


Import QyM.
Import QbE.
Import Q1S.

Import QkT QcZ Q6S Q15 Qaa.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QgP Qaw Qco QpB QoF Qbi QeC QcN Qh5 QfZ QbG Qn2 Qlf QaV Qbr QG QJ QQ Qav Qaa Qak QaO Qai QU Qay Qae Qac QY QhZ Qka Qe3 Qas QZ Qab Qa6 QaE Qa5 Qaz Qd0 QN QT Qaf QbX QfO Qhh Qad.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qaba QcZ Qfi Qa0 QKZ QgP.
Import QJ Qaf.
Open Scope N_scope.
 
Theorem recover_exact_caller {F} mark fn body arg sites (start en:state 64 F):
caller_catalogue mark fn body arg sites ->code start=guest_table ->reached QG.entry_call start body en ->
exists p s m ls,List.In p sites /\reached QG.entry_call start p s /\has_word s arg m /\has_word en(strlit "msg")m /\
QJ.entry_call s fn [Var Local arg] body ls One /\en=set_locals ls(dec_clock s) /\reached p s body en.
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
subst xs;pose proof Enter as Whole;destruct Enter as(vs & A & L & Tick).
cbn [extra.OPT_MMAP eval] in A;destruct(FLOOKUP(locals s)arg) as[v|] eqn:V in A;[injection A as <-|discriminate].
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool eqn:Ok in L;[pose proof L as L0;injection L as <- <-|discriminate].
apply andb_true_iff in Ok as(_ & Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(shaped_one v(eq_sym Sh))as(m & ->).
eexists p,s,m,_;split;[exact Member|split;[exact At|split;[exact V|split;[|split;[exact Whole|exact(conj eq_refl Path)]]]]].
unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

 
Theorem snapshot_route {F}(start x:state 64 F):code start=guest_table ->
reached QG.entry_call start process_launch_tail x ->exists s z,clock x<=clock s /\
reached QG.entry_call start prepared s /\evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w /\reached prepared s process_launch_tail x.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P QG.entry_call start x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Edge) as T1;pose proof Edge as Ea.
apply before_start_exact in Mark;subst p;unfold snapshot_before_start in Edge;inversion Edge;subst.
destruct(reached_incoming _ _ _ D1 P1 QG.entry_call start z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Step) as T2;pose proof Step as Eb.
apply snapshot_bind_exact in Mark;subst p.
assert(Mem:memory_globals z=memory_globals v /\exists w,has_word z(strlit "snapshot")w).
{ unfold root_snapshot_bind in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(shaped_one a H) as[w ->];exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n"))) eq_refl st last _ (path_code _ _ Code _ _ R) B) end. }
destruct(reached_incoming _ _ _ D2 P2 QG.entry_call start v root_snapshot_bind Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as T3;pose proof Before as Ec.
apply prepared_exact in Mark;subst p;assert(Route:reached prepared s process_launch_tail x) by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Ec]|exact Eb]|exact Ea]);rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|].
split;[assumption|split;[assumption|split;[exact(proj1 Mem)|]]].
destruct Mem as(_ & w & W);exists w;exact(conj W Route).
Qed.

Theorem launch_exact_route {F}(start x:state 64 F):code start=guest_table ->
reached QG.entry_call start process_launch_tail x ->
exists p s z,reached QG.entry_call start process_child_tail p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
reached QG.entry_call start prepared s /\evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\
exists w,has_word z(strlit "snapshot")w /\reached prepared s process_launch_tail x.
Proof.
intros C At.
destruct(snapshot_route start x C At)as(s & z & Tx & Rs & Store & Same & W).
destruct(reached_preparation_operand_origin start s C Rs)as(x0 & u & en & zz & ret & _ & _ & _ & _ & _ & _ & _ & Ru & Prep).
destruct(recover_sole_parent preparation_parent root_open_cont start u after_open_site(proj1(proj2 preparation_origins))C Ru ltac:(vm_compute;reflexivity))
as(p & Rp & Edge).
assert(E:u=p).
{ inversion Edge as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst u.
assert(Ct:root_open_cont=process_child_tail)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite Ct in Rp.
exists p,s,z;exact(conj Rp(conj Prep(conj Tx(conj Rs(conj Store(conj Same W)))))).
Qed.

 
Theorem launch_message_path {F}(start x:state 64 F):code start=guest_table ->
reached QG.entry_call start process_launch_tail x ->
exists p s o ls rt child t msg,reached QG.entry_call start process_child_tail p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
(exists z,evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w) /\
reached QG.entry_call start root_open o /\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]frame_open_body ls rt /\
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\has_word o(strlit "msg")msg /\
exists en site w lw,reached QG.entry_call start process_body en /\has_word en(strlit "msg")msg /\memory_globals o=memory_globals en /\
List.In site[create_route;plain_route(strlit "process_message")] /\reached QG.entry_call start site w /\
has_word w(strlit "msg")msg /\en=set_locals lw(dec_clock w) /\reached site w process_body en /\reached process_body en process_child_tail p /\reached process_child_tail p process_launch_tail x.
Proof.
intros C At.
destruct(launch_exact_route start x C At)as(p & s & z & Rp & Prep & Tx & Rs & Store & Same & (snap & W0 & Px0)).
pose proof(ex_intro (fun w=>has_word z(strlit "snapshot")w)snap W0)as W.
assert(PX:reached process_child_tail p process_launch_tail x).
{ eapply reached_trans;[|exact Px0]. eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Prep]. }
assert(Ct:root_open_cont=process_child_tail)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite<-Ct in Rp.
destruct(recover_sole_parent open_cont_mark root_open start p root_open_cont(proj2(proj2 preparation_origins))C Rp ltac:(vm_compute;reflexivity))
as(o & Ro & Edge).
assert(OP:reached root_open o process_child_tail p)by(rewrite <-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(path_code _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;
match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt |- _=>destruct(frame_open_entry o b ls rt Co Ent)as(Eb & msg & Msg) end.
- exfalso;assert(Mk:open_cont_mark root_open_cont=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One |- _=>destruct(shaped_one v Sh)as(child & ->) end.
match goal with Ev:evaluate(frame_open_body,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt |- _=>
rename Ev into Run;set(t:=u)in *;set(rt0:=rt)in *;set(ls0:=ls)in * end.
destruct(reached_root_message_path start o msg C Ro Msg)as(en & Ren & Men & Gen & EO).
destruct(recover_exact_caller _ _ _ _ _ start en process_callers C Ren)as(site & w & msg0 & lw & In & Rw & Mw & Me & _ & Gw & WE).
unfold has_word in Men,Me;rewrite Men in Me;injection Me as <-.
rewrite Ct in Rp.
eexists _,s,o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exists z;exact(conj Store(conj Same W))|]]]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw (conj Gw (conj WE(conj(reached_trans _ _ _ _ _ _ EO OP) PX))))))))).
Qed.

 
Theorem prefix_wrapper_entry_fields input ctxt s0 k lower bo arr pl rows n bs ws site ls msg ptr tx log buf dir floor fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start invoke_message site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
let s:=set_locals ls(dec_clock site)in lower<=clock s ->transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site ->
ordinary_wrapper_fields site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->
wrapper_entry_layout bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Cut Inv (Named & Target & Low & Journal & Buffer & Top & Floor & Tables & Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Here:reached QG.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed & Root & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Here)as(q & out & Mark & Out & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & MsgEnd & FirstEnd & Bs & _).
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Path)as(owner & Owner & Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_ & _ & Ix & hp0 & d & parts & records & zones & keybuf & fl & _ & _ & _ & _ & _ & KeyEnd & _).
destruct Ix as(hi & journal & kb & items & row & _ & _ & Buf0 & Align & Order & _).
change(FLOOKUP(globals site)builder_key=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as <-.
destruct(message_entry_arenas start s lower M (declaration_base _ _ _ D) U P Here ltac:(exact Cut))
as(h & fp & sp & A & O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:has_word s(strlit "msg")msg).
{ destruct Enter as(vs & Args & Look & _);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as <-.
rewrite(path_code _ _ (proj1 M) _ _ At)in Look.
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
pose proof(f_equal (fun v=>option_map (fun data=>fst(snd data)) v) Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite <-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O (ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+ constructor;try assumption;[split;lia].
+ split;[exact Key|split;[exact Journal|split]].
* exact Tables.
* exact(withdrawal_catalog_before_same_frame site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) eq_refl Cat).
Qed.
End Qajy.

Module QU9.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 QG Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH Qbc Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY Qat QdU Qap Qdc.
Import QcL QeL QdW Qez Qfg Qdb Qfj Qcp.
Import QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qay Qgs Qgp Qgq Qfr QaA Qej.
Import Qgt Qgj Qc0 Qf0 QcW.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC.
Import Qgy Qb3.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import Qq4 QqR Qsq Qb7.
Import QZA QZu QfF Qtb.
Import QZ6 QL6 QGP QKn QLA QvX QcZ.
Import Qk0 QFG Q9U Q2M Qso QmM QuQ.
Import QaaX Q07 QeO Qet Qpb QIE.
Import Qsd QZp QAf Qh7 Qd2 QGO Qfa Qbz.
Import QQn.
Import Qaau QiQ QtW Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW QaK.
Import Q68.
Import Qajo Qaj8 QgD Qcq.
Import Q8j Qaa9 Qab3 QdP QO2 Qd7.
Import QajJ.
Import QaiP.
Import Qaav.
Import Qalk.
Import QHh Qct.
Import QajK Qnc.
Import Qaj9.
Import Qaq QRZ.
Import Qaez.

Import QFa Q3k.

Import Qmn Qajd QSI Qcn Qjr Q2K QfA QVs.
Import QakO.
Import QsR Qajt Qld QbM QbS.
Import QakV QCs.
Import QakW Qkp.
Import Qaei.
Import extra.
Import option.
Import QaF QaN QgH QmY Qcy.
Import QaG QbK Qbo.
Import Q8k Qco Qbn Q42 QSA QbX QdK Qas Qh5 Qey QpB.
Import QoF.
Import Q0N Q7m Qac9.
Import Qaes Qxr Qcg.
Import Qaej.
Import Qa7 QaI QgT QhJ Q9l QaC.
Import asm.
Import list.
Import alist.
Import Qdo Qc8 QdM Qvp Qjt Qee Qlt QfD Qs2 Qff Qsf QVi.
Import QaaZ Qeh.
Import Qb2 Qd4 Qh6 Qhw Qtk Q15.
Import Q6R Qaek Q1w.

Import Q5W.
Import Qahc.
Import Qr0 Qrw.
Import Qakq.
Import Q1C.
Import QbY QeV.
Import Qcl.
Import QgN QeW.
Import QkT.
Import QaM QbD Qa8 Qfi QgQ Qls Qm5 Qa9 Qnf.
Import Qlc Qdk Qh0 Qdf.
Import QcD Qk7 Qja QeY.
Import Qn9.
Import Qeg.
Import QajY.
Import Qajl Qoi Qga.
Import QOg.

Import Qos Qdg QeP.
Import Q7K.

Import QaB QbQ QaU QfP Qci QgX.
Import QnO.
Import Qkr Qio.
Import Qgg QTh.
Import QTp Qce.
Import Qeo Qeu.
Import QwP Qcu.
Import QadF.
Import Qvi QVj Qwo QSN Qjl QyM Qex.
Import Qhe.
Import QbE Qi7 QdR.
Import Qako.
Import Qfv.
Import Qbs Qp4.
Import Q1S Q9j.

Import QvM.
Import Q6S.
Import Qqp.
Import Qfn QHz.
Import QPV QdD Qgw.
Import QoU.
Import Qve Qnv.
Import Qahy QajX QsL.
Import Qalf QajG QOO QO3.
Import QNf QX6.
Import Qpo.
Import Qc5 Q8h.

Import Qafr.
Import QAM QUV.
Import QER Qaef.
Import QhW.
Import QaiL Qou.
Import QakX QJr Qajn Qall Qalm Qaln QFS.
Import QsX QhR.
Import Qsi QrM Qnl QkX.
Import QJx Qcc QhX Qhc.
Import QKm.
Import QXQ.
Import Q78.
Import Qafb.
Import QEB QaZ Qnk.
Import QIX QahR Qahx.
Import Qf3 QGH QfH.
Import Qot.
Import ffi.
Import QiO.
Import QAr Qaeq.
Import QajI.
Import Q9S QcB QKs Qaa7.
Import Qe8.
Import Qacu.
Import QabI.
Import QadW.
Import Qtn QqC.
Import QahS Q4s.
Import Qajb Qaey QIT.
Import Qw8 QaaI QlB Qagy.
Import Qid QjE.
Import Qajm.
Import QakN QWl.
Import Qale.
Import QXL.
Import QeU Qk5 QgW QbP QdT QbW.

Import Qho QjL Qiw Qip.
Import Qkx Qhm Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE.
Import Qg8 QeC.
Import Qkh.
Import Qi3 QlK Qky Qe2 QdQ.
Import Qk6.
Import Qma Qmx.
Import Qf8 QdV Qll QjI Qji.
Import Ql6 QlZ.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Import QlU Qmr QhM.
Import QmR.
Import Qme Qj5 Qek.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QjY Qmj.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qij QbT Qis Qkt.
Import Qjh Qjs.
Import QhN QcC Qcv.
Import Qe6 QgY.
Import Qm8 Ql0 QnN.
Import QrF QhO Qf2 QuY Qn8.
Import QmT.
Import QqV QrX.

Import Qj6 Qc2 Qes.
Import QEQ Qzq QiV QpG.
Import QGj QDj Qv5.
Import QFV QFp Qko.
Import QGa.

Import QiX.
Import Qwa.
Import QXZ.
Import QfS Qdj.
Import Qjd.

Import QjF Qj7 Qj8 QhE Qe9 QcF QcV.
Import QjG Qg9 Qie.
Import Qft.
Import Qg5 QeQ.
Import Qj9 Qg4.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN QjN.
Import Qki Qkj.
Import QjQ Qei.
Import QcT Qdt.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qjb.


Import Qnm.
Import QAe.
Import QE6.
Import Qiq Qe4 Qfk Qic.
Import QajZ QakL.
Import QakM.

Import QaO QLB QFD.
Import words alignment.
Import SourceSemantics Parameters.
Import Qaw QkM QmB QhU Qas QY QHG QGP QbX QbH Qax Qbg QaE QI5 QCx Qc9 Qkf QanT Qew QanH QL6 Qam Qar QkW Qaz QKn QLA Qbk QbV Qxr Qdo.
Import Qcx.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdc.
Import Qac.
Import Qcb.
Import QaS.
Import Qbd.
Import QbN.
Import Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7.
Import QfF Qtb.
Import QvX QcZ.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QiX Qaz.















Import QcB.











Import Qbp QHX Qhp Qm0 Qm1 QDp.
Import Qsq.
Import Qtb.
Import QvX QcZ.
Import QaY Qwa QqR.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbq Qa0 Qad.
Import Qab Qak QaJ.
Import Qav Qap Qdc.
Import Qac.
Import Qcb.
Import QaS.
Import Qbd.
Import QbN.
Import Qb7.
Import QfF.
Import QoA.
Import Qbx.
Import QlX.
Import Qys Qhy.
Import QaO QLB QanU QakE.
Import Qaba Q1I QW2 QalJ QaoD.
Local Opaque guest_table guestAst.
Strategy opaque [body_differs sys_allowed].

Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 out_path route_body=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)frame_open_body=true.
Proof. vm_compute;reflexivity. Qed.

Import Qby Qlg QrE QaPm Qco QuL QSA.
Import Q0N Q7m QIc QaAr.
Import Qdp Q8Q QaDk Q80.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)frame_open_body)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)frame_open_body)[strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
 
Import Qajy Qfi QcZ Qa0 Qa5.
 
Definition created_launch (start x p:state 64 HostMemory.HostMemory) msg:=
exists s z o ls rt child t w lw,
reached QG.entry_call start process_child_tail p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\(exists v,has_word z(strlit "snapshot")v) /\
reached QG.entry_call start root_open o /\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]frame_open_body ls rt /\
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\has_word o(strlit "msg")msg /\has_word w(strlit "msg")msg /\
has_word(set_locals lw(dec_clock w))(strlit "msg")msg /\memory_globals o=memory_globals(set_locals lw(dec_clock w)) /\
reached create_route w process_body(set_locals lw(dec_clock w)) /\
reached process_body(set_locals lw(dec_clock w))process_child_tail p /\reached process_child_tail p process_launch_tail x /\
reached QG.entry_call start create_route w.
Lemma created_launch_call start x p msg:created_launch start x p msg ->
exists w,reached QG.entry_call start create_route w /\has_word w(strlit "msg")msg.
Proof.
intros(s & z & o & ls & rt & child & t & w & lw & H);exists w.
do 11(destruct H as(_ & H));destruct H as(Mw & _ & _ & _ & _ & _ & Rw);exact(conj Rw Mw).
Qed.
Definition ordinary_launch (start x p:state 64 HostMemory.HostMemory) msg:=
exists s z o ls rt child t w lw sc els,
reached QG.entry_call start process_child_tail p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\(exists v,has_word z(strlit "snapshot")v) /\
reached QG.entry_call start root_open o /\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]frame_open_body ls rt /\
evaluate(frame_open_body,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\has_word o(strlit "msg")msg /\has_word w(strlit "msg")msg /\
has_word(set_locals lw(dec_clock w))(strlit "msg")msg /\memory_globals o=memory_globals(set_locals lw(dec_clock w)) /\
reached(plain_route(strlit "process_message"))w process_body(set_locals lw(dec_clock w)) /\
reached process_body(set_locals lw(dec_clock w))process_child_tail p /\reached process_child_tail p process_launch_tail x /\
reached QG.entry_call start invoke_message sc /\(exists m,has_word sc(strlit "m")m) /\
QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")](function_body guestFn_process_message_call)els One /\
follows_route to_ordinary route_body(set_locals els(dec_clock sc))(plain_route(strlit "process_message"))w.
Lemma ordinary_launch_call start x p msg:ordinary_launch start x p msg ->
exists sc m,reached QG.entry_call start invoke_message sc /\has_word sc(strlit "m")m.
Proof.
intros(s & z & o & ls & rt & child & t & w & lw & sc & els & H);do 17(destruct H as(_ & H));destruct H as(Rsc & (m & Hm) & _).
exists sc,m;exact(conj Rsc Hm).
Qed.
Theorem prefix_cache_open_exact input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start process_launch_tail x ->
exists p s o child (t:state 64 HostMemory.HostMemory) msg,reached QG.entry_call start process_child_tail p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
(exists z,evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w) /\
reached QG.entry_call start root_open o /\has_word o(strlit "msg")msg /\p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\
(created_launch start x p msg \/ordinary_launch start x p msg \/
(exists sc,reached QG.entry_call start system_route sc /\has_word sc(strlit "m")msg /\clock p<=clock sc /\reached system_route sc process_child_tail p /\
forall sys,reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route sc ->
lower<=clock sc ->lower<=clock t ->
forall bs pl rows n bo arr cell,prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists fence first te tab ak,sys_child_facts p msg bs te tab ak /\w2n msg+176<=w2n tab /\w2n tab+88<=w2n ak /\
opened_child_layout p child /\captured_frame_packet p child /\gas_cell p child 112=Word msg /\
message_warm_handle p child msg /\child_message_links p child msg /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache p tx world item /\cache_placed p world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
cache_prefix p world item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) /\
(forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) /\gas_cell p msg 24=gas_cell sc msg 24 /\
(forall dir floor area,withdrawal_catalog_within sc bs pl rows n bo arr tx log buf cell dir floor area ->
exists packet stop,w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning p bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
withdrawal_catalog_within p bs pl rows n bo arr tx log buf cell dir floor area) /\tab=first /\FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\
(forall address,empty_rollback_fields sc tx log address ->empty_rollback_fields p tx log address) /\
(caller_table_links sc ->caller_table_links p))).
Proof.
intros D start U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(proj1 M)as C;pose proof(declaration_base _ _ _ D)as B.
destruct(launch_message_path start x C At)as(p & s & o & ls & rt & child & t & msg & Rp & Prep & Tx & Snapshot & Ro & Ent & Run & Ep & Msg &
en & site & w & lw_ol & Ren & Men & Gen & In & Rw & Mw & Een_ol & WPen_ol & EP_ol & PX_ol).
assert(Gw:memory_globals en=memory_globals w)by(rewrite Een_ol;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ WPen_ol EP_ol)as WP.
exists p,s,o,child,t,msg;split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exact Snapshot|split;[exact Ro|split;[exact Msg|split;[exact Ep|]]]]]]].
destruct In as[<-|[<-|[]]];[left;destruct Snapshot as(z & Store & Same & Snap);exists s,z,o,ls,rt,child,t,w,lw_ol;rewrite <-Een_ol;
exact(conj Rp(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj Ro(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen_ol(conj EP_ol(conj PX_ol Rw)))))))))))))))))|right].
destruct(recover_route _ _ _ _ start w ordinary_route_checked C Rw)as(e & Re & Route).
destruct(recover_exact_caller _ _ _ _ _ start e route_callers C Re)as(c & sc & m & els_ol & In2 & Rc & Mc & Me & Enter_ol & Ee_ol & CE).
assert(Gc:memory_globals e=memory_globals sc)by(rewrite Ee_ol;reflexivity).
destruct In2 as[<-|[<-|[]]];[right|left;destruct Snapshot as(z & Store & Same & Snap);exists s,z,o,ls,rt,child,t,w,lw_ol,sc,els_ol;rewrite <-Ee_ol,<-Een_ol;
exact(conj Rp(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj Ro(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen_ol(conj EP_ol(conj PX_ol(conj Rc(conj(ex_intro _ m Mc)(conj Enter_ol Route))))))))))))))))))))].
assert(Em:m=msg).
{ pose proof(routed_local _ _ _ _ (strlit "msg") e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(path_code _ _ C _ _ Re)Route)as L.
unfold has_word in Mw,Me;rewrite Mw,Me in L;injection L as E0;exact(eq_sym E0). }
subst m.
assert(ScP:reached system_route sc process_child_tail p)
by exact(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(route_reaches _ _ _ _ _ Route)WP)).
exists sc;split;[exact Rc|split;[exact Mc|split;[exact(path_clock_bound _ _ _ _ ScP)|split;[exact ScP|]]]].
intros sys Rs Rsc Tc Tt bs pl rows n bo arr cell Cat Cache Lo.
pose proof(path_mapped _ _ _ _ M Rs)as Ms0.
destruct(prefix_cache_wrapper input ctxt s0 k sys sc lower bs pl rows n bo arr cell D Rs U P Rsc Tc Cat Cache Lo)
as(msg1 & fence & first & Msg1 & tx & log & buf & EndTx & J & KB & world & item & Work & OriginCache & Cached & Pl0 & Gap0 & Gsc & Gaps & PrefixSc & Slot152).
assert(E1:msg1=msg)by(unfold has_word in Msg1,Mc;rewrite Mc in Msg1;injection Msg1 as E0;exact(eq_sym E0)).
subst msg1.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Bs:FLOOKUP(globals sc)(strlit "bs")=Some(ValWord bs))
by(pose proof Gsc as(? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _);exact B0).
change(follows_route(out_path++[seq_first;conditional_no])route_body e(plain_route(strlit "process_message"))w)in Route.
destruct(follows_app _ _ _ _ _ _ Route)as(r & mid & Steps1 & Steps2).
pose proof(path_code _ _ C _ _ Re)as Ce.
pose proof(f_equal fst Gc:memory e=memory sc)as MemE;pose proof(f_equal snd Gc:globals e=globals sc)as GlE.
destruct(system_message_target start sc msg lower M B Rc U P Tc Mc)as(ptr & Pl & Region & Cell24).
destruct(system_message_authorization input ctxt s0 k sc msg lower D Rc U P Tc Mc)as(te & Tb & Tg & Mf & C8 & Z152).
destruct(initialized_warm_pair input ctxt s0 k sc msg lower D Rc U P Tc Mc)as(tab & ak & stop & S152 & S160 & WB & WLow & WGap & Old & New).
pose proof(initialized_system_recipient_inputs input ctxt s0 k sc msg lower bs D Rc U P Tc Mc Bs)as Inputs.
assert(RegE:allocated_region e msg)by(exact(region_globals sc e msg GlE Region)).
assert(CellE:gas_cell e msg 24=Word ptr)by(unfold gas_cell;rewrite MemE;exact Cell24).
destruct(output_prefix_target e mid r msg ptr Ce Me RegE CellE Steps1)as(Er & Mmid & _ & _);subst r.
pose proof(route_tail_state _ _ _ Steps2)as Ew;subst w.
destruct Region as(hp & fp & sp & Ptr & Ord & Range).
assert(PtrE:arena_pointers e hp fp sp)by(unfold arena_pointers in *;rewrite GlE;exact Ptr).
destruct(output_prefix_heap e mid route_site hp fp sp Ce PtrE Ord Steps1)as(PtrsM & OrdM & SpanM & KeepMid).
pose proof New as New0;pose proof Old as Old0.
destruct New as(Hstop & _ & (AkLo & AkHi) & (ks2 & ns2 & ord2 & half2 & _ & _ & EmptyAk & _)).
destruct Old as(ks & ns & ord & half & _ & _ & EmptyAa & _).
assert(Eh:stop=hp)by(unfold heap_ptr_at in Hstop;rewrite(proj1 Ptr)in Hstop;injection Hstop as E0;exact(eq_sym E0)).
subst stop;change(w2n heap_limit)with scratchStart in AkHi.
pose proof(path_mapped _ _ _ _ M Rc)as Ms;pose proof(path_mapped _ _ _ _ M Re)as Me';pose proof(path_mapped _ _ _ _ M Rw)as Mm.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Ro)as Mo.
assert(Fsc:sys_child_facts sc msg bs te tab ak)by exact(conj(conj Mf(conj Tg(conj C8 Z152)))(conj S152(conj S160(conj EmptyAa(conj EmptyAk Inputs))))).
pose proof(sys_child_same sc e msg bs te tab ak Fsc MemE ltac:(rewrite(proj2 Me'),(proj2 Ms);reflexivity))as Fe.
pose proof(sys_child_keep e mid msg bs te tab ak hp Fe WLow WGap AkLo ltac:(rewrite(proj2 Mm),(proj2 Me');reflexivity) KeepMid)as Fmid.
pose proof(sys_child_same mid en msg bs te tab ak Fmid(f_equal fst Gw)ltac:(rewrite(proj2 Mn),(proj2 Mm);reflexivity))as Fen.
pose proof(sys_child_same en o msg bs te tab ak Fen(f_equal fst Gen)ltac:(rewrite(proj2 Mo),(proj2 Mn);reflexivity))as Fo.
assert(U1:unpaired_releases_from QG.entry_call start(lower+1))by(intros pp a f args b ls0 sh Pair R Here Enter Cut Aren;exact(U pp a f args b ls0 sh Pair R Here Enter ltac:(lia) Aren)).
assert(P1:saved_pair_words QG.entry_call start(lower+1))by(intros tag a sp0 fp0 R Cut;exact(P tag a sp0 fp0 R ltac:(lia))).
destruct(opened_system_environment_heap input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt msg te Msg(proj1 Fo))as(L112 & EmT & KeepT).
assert(Mt:mapped t)by exact(mapped_preserved _ _ _ _ Run Mo).
pose proof(sys_child_keep o t msg bs te tab ak hp Fo WLow WGap AkLo ltac:(rewrite(proj2 Mt),(proj2 Mo);reflexivity) ltac:(intros a Ha;apply KeepT;lia))as Ft.
assert(Fr2:table_heap_frame sc e hp hp).
{ constructor;[exact(proj1 Ptr)|unfold heap_ptr_at;rewrite GlE;exact(proj1 Ptr)|exact(system_wrapper_heap_alignment start sc hp M B Rc(proj1 Ptr))|change(w2n heap_limit)with scratchStart;lia|
now rewrite GlE|now rewrite GlE|now rewrite(proj2 Me'),(proj2 Ms)|rewrite(reached_be _ _ _ _ Re),(reached_be _ _ _ _ Rc);reflexivity|intros a _;now rewrite MemE]. }
set(stop2:=heap_next hp(n2w 96))in *.
assert(Fr3:table_heap_frame e mid hp stop2).
{ constructor;[exact(proj1 PtrE)|exact(proj1 PtrsM)|destruct OrdM as(_ & _ & _ & _ & _ & Aln & _);exact Aln|change(w2n hp<=w2n stop2<=scratchStart);destruct OrdM as(_ & HiStop & _);lia|
exact(tail_key_check_sound _ _ _ _ _ _ _ Ce(proj1 wrapper_allocation_keys)Steps1)|exact(tail_key_check_sound _ _ _ _ _ _ _ Ce(proj2 wrapper_allocation_keys)Steps1)|
now rewrite(proj2 Mm),(proj2 Me')|rewrite(reached_be _ _ _ _ Rw),(reached_be _ _ _ _ Re);reflexivity|exact KeepMid]. }
pose proof Fr3 as[_ HmidP AlM SpM _ _ _ _ _].
assert(GlO:globals o=globals mid)by exact(eq_trans(f_equal snd Gen:globals o=globals en)(f_equal snd Gw:globals en=globals mid)).
assert(MemO:memory o=memory mid)by exact(eq_trans(f_equal fst Gen:memory o=memory en)(f_equal fst Gw:memory en=memory mid)).
assert(Fr4:table_heap_frame mid o stop2 stop2).
{ constructor;[exact HmidP|unfold heap_ptr_at;rewrite GlO;exact HmidP|exact AlM|lia|now rewrite GlO|now rewrite GlO|now rewrite(proj2 Mo),(proj2 Mm)|
rewrite(reached_be _ _ _ _ Ro),(reached_be _ _ _ _ Rw);reflexivity|intros a _;now rewrite MemO]. }
assert(KeysT:forall key,List.In key(map strlit ["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals o)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply andb_true_iff in Checks as[_ Open].
exact(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock o)) t _ (proj1 Mo) Run). }
assert(Fr5:table_heap_frame o t stop2 stop2).
{ constructor;[unfold heap_ptr_at;rewrite GlO;exact HmidP|unfold heap_ptr_at;rewrite KeysT by(cbn;tauto);rewrite GlO;exact HmidP|exact AlM|lia|
apply KeysT;cbn;tauto|apply KeysT;cbn;tauto|now rewrite(proj2 Mt),(proj2 Mo)|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|
intros a Ha;apply KeepT;pose proof SpM as(_ & HL);change(w2n heap_limit)with scratchStart in HL;lia]. }
pose proof(frame_message_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gsc Fr2)as Ge.
pose proof(frame_message_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ge Fr3)as Gm.
pose proof(frame_message_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gm Fr4)as Go.
pose proof(frame_message_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Go Fr5)as Gt.
assert(Ws2:FLOOKUP(globals e)(strlit "ws")=FLOOKUP(globals sc)(strlit "ws"))by now rewrite GlE.
assert(Ws3:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals e)(strlit "ws"))
by exact(tail_key_check_sound _ _ _ _ _ _ _ Ce wrapper_path_keeps_ws Steps1).
assert(Ws4:FLOOKUP(globals o)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws"))by now rewrite GlO.
assert(Ws5:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals o)(strlit "ws")).
{ exact(full_globals_sound (strlit "ws") _ (preserves_key_sound (strlit "ws") 10) frame_open_body open_keeps_ws (set_locals ls(dec_clock o)) t _ (proj1 Mo) Run). }
pose proof Gsc as(hp1 & old1 & fresh1 & warm1 & HpS & _ & _ & BT & TF & FM & MF & FH & _).
assert(hp1=hp)by(unfold heap_ptr_at in HpS;rewrite(proj1 Ptr)in HpS;injection HpS as E0;exact(eq_sym E0)).
subst hp1.
assert(Tx1:w2n tx<=w2n hp)by lia.
assert(Tx2:w2n tx<=w2n stop2)by lia.
assert(TxB:w2n bs<=w2n tx)by lia.
destruct(placed_cache_frame sc e hp hp tx bs world item Fr2 Tx1 Ws2 Cached Pl0 TxB)as(C2 & Pl2).
destruct(placed_cache_frame e mid hp stop2 tx bs world item Fr3 Tx1 Ws3 C2 Pl2 TxB)as(C3 & Pl3).
destruct(placed_cache_frame mid o stop2 stop2 tx bs world item Fr4 Tx2 Ws4 C3 Pl3 TxB)as(C4 & Pl4).
destruct(placed_cache_frame o t stop2 stop2 tx bs world item Fr5 Tx2 Ws5 C4 Pl4 TxB)as(C5 & Pl5).
subst p.
assert(Fp:sys_child_facts(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg bs te tab ak)by exact Ft.
destruct(opened_root_layout input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt)as(Pk & Lay).
assert(Bd:forall i,i=152 \/i=160 ->w2n(load_table(memory o)msg i)+32<=scratchStart).
{ pose proof Fo as(_ & (_ & G152) & (_ & G160) & _);unfold gas_cell in G152,G160.
intros i[->| ->];unfold load_table;[rewrite G152|rewrite G160];cbn[theWord];lia. }
pose proof Fo as(_ & (_ & G152) & _).
destruct(opened_message_access_handles input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt msg tab Mf Msg G152 Bd)as(Hw & L176 & _ & _).
assert(LinksP:child_message_links(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))child msg).
{ split;[|exact L176].
destruct Hw as(tb & _ & H168 & H152);unfold load_table;unfold gas_cell in H168,H152;change(memory(set_var(strlit "child")(ValWord child)(set_locals(locals o)t)))with(memory t);rewrite H168,H152;reflexivity. }
exists fence,first,te,tab,ak;split;[exact Fp|split;[exact WLow|split;[exact WGap|]]].
split;[exact Lay|split;[exact Pk|split;[exact L112|split;[exact Hw|split;[exact LinksP|]]]]].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|split;[exact OriginCache|split;[exact C5|split;[exact Pl5|split;[exact Gap0|split;[exact Gt|split;[exact Gaps|]]]]]]].
assert(KeepAll:forall a,w2n a+8<=w2n hp ->memory t a=memory sc a).
{ intros a Fa;assert(Fb:w2n a+8<=w2n stop2)by lia.
exact(eq_trans(table_older_words _ _ _ _ Fr5 a Fb)(eq_trans(table_older_words _ _ _ _ Fr4 a Fb)(eq_trans(table_older_words _ _ _ _ Fr3 a Fa)(table_older_words _ _ _ _ Fr2 a Fa)))). }
split;[|split;[intros a Fit;apply KeepAll;lia|split;[
unfold gas_cell;apply KeepAll;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|]]].
{ intros kb Low.
pose proof(prefix_table_heap_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(PrefixSc kb Low)Fr2 Ws2)as K2.
pose proof(prefix_table_heap_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 Fr3 Ws3)as K3.
pose proof(prefix_table_heap_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 Fr4 Ws4)as K4.
pose proof(prefix_table_heap_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 Fr5 Ws5)as K5.
exact(cache_prefix_data world item kb bs pl rows n bo arr tx log builder msg fence first t
(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))
(fun _ _=>eq_refl) eq_refl eq_refl eq_refl (fun _ _=>eq_refl) K5). }
split;[|split;[destruct S152 as(_ & S152);destruct Slot152 as(_ & S1);rewrite S152 in S1;injection S1 as E0;exact E0|
split;[pose proof Gsc as(? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & T0 & _);exact T0|split]]].
2:{ intros address Old1.
refine(empty_rollback_fields_older_frame sc t bs pl rows n bo arr tx log builder hp address
(message_group_block_rows sc bs pl rows n bo arr tx log builder msg fence first _ (fun _ _ O=>O) Gsc)
(proj1 Ptr) ltac:(rewrite(proj2 Mt),(proj2 Ms);reflexivity) KeepAll _ Old1).
intros key I;assert(Ks:List.In key storage_globals)by(cbn in I|-*;tauto).
pose proof open_keeps_journal as Checks;rewrite List.forallb_forall in Checks.
rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body(Checks key I)(set_locals ls(dec_clock o)) t _ (proj1 Mo) Run).
change(FLOOKUP(globals o)key=FLOOKUP(globals sc)key);rewrite GlO,<-GlE.
exact(prefix_keeps_key key(payment_alloc_keys key Ks)e mid route_site hp fp sp Ce PtrE Ord Steps1). }
2:{ intros Older.
pose proof Fr5 as[_ HpT _ _ _ _ _ _ _].
assert(ByteT:be t=be sc).
{ transitivity(be o);[exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
rewrite(reached_be _ _ _ _ Ro),(reached_be _ _ _ _ Rc);reflexivity. }
apply(caller_table_links_data t (set_var(strlit "child")(ValWord child)(set_locals(locals o)t)) eq_refl eq_refl eq_refl).
refine(older_caller_links sc t bs pl rows n bo arr tx log builder
(message_group_block_rows sc bs pl rows n bo arr tx log builder msg fence first _ (fun _ _ O=>O) Gsc)
(message_group_block_rows t bs pl rows n bo arr tx log builder msg fence first _ (fun _ _ O=>O) Gt)
hp stop2 (proj1 Ptr) HpT ltac:(lia) ltac:(rewrite(proj2 Mt),(proj2 Ms);reflexivity) ByteT _ Older).
intros h a H0 _ Fit;unfold heap_ptr_at in H0;rewrite(proj1 Ptr)in H0;injection H0 as <-;exact(KeepAll a Fit). }
intros dir floor area Scan;exists hp,stop2;split;[lia|split;[exact SpanM|]].
set(regions:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
assert(Catalog_keys:forall key,List.In key [strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals mid)key=FLOOKUP(globals e)key /\FLOOKUP(globals t)key=FLOOKUP(globals o)key).
{ intros key I;split.
- pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(prefix_keeps_key key(Reflected key ltac:(cbn in I|-*;tauto))e mid route_site hp fp sp Ce PtrE Ord Steps1).
- pose proof open_keeps_catalog as Checks;rewrite List.forallb_forall in Checks.
exact(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body(Checks key I)(set_locals ls(dec_clock o)) t _ (proj1 Mo) Run). }
pose proof(Catalog_keys _ (or_introl eq_refl))as(Am & At');pose proof(Catalog_keys _ (or_intror(or_introl eq_refl)))as(Im & It).
destruct(owned_catalog_heap_frame_within sc e hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first area regions
(fun _ _ O=>O) Ms Gsc Scan Fr2 ltac:(now rewrite GlE) ltac:(now rewrite GlE))as(We & Se).
pose proof(reserve_message_buffer e mid bs tx msg fence first hp stop2 regions We (proj1 PtrE) HmidP AlM ltac:(lia)
(tail_key_check_sound _ _ _ _ _ _ _ Ce(proj1 wrapper_allocation_keys)Steps1)(tail_key_check_sound _ _ _ _ _ _ _ Ce(proj2 wrapper_allocation_keys)Steps1)
ltac:(now rewrite(proj2 Mm),(proj2 Me')) ltac:(rewrite(reached_be _ _ _ _ Rw),(reached_be _ _ _ _ Re);reflexivity) KeepMid)as Wm.
destruct(owned_catalog_heap_frame_within e mid hp stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area regions
(fun _ _ O=>O) Me' We Se Fr3 Am Im)as(_ & Sm).
set(owns:=add_interval regions hp stop2)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len O;now left).
destruct(owned_catalog_heap_frame_within mid o stop2 stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns
Cover Mm Wm Sm Fr4 ltac:(now rewrite GlO) ltac:(now rewrite GlO))as(Wo & So).
destruct(owned_catalog_heap_frame_within o t stop2 stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns
Cover Mo Wo So Fr5 At' It)as(Wt & St).
split;[exact Wt|].
exact(withdrawal_catalog_within_same_frame t (set_var(strlit "child")(ValWord child)(set_locals(locals o)t))
bs pl rows n bo arr tx log buf cell dir floor area eq_refl St).
Qed.

Theorem prefix_cache_open input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start process_launch_tail x ->
exists p s o child (t:state 64 HostMemory.HostMemory) msg,reached QG.entry_call start process_child_tail p /\evaluate(preparation,p)=(None,s) /\clock x<=clock s /\
(exists z,evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w) /\
reached QG.entry_call start root_open o /\has_word o(strlit "msg")msg /\p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\
((exists w,reached QG.entry_call start create_route w /\has_word w(strlit "msg")msg) \/
(exists sc m,reached QG.entry_call start invoke_message sc /\has_word sc(strlit "m")m) \/
(exists sc,reached QG.entry_call start system_route sc /\has_word sc(strlit "m")msg /\clock p<=clock sc /\reached system_route sc process_child_tail p /\
forall sys,reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_route sc ->
lower<=clock sc ->lower<=clock t ->
forall bs pl rows n bo arr cell,prior_withdrawal_catalog sys bo arr pl rows n bs cell ->entry_cache start sys bs arr ->
w2n bs+80<=w2n(block_key_address bs) ->
exists fence first te tab ak,sys_child_facts p msg bs te tab ak /\w2n msg+176<=w2n tab /\w2n tab+88<=w2n ak /\
opened_child_layout p child /\captured_frame_packet p child /\gas_cell p child 112=Word msg /\
message_warm_handle p child msg /\child_message_links p child msg /\
exists tx log buf,w2n(block_key_address bs)+64<=w2n tx /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,witness_cache_after_workspaces start world /\live_cache sys world item /\
witness_storage_cache p tx world item /\cache_placed p world bs /\
(forall b len,instance_segments item b len ->
(w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) /\
segment_apart log journal_bytes b len /\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
active_message_tables p bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_record_gaps bs tx msg item /\
(forall kb,w2n kb+32<=w2n world ->
cache_prefix p world item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first) /\
(forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) /\gas_cell p msg 24=gas_cell sc msg 24 /\
(forall dir floor area,withdrawal_catalog_within sc bs pl rows n bo arr tx log buf cell dir floor area ->
exists packet stop,w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
message_tables_owning p bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
withdrawal_catalog_within p bs pl rows n bo arr tx log buf cell dir floor area) /\tab=first /\FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\
(forall address,empty_rollback_fields sc tx log address ->empty_rollback_fields p tx log address) /\
(caller_table_links sc ->caller_table_links p))).
Proof.
intros D start U P At.
destruct(prefix_cache_open_exact input ctxt s0 k x lower D U P At)as(p & s & o & child & t & msg & Rp & Prep & Tx & Snapshot & Ro & Msg & Ep & Cases).
exists p,s,o,child,t,msg;do 7(split;[assumption|]).
destruct Cases as[Cre|[Ord|Sys]];[left;exact(created_launch_call _ _ _ _ Cre)|right;left;exact(ordinary_launch_call _ _ _ _ Ord)|right;right;exact Sys].
Qed.
End QU9.

Module Qaua.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qaw QkF QkM QhU QxF QY QiQ Qsd Qbg QAE QaD QQ QaR Qd2 Qet Qk0 Qab Qbz Qh7 Qfa QJ Qac Qag QW2 Q4B Qco QeO Qaa QN Qad Qbk Qdo.
Import Base.
Import words.
Import Qav Qak Qab Q4B QarW QhK.
Import Qaw QkF QkM QhU Qb6 QxF Qas Qjr QY QT QiQ Qap Qbg QAE QaL QaR Qvi Qa6 QRZ Qet Qk0 Qai Qaf QJ Qc9 Qac Qco Qcn QeO Qaa QN Qar QG Qaz Qad Qbs Qae Qdo.
Import QU QaC Qaj QaI QaN QaF QgK QtW Qca Qbz QaY QW2 Qbk QuC QapS QZ QgN QQ Qd2 Qsd Qh7 QgT QSI QasC Qasi Qasj Qatf.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem prepared_launch_cache input ctxt s0 k sys s post z x snap lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
evaluate(snapshot_store,z)=(None,x) ->memory_globals z=memory_globals post ->has_word z(strlit "snapshot")snap ->
reached QG.entry_call start process_launch_tail x ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
let builder:=BuilderKeyBuffer buf in
let owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s tx ws item ->cache_placed s ws bs ->
(forall b len,instance_segments item b len ->w2n b+len<=w2n bs \/w2n(block_key_address bs)+64<=w2n b) ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
message_tables_owning x bs tx msg fence first owns /\witness_storage_cache x tx ws item /\cache_placed x ws bs.
Proof.
intros D start Sys Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached process_child_tail s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
 
assert(Ready:message_tables_owning post bs tx msg fence first owns /\witness_storage_cache post tx ws item /\cache_placed post ws bs).
{ assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->memory_globals post=memory_globals finish ->
message_tables_owning finish bs tx msg fence first owns ->witness_storage_cache finish tx ws item ->cache_placed finish ws bs ->
message_tables_owning post bs tx msg fence first owns /\witness_storage_cache post tx ws item /\cache_placed post ws bs).
{ intros finish Domain Byte Eq G C Pl.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
assert(Dom:memaddrs post=memaddrs finish)by now rewrite Dp,Domain.
assert(B:be post=be finish)by now rewrite Bp,Byte.
split;[exact(owned_message_same_data finish post bs pl rows n bo arr tx log builder msg fence first owns
(fun _ _ O=>or_introl O) G Eq Dom B)|].
destruct G as(h & _ & _ & _ & _ & _ & _ & BT & _).
refine(cache_heap_words finish post tx bs ws item C Pl ltac:(lia) Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(source_work_total statement_steps preparation s)as(work & W).
destruct(normal_preparation_mapped_trace s post work (proj1 Ms) Prep W)as[(Data & _)|(depth & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
- exact(Step s eq_refl eq_refl Data (message_cache_ownership s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0) Cache Place).
- pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:gas_cell depth child 112=panSem.Word msg)by(unfold gas_cell;now rewrite Mem).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(scalar_frame_access depth child 112 Md Record);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch false depth finish child msg te v (proj1 Md) Ev Dom K Te Zero Call)
as(dispatch & ended & val & Here & Frame & Eval & End).
pose proof(reached_trans _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(reached_trans _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(reached_trans _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold heap_ptr_at;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(QW2.placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia) Ws Cache Place ltac:(lia))as(Cdis & Pd).
pose proof(prefix_table_heap_frame s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix0 Fr Ws)as Next.
pose proof(frame_message_tables s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(message_cache_ownership dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
assert(Args:system_recipient_inputs dispatch msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Dt).
assert(Handle:message_warm_handle dispatch child msg)by(unfold message_warm_handle,gas_cell in *;now rewrite G,Dt).
assert(Slot:leaf_table_slot dispatch child 112 msg)
by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Mc);apply(scalar_frame_access dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) U P RootPrep ltac:(lia) Layout At Entry Here).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(dispatch_body,dispatch)))).
{ pose proof(reached_return_time _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
destruct(dispatch_return_cache_local input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log buf msg fence first ws item
D Sys Site Prior Saved Done Cells Record Slot Handle Args Bs Work Cdis Pd Away Own Order Floor Ord Eval)as(Ge & Ce & Qe).
destruct(evaluate_invariants _ _ _ _ Eval)as(De & _ & Be & _).
refine(Step ended _ _ _ Ge Ce Qe).
+ now rewrite De,D1.
+ now rewrite Be,Byte.
+ rewrite Data;exact(f_equal memory_globals End:memory_globals(state_frame finish)=memory_globals(state_frame ended)). }
 
destruct Ready as(Tables & Cached & Pl).
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(preparation_record_bounds input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec & Cur & Bottom & Room).
pose proof(normal_preparation_keys s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(stored_word _ _ _ _ _ _ Ea Ew Store)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gs).
assert(Gl:globals x=globals post)by now rewrite Gs.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
assert(Dom:memaddrs x=memaddrs post)by now rewrite(proj2 Mx),Dp,(proj2 Ms).
assert(Byte:be x=be post)by(rewrite Bp,(reached_byte_order _ _ _ _ Launch),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Words:forall a,w2n a+8<=w2n hp ->memory x a=memory post a).
{ intros a Bound;rewrite<-Mz;apply Keep;intro Eq;subst a.
rewrite frame_slot_offset in Bound by lia;change(w2n heap_limit)with scratchStart in Hi;lia. }
split.
- refine(owned_message_tables_frame post x bs tx msg fence first owns hp hp Tables Hp _ Al (conj(N.le_refl _)Hi) _ _ Dom Byte Words).
+ unfold heap_ptr_at;now rewrite Gl.
+ now rewrite Gl.
+ now rewrite Gl.
- refine(cache_heap_words post x tx bs ws item Cached Pl ltac:(lia) Dom Byte _ _).
+ now rewrite Gl.
+ intros;apply Words;lia.
Qed.
End Qaua.

Module QO9.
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
Import Qaw QkF QhU QT QZ QbM QaK Qak Qmn QbS QVs QQ QaR QuC Qab Qai QasA QfA QXO QJ Qac QapS Qco Qapx Qcn Qaa QN QG Qjt Qad Qdo.
Import Base Classical.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QkF QhU QEf Q2B Qas QY Qdl QaK QaE QaR Qa6 QdF Qai QfA QJ Qac Qkf QpP Qas2 Qco QeB QN Q4c Qam Qar QG Qdo.
Import Qao Qbx QQ QgN Qcn Qey Qas1 QasD.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent guest_table.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma started_frame_run {F}(s y:state 64 F):code s=guest_table ->evaluate(start_call,s)=(None,y) ->
exists en mid rv,child_run start_call s(function_body guestFn_frame_start)en /\state_frame en=state_frame s /\
evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\state_frame y=state_frame mid.
Proof.
intros C Run.
destruct(returning_local_call s y None _ _ Run)as(body & ls & rt & v & mid & Ent & Body & Eq & _).
pose proof Ent as(vs & _ & L & _).
assert(Fn:exists ps,FLOOKUP guest_table(strlit "frame_start")=Some(ps,(function_body guestFn_frame_start,One)))
by(eexists;vm_compute;reflexivity).
destruct Fn as(ps & Fn).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as E;subst body.
exists(set_locals ls(dec_clock s)),mid,v;split;[exact(called_run _ _ _ _ _ _ _ Ent)|split;[reflexivity|exact(conj Body Eq)]].
Qed.
 
Theorem quiet_head_cache input ctxt s0 k lower s y head child bs pl rows n bo arr tx log builder msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->message_tables_owning s bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log builder fence first) ->
quiet_system_message s child ->cache_placed s ws bs ->
witness_storage_cache s tx ws item ->
evaluate(start_call,s)=(None,y) ->state_frame head=state_frame y ->
message_tables_owning head bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log builder fence first) /\
witness_storage_cache head tx ws item /\cache_placed head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache StartRun Head.
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map0 Site)as Mx.
destruct(started_frame_run s y(proj1 Mx)StartRun)as(en & mid & rv & Edge & Start & Body & Back).
assert(Entry:reached process_launch_tail s(function_body guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_left_run _ _ _)]|exact Edge]. }
rewrite Back in Head.
destruct(initialized_launch_record input ctxt s0 k lower s child D Prior Saved Site Time Active)
as(rec & Frame & Cur & Floor & Gap).
pose proof Map0 as Map.
pose proof(reached_trans _ _ _ _ _ _ Site Entry)as At.
assert(Empty:empty_word en).
{ exact(installed_frame_words input ctxt s0 k QG.entry_call (function_body guestFn_frame_start)en
(strlit "evm_empty") D At ltac:(cbn;auto)). }
pose proof(f_equal (@globals _ _) Start:globals en=globals s)as Gl.
assert(Ev:active_child en child)by(unfold active_child;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite Start).
pose proof Own as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(quiet_start_keeps_witness_cache en mid child rec rv tx ws item
M Empty Ev Rec Frame Floor Gap Q Bound
(witness_cache_state_frame s en tx ws item Start Cache) Body)as(Cached & _ & Words).
change(message_tables_owning(state_frame head)bs tx msg fence first owns /\
witness_storage_cache(state_frame head)tx ws item /\cache_placed(state_frame head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Ge:message_tables_owning en bs tx msg fence first owns)
by(change(message_tables_owning(state_frame en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite Gl;exact Hp).
split.
- destruct(quiet_start_table_words en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys & Keep).
change(message_tables_owning mid bs tx msg fence first owns).
apply(owned_message_tables_frame en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+ unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact He.
+ lia.
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros a Limit;apply Keep;destruct Frame as(_ & Top & _);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
* intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
* intro Eq;subst a;rewrite frame_slot_offset in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:cache_placed en ws bs)by(change(cache_placed(state_frame en)ws bs);now rewrite Start).
pose proof(witness_cache_state_frame s en tx ws item Start Cache)as Ce.
refine(proj2(cache_heap_words en mid tx bs ws item Ce Pe ltac:(lia) Dom Byte _ (fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.

Theorem quiet_head_storage input ctxt s0 k lower s y head child bs pl rows n bo arr tx log buf msg fence first ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->message_tables_owning s bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) ->
quiet_system_message s child ->cache_placed s ws bs ->
witness_storage_cache s tx ws item ->
evaluate(start_call,s)=(None,y) ->state_frame head=state_frame y ->
sourceBase<=w2n ws ->storage_key_order bs tx ->
cache_record_gaps bs tx msg item ->
(forall b len,instance_segments item b len ->segment_apart log journal_bytes b len) ->
message_tables_owning head bs tx msg fence first (cache_ownership ws item bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first) /\
witness_storage_cache head tx ws item /\cache_placed head ws bs /\
forall address,launch_rollback_seed head tx log address ->
root_structure(initial_frames head) ->beacon_packet_fields head ->
forall ev rec tail,current_chain(initial_frames head)ev rec tail ->
storage_head bs pl rows n bo arr tx log buf msg fence first (initial_frames head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache StartRun Head Base Order Gaps Journal.
destruct(quiet_head_cache input ctxt s0 k lower s y head child bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ws item
D Prior Saved Site Time Active Own Quiet Place Cache StartRun Head)as(Group & Cached & Pl).
split;[exact Group|split;[exact Cached|split;[exact Pl|]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_ & (_ & Slot) & _ & Room & _).
pose proof Pl as(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Before & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(beacon_live_init bs pl rows n bo arr tx log buf address msg fence first (w2n tx) head _
Group (fun _ _ H=>or_introl H) ltac:(lia) Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(system_storage_head head bs pl rows n bo arr tx log buf msg fence first ws item address
Root Fields Group Cached Pl Base Order (fun b len Seg=>proj1(Gaps b len Seg)) Gaps Journal ltac:(lia)
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n tx) head (initial_frames head) eq_refl Live)
ev rec tail Chain).
Qed.
End QO9.

Module QJm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QIJ Qb0 QT QbX Qai QJ Qew Qaa QN QG Qkm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_entry_cache input ctxt s0 k b sys lower bs arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->entry_cache start b bs arr.
Proof.
intros D start U P At Site Time B.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D (reached_trans _ _ _ _ _ _ At Site) Time U P)
as(b0 & hp & world & base & bo & item & At0 & _ & H & _ & Name & Early & Work & Cache & _ & _ & Place & _).
pose proof(unique_beacon_call_state start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as <-.
rewrite B in Name;injection Name as <-.
exists hp,world,item;refine(conj H(conj Work(conj Cache(conj Place _)))).
intros c len Seg;left;exact(Early c len Seg).
Qed.

Lemma cache_catalog_identity {F}(s:state 64 F) bo arr pl rows n bs c bo0 arr0 pl0 rows0 n0 bs0 c0:
prior_withdrawal_catalog s bo arr pl rows n bs c ->prior_withdrawal_catalog s bo0 arr0 pl0 rows0 n0 bs0 c0 ->
bs=bs0 /\arr=arr0.
Proof.
intros ((B & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (O & _ & _ & Fields) & _) & _)
((B0 & _) & (idx0 & h0 & key0 & log0 & hdr0 & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (O0 & _ & _ & Fields0) & _) & _).
rewrite B in B0;injection B0 as <-;rewrite O in O0;injection O0 as <-.
destruct(Fields 56 arr (or_introl eq_refl))as(_ & _ & A).
destruct(Fields0 56 arr0 (or_introl eq_refl))as(_ & _ & A0).
rewrite A in A0;injection A0 as <-;auto.
Qed.
End QJm.

Module QbtP.
Import QaO QbH Qc4 QKn Qaer Qbq QaQE.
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
Import Ql9 Qlf QvE QbX QdK QbN Qas Q5f QDp Qhp QcB Qq4 Qey Qa6R Qa6S Qa1 Qap QbG QG QN QT QJ Qaf QQ Qab Qaa QaA Qai QU Qaz Qac Qak Qav Qn2 Qa6 Qbb Qb7.
Import QoF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qa71 Qlf QbX QdK Qog QbN Qas Qaw Qxr Qby Qa6 Qn2 QbG Qbb QL6 QGP QKn QLA QbH Qhp QcZ Qa0 Qbs QHT QG QN QT QJ Qaf QQ Qab Qaa Qak QaA Qai QU Qaz Qac Qad Qav Qap QpB QaD QY Qaer Qc4 Qbq QaQE.
Import QoF.
Import QLB QFD QH5.
Theorem prefix_system_wrapper_target input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached body sys system_route sc ->lower<=clock sc ->has_word sc(strlit "m")msg ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell sc msg 24=Word target /\memory sc target=memory sys target.
Proof.
intros D start Out Site U P W Time Name S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.

pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(system_prefix_of_route sys sc(proj1 Ms)W)
as(mid & ls & rt & ev & post & Fresh & Ent & Call & Mid & Next & Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in *.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start QcB.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(fresh_call_catalog_indexed_tables start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia) Bs Ix Dir Views Address (proj2 Bound) Buf CellFit KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Catalog).
rename keybuf into buf.
pose proof(fresh_call_prior_withdrawal_catalog start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(ext_entry_target mid ls rt(proj1 Mm) Ent)as(target & Target & Addr).
set(ent:=set_locals ls(dec_clock mid))in *.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & OwnB & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_ & _ & _ & h & dir & parts0 & records0 & zones0 & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before (proj1(proj2(proj2 S))) Fresh);lia. }
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(output_active_catalog_ext_code_observe bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia)) Seen) FreshWord _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(probeHp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish probeHp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime) Seen). }
destruct Observed as(Done & SeenPost).

pose proof(proj1 Done)as(hp1 & os & fs & Ptr & _ & Hi & BsFit & TxFit & _).
assert(ReadyPtr:heap_ptr_at ready hp1)by exact Ptr.
destruct(environment_memory_at_wrapper sys ready sc hp1 Ms Mr ReadyPtr Hi Next Route)as(m & Nm & LowMsg & _ & Keep).
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
destruct(recover_relative_route _ _ _ _ body start sys sc system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M) At W)as(parent & Self & Path).
pose proof(system_body_same_entry sys parent (proj1 Ms) Self)as <-.
assert(TargetSc:has_word sc(strlit "target")target).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Origin. }
pose proof(system_message_target_binding start sc msg target lower M Base Full U P Time Name TargetSc)as AddressSlot.

exists target;split;[exact Origin|split;[exact Lo|split;[exact Near|split;[exact AddressSlot|]]]].
rewrite Keep by lia;exact SeenPost.
Qed.
End QbtP.

Module QcER.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY Qca Qsd Qps QaHo QaWq QQ QaR Qd2 Qet Qk0 Qab QaN Qbz Qfa QJ Qag Qaa QN QaF.
Import Qac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma preparation_header_step {F}(s t:state 64 F) child msg te tx:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
evaluate(preparation,s)=(None,t) ->
(forall depth dispatch ended v,reached preparation s depth_prepare depth ->
memory_globals depth=memory_globals s ->reached depth_prepare depth dispatch_body dispatch ->
state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended tx) ->
txh_keep s t tx /\FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M (Rec & Ev & _) Link (Size & _ & Env & Zero) Run Keep.
destruct(source_work_total statement_steps preparation s)as(k & Work).
destruct(normal_preparation_mapped_trace s t k (proj1 M) Run Work)
as[(MG & _)|(depth & finish & rv & j & Code & InData & Body & _ & OutData & _ & _ & At)].
{ injection MG as Mem Gl;split;[exact(txh_mem s t tx Mem)|now rewrite Gl]. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
split.
- destruct(empty_depth_finished_dispatch false depth finish child msg te rv Code Ed Dom L E Z Body)
as(en & last & v & Site & Init & Call & End).
assert(Data:memory_globals en=memory_globals s)
by(unfold memory_globals;rewrite (f_equal (@memory _ _) Init:memory en=memory depth),
(f_equal (@globals _ _) Init:globals en=globals depth),Mem,Gl;reflexivity).
specialize(Keep depth en last v At ltac:(unfold memory_globals;now rewrite Mem,Gl) Site Init Call).
intros a A;rewrite Back,(f_equal (@memory _ _) End:memory finish=memory last),Keep.
+ now rewrite(f_equal fst Data:memory en=memory s).
+ unfold QaHo.journal_header,gas_cell;now rewrite(f_equal fst Data:memory en=memory s).
- assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth child _ Md Rec);
[lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(empty_depth_keeps_journal depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.
End QcER.

Module Qb6h.
Import QaO QbH Qc4 QKn Qaer Qbq QaQE.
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


Import Ql9 QvE Q5f QDp QcB Qq4 Qey Qa6R Qa6S Qa1 Qb7.


Import Qah Qcbc Qrt Qdn QfE Qbr QeD.
Import Qa71 Qlf QbX QdK Qog QbN Qas Qaw Qxr Qby Qa6 Qn2 QbG Qbb QL6 QGP QKn QLA QbH Qhp QcZ Qa0 Qbs QHT QG QT Qaf Qak QaA Qai QU Qaz Qad Qav Qap QpB QaD Qaer Qc4 Qbq QaQE.
Import QoF.
Import Q42 Qcbd QaE Qcg QaS QaJ QZ Qam.
Import QY Qca Qsd Qps QaHo QaWq QQ QaR Qd2 Qet Qk0 Qab QaN Qbz Qfa QJ Qag Qaa QN QaF.
Import Qac.
Import QbQ6 Qb8 Qcba Qb3e QbL4 Qdi QayB Q0N QbtP Qac9 QcER.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qa71 Qlf QbX QdK Qog QbN Qas Qaw Qxr Qby Qa6 Qn2 QbG Qbb QL6 QGP QKn QLA QbH Qhp QcZ Qa0 Qbs QHT QG QN QT QJ Qaf QQ Qab Qaa Qak QaA Qai QU Qaz Qac Qad Qav Qap QpB QaD QY Qaer Qc4 Qbq QaQE.
Import QoF.
Import QLB QFD QH5.
Local Example system_constructor_rollback_globals:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma preparation_keeps_count {F}(s t:state 64 F) child msg te:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
evaluate(preparation,s)=(None,t) ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M (Rec & Ev & _) Link (Size & _ & Env & Zero) Run.
destruct(source_work_total statement_steps preparation s)as(k & Work).
destruct(normal_preparation_mapped_trace s t k (proj1 M) Run Work)
as[(MG & _)|(depth & finish & rv & j & Code & InData & Body & _ & OutData & _ & _ & At)].
{ injection MG as Mem Gl;now rewrite Gl. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth child _ Md Rec);
[lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(empty_depth_keeps_journal depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.

 
Theorem prefix_rollback_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached body sys system_route sc ->lower<=clock sc ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log address,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\empty_rollback_fields sc tx log address.
Proof.
intros D start Out Site U P W Time S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.

pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(system_prefix_of_route sys sc(proj1 Ms)W)
as(mid & ls & rt & ev & post & Fresh & Ent & Call & Mid & Next & Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in *.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start QcB.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(fresh_call_catalog_indexed_tables start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia) Bs Ix Dir Views Address (proj2 Bound) Buf CellFit KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Catalog).
rename keybuf into buf.
pose proof(fresh_call_prior_withdrawal_catalog start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(ext_entry_target mid ls rt(proj1 Mm) Ent)as(target & Target & Addr).
set(ent:=set_locals ls(dec_clock mid))in *.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & OwnB & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_ & _ & _ & h & dir & parts0 & records0 & zones0 & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before (proj1(proj2(proj2 S))) Fresh);lia. }
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(output_active_catalog_ext_code_observe bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia)) Seen) FreshWord _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(probeHp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish probeHp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime) Seen). }
destruct Observed as(Done & SeenPost).

assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(ext_code_keeps_journal_count ent post _ (proj1 Mm) Call).
exact(fresh_discard_resets_count sys mid (path_code _ _ (proj1 M) _ _ At) Fresh). }
pose proof Group as(groupHeap & groupOld & groupFresh & _ & _ & _ & GroupOrder & _ & _ & TxName & _).
destruct(fresh_record_geometry start sys mid M Base FreshSite Fresh)as(tx0 & stop & _ & Begin & Tname & _ & _ & _ & Rows0).
rewrite TxName in Tname;injection Tname as <-.
destruct(initialized_transaction_storage_directory start sys mid M Base FreshSite Fresh)
as(key0 & tx0 & endp & log0 & outer0 & _ & _ & _ & _ & LogOrder & _ & _ & (Tname & _ & _ & _ & _ & _ & J0 & Cap0 & _) & _).
rewrite TxName in Tname;injection Tname as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(run_keeps_key _ _ Fixed (_,sys)(path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key(strlit "journal") after_init_name QcB.fresh_tx_call=true) _ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as <-.
assert(Cap:FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity))).
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity))).
rewrite(ext_code_keeps_rollback_globals ent post _ (strlit "journal_cap") (proj1 Mm) Call ltac:(cbn;tauto));exact Cap0. }
assert(Jr:FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(ext_code_keeps_rollback_globals ent post _ (strlit "journal") (proj1 Mm) Call ltac:(cbn;tauto));exact Jmid. }
pose proof(external_code_fresh_rollback_fields bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out (reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P ltac:(lia) ltac:(rewrite Begin;lia)
(records_ignore_locals mid ent tx _ stop tx_rows eq_refl Rows0) Call PostTime)as Headers.
destruct(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(TablesR & _).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof TablesR as(hr & oldr & freshr & Ptr & A & Hi & BsFit & TxFit & _).
destruct(environment_memory_at_wrapper sys ready sc hr Ms Mr Ptr Hi Next Route)
as(msg & Name & LowMsg & _ & Keep).
assert(Dom:memaddrs sc=memaddrs ready)by exact(reached_domain _ _ _ _ From).
assert(Js:forall key,List.In key [journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Checks key In)Route). }
assert(TsSc:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx)).
{ pose proof system_constructor_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Reflected(strlit "ts") ltac:(cbn;tauto))Route).
pose proof TablesR as(? & ? & ? & _ & _ & _ & _ & _ & _ & T0 & _);exact T0. }
assert(R0:exists address,empty_rollback_fields ready tx log address).
{ destruct(Headers 3%nat (Build_record_table 32 20 24 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(address & Pos & Slot & _ & Count).
exists address;refine(conj Pos(conj LogOrder(conj Zero(conj Jr(conj Cap(conj Slot(conj Count _))))))).
intros off [<-|[<-|[<-|[<-|[]]]]].
- destruct(Headers 1%nat (Build_record_table 16 20 24 32) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
- destruct(Headers 2%nat (Build_record_table 24 52 56 32) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
- destruct(Headers 5%nat (Build_record_table 48 32 32 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
- destruct(Headers 7%nat (Build_record_table 64 52 56 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1). }
destruct R0 as(address & R0);exists tx,log,address;split;[exact JournalName|split;[exact TsSc|]].
exact(empty_rollback_fields_older_frame ready sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hr address TablesR Ptr Dom Keep Js R0).
Qed.
End Qb6h.

Module Qa3n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qdu QbN Qog Qhn QbI QaA Qb7 QbG Qa3 Qas Qlf Qbwd Qyc QbDh QY QT QU Qav Qap QbU Qak Qa1 QaD QQ QpH Qab Qai Qbd QbQ Qhy Qwb QJ QaY Qac Qey QfB Qaa QN Qam Qmk Qar QG Qaz QaJ Qbe QaS Qau QpB QwN Qlq QtO.
Import QrE QaMS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem history_mark_before {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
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
pose proof(withdrawal_catalog_within_same_frame s en bs pl rows n bo arr tx log buf cell directory floor area Same Catalog)as Ce.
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
destruct(active_record_set en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Keep).
split;[exact Tables|split].
- apply(withdrawal_catalog_within_same_frame last (set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor area eq_refl).
refine(proj1(withdrawal_catalog_owned_record_set_within en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v (fun _ _=>False) area
Ge Ce Cell Buf Key Member De M Tab K V Fit _ ltac:(intros;contradiction) ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction) Eval)).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.

Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N)(area:word64->N->Prop).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition history_active {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_catalog_within s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma history_active_at_frame {F}(s t:state 64 F):state_frame t=state_frame s ->history_active s ->history_active t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_catalog_within_same_frame s t bs pl rows count bo arr tx log buf cell directory floor area Frame Catalog).
Qed.
Local Abbreviation AtFrame := history_active_at_frame.

Theorem history_active_optional_account_observe {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
mapped s ->history_active s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->history_active en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->history_active last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->history_active t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->history_active x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->history_active y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(history_mark_before x y bs pl rows count bo arr tx log buf cell directory floor area block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
split;[exact(conj New Final)|apply(Preserve x y);[|exact SeenX]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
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

Theorem output_history_active_optional_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out opt s ->
history_active s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->history_active en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->history_active t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(history_active_optional_account_observe s t addr rv observe Preserve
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
- exact(returning_catalog_witness_within input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor area
nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem output_history_active_account_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
history_active s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->history_active en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->history_active t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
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
destruct(output_history_active_optional_observe
input ctxt s0 k out en z addr lower v observe D Out FullHere (AtFrame s en eq_refl W) CatalogFloor Front Lo Hi eq_refl U P
Preserve (Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At)) Get TimeZ)as(Z & SeenZ).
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
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & Keys).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
split.
- apply(AtFrame mid t Result).
exact(active_catalog_older_frame_within b mid hp top bs pl rows count bo arr tx log buf cell directory floor area
(path_mapped _ _ _ _ M Root) (proj1 B)(proj2 B) Hp Stop Al Span Domain Byte (fun a _ H=>Keep a H) Keys).
- apply(Frames mid t Result).
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.

Local Abbreviation code_body := (function_body guestFn_get_code).
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Theorem output_history_active_ext_code_observe input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
history_active s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->history_active en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->history_active t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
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
destruct(output_history_active_account_observe
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P Preserve (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as Before.
pose proof(reached_trans _ _ _ _ _ _ Site CodeSite)as Full.
pose proof(output_active_catalog_get_code_within input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out Full (proj1 Before)(proj2 Before) CodeRun)as Done.
pose proof(proj2(output_active_catalog_get_code_and_words bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out Full
(conj(proj1 Before)(withdrawal_catalog_within_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Before))) CodeRun))as Words.
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.

End ActiveAccountLookup.
End Qa3n.

Module QbYL.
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
Import Ql9 QvE Q5f QDp QcB Qq4 Qey Qa6R Qa6S Qa1 Qb7.

Import Qa71 Qlf QbX QdK Qog QbN Qas Qaw Qxr Qby Qa6 Qn2 QbG Qbb QL6 QGP QKn QLA QbH Qhp QcZ Qa0 Qbs QHT QG QN QT QJ Qaf QQ Qab Qaa Qak QaA Qai QU Qaz Qac Qad Qav Qap QpB QaD QY Qaer Qc4 Qbq QaQE.
Import QoF.
Import Q42 Qj1 Qa3n.
Import QrE QaMS.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Theorem history_after_external_code input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:
history_read_seed sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock ready /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within ready bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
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
assert(FreshSite:reached QG.entry_call start QcB.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
pose proof(history_fresh_catalog start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea
M Base FreshSite U P ltac:(lia) Fresh S Group Catalog)as Before.
assert(FreshWord:memory mid target=memory sys target).
{ apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S))) Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(output_history_active_ext_code_observe bs pl rows n bo arr tx log buf cell directory floor (plan tx) CellFit BufFit ltac:(lia) KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(history_active_at_frame bs pl rows n bo arr tx log buf cell directory floor (plan tx) mid ent eq_refl (conj Group Before))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia)) Seen) FreshWord _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish hp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime) Seen). }
destruct Observed as(Done & SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n sponge_frontier<=w2n bs)by lia.
assert(Order:storage_key_order bs tx)by(unfold storage_key_order;lia).
destruct(history_active_at_frame bs pl rows n bo arr tx log buf cell directory floor (plan tx) post ready eq_refl Done)as(Tables & Final).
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

Theorem history_wrapper_limit input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:
history_read_seed sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_within wrapper bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(history_after_external_code input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & JournalName & Ready & Ext & Exit & Cl & _ &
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
pose proof(QHT.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Reflected key In)Route). }
destruct(active_catalog_older_frame_within ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(plan tx) Mr Group Catalog Ptr Hn Aln ltac:(lia) Dom Byte (fun a _ H=>Keep a H) Keys)as(WGroup & WCatalog).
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
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End QbYL.

Module Qcfm.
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




Import Q42 Qj1 Qa3n.
Import QrE QaMS.
Import QaO.
Import Ql9 QvE Q5f QDp QcB Qq4 Qey Qa6R Qa6S Qa1 Qb7.

Import Qa71 Qlf QbX QdK Qog QbN Qas Qaw Qxr Qby Qa6 Qn2 QbG Qbb QL6 QGP QKn QLA QbH Qhp QcZ Qa0 Qbs QHT QG QN QT QJ Qaf QQ Qab Qaa Qak QaA Qai QU Qaz Qac Qad Qav Qap QpB QaD QY Qaer Qc4 Qbq QaQE.
Import QoF.
Import QLB QFD QH5.
Import QbtP QbYL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

 
Theorem prefix_reads_wrapper input ctxt s0 k out sys sc lower bs pl rows n bo arr cell plan:
history_read_seed sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached body sys system_route sc ->lower<=clock sc ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log buf directory floor,
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
w2n(block_key_address bs)+64<=w2n arr+128 /\
active_block_transaction_tables sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within sc bs pl rows n bo arr tx log buf cell directory floor(plan tx).
Proof.
intros SeedArea D start Out Site U P W Time S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.

pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(system_prefix_of_route sys sc(proj1 Ms)W)
as(mid & ls & rt & ev & post & Fresh & Ent & Call & Mid & Next & Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in *.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start QcB.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(fresh_call_catalog_indexed_tables start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia) Bs Ix Dir Views Address (proj2 Bound) Buf CellFit KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Catalog).
rename keybuf into buf.
pose proof(fresh_call_prior_withdrawal_catalog start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(ext_entry_target mid ls rt(proj1 Mm) Ent)as(target & Target & Addr).
set(ent:=set_locals ls(dec_clock mid))in *.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & OwnB & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_ & _ & _ & h & dir & parts0 & records0 & zones0 & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before (proj1(proj2(proj2 S))) Fresh);lia. }
pose proof(history_fresh_catalog start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea
M Base FreshSite U P Before Fresh S Group Catalog)as Early.
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(output_history_active_ext_code_observe bs pl rows n bo arr tx log buf cell directory floor (plan tx) CellFit KeyFit ltac:(lia) KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(history_active_at_frame bs pl rows n bo arr tx log buf cell directory floor (plan tx) mid ent eq_refl (conj Group Early))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia)) Seen) FreshWord _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(probeHp & os & fs & Hp & _ & High & BsFit & TxFit & _).
exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish probeHp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime) Seen). }
destruct Observed as(Done & _).
destruct(history_active_at_frame bs pl rows n bo arr tx log buf cell directory floor (plan tx) post ready eq_refl Done)as(TablesR & Final).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof TablesR as(hr & oldr & freshr & Ptr & A & Hi & BsFit & TxFit & _).
destruct(environment_memory_at_wrapper sys ready sc hr Ms Mr Ptr Hi Next Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start sc next M Base Full Hn)as Aln.
destruct(initialized_warm_pair input ctxt s0 k sc msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs sc=memaddrs ready)by exact(reached_domain _ _ _ _ From).
pose proof(QHT.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Reflected key In)Route). }
destruct(active_catalog_older_frame_within ready sc hr next bs pl rows n bo arr tx log buf cell directory floor
(plan tx) Mr TablesR Final Ptr Hn Aln ltac:(lia) Dom Byte (fun a _ H=>Keep a H) Keys)as(WGroup & WCatalog).
exists tx,log,buf,directory,floor.
split;[exact JournalName|split;[exact Buf|split;[lia|split;[unfold storage_key_order;lia|]]]].
split;[lia|split;[lia|split;[exact Align|split;[lia|split;[lia|exact(conj WGroup WCatalog)]]]]].
Qed.
End Qcfm.

Module QbJl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import panLang.
Import Qdu QbN Qog Qaw QbI QaA Qb7 QbG Qa3 Qas QY QT QU QOF QJs QOq Qj3 Qav Qap QZ Qaq QbU Qak QQ Q80 Qa6 Qg0 QuC QGJ Qa2 QpH Qx2 QazU Qab QaNl Qai Qfa Qbd QbQ QJ Qac QrE QaMS Qco Qey QfB Qaa QN Qam Qmk Qar QG Qaz QaJ Qad Qcr Qbe QaS QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem returning_delegation_fee_catalog_within {F}(s t:state 64 F) child fee bs pl rows n bo arr tx log buf cell directory floor area:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
evaluate(fee_for fee,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & Globals & Words).
pose proof G as(hp & old & fresh & Ptr & A & Limit & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(active_catalog_older_frame_within s t hp hp bs pl rows n bo arr tx log buf cell directory floor area
M G C Ptr Top A (conj(N.le_refl _)Limit) Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem owned_catalog_message_record_set_within {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret area:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor area ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor area /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,heap_ptr_at s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Ready:instance_group s hp owns(old++fresh))
by(eapply same_table_members;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h regular(os++fs) ->
forall item,List.In item(os++fs) ->apart_from owns item).
{ intros h os fs P Bl Tr All item I.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ destruct block.
- exact(owned_message_record_set s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(owned_message_record_set s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(withdrawal_catalog_owned_record_set_within s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns area Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.

Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.

Definition catalog_message_within area(s:state 64 F):=
message_tables_owning s bs tx msg fence first owns /\
withdrawal_catalog_within s bs pl rows count bo arr tx log buf cell directory floor area.

Lemma catalog_message_within_at_frame area(s t:state 64 F):
state_frame t=state_frame s ->catalog_message_within area s ->catalog_message_within area t.
Proof.
intros Frame (Tables & C);split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(withdrawal_catalog_within_same_frame s t bs pl rows count bo arr tx log buf cell directory floor area Frame C).
Qed.

Theorem owned_catalog_mark_transaction_within area(s t:state 64 F) addr:
mapped s ->catalog_message_within area s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->catalog_message_within area t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_within_at_frame area s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_within ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_within_at_frame area fin t Exit(conj Warm Final)).
Qed.

Theorem owned_catalog_mark_block_within area(s t:state 64 F) addr ret:
mapped s ->catalog_message_within area s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->catalog_message_within area t.
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_within_at_frame area s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_within ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)
as(Warm & Final & _).
exact(catalog_message_within_at_frame area fin t Exit(conj Warm Final)).
Qed.

End CatalogMessageMarks.

Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Theorem owned_catalog_optional_account_within area(s t:state 64 F) addr rv:
mapped s ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
exact(owned_catalog_optional_observer owns (catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(catalog_message_within_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(owned_catalog_mark_transaction_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)
(owned_catalog_mark_block_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)
s t addr rv).
Qed.

End OwnedAccountLookup.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

Theorem system_owned_catalog_optional_within input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
refine(owned_catalog_optional_account_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area
s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_within input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
area nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.

Theorem system_owned_catalog_account_within input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in *.
pose proof(@catalog_message_within_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:Catalog z).
{ apply(system_owned_catalog_optional_within input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit KeyFit D Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(AtFrame mid t (eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_within b mid hp top bs pl rows count bo arr tx log buf cell directory floor area
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.

Theorem system_owned_catalog_ext_code_within input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in *.
pose proof(@catalog_message_within_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(system_owned_catalog_account_within input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(output_active_catalog_get_code_within input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_within_same_frame post t bs pl rows count bo arr tx log buf cell directory floor area
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QbJl.

Module QcES.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q3U Qa6M QbL0 Q80 Qco Qaw QbN Qas QdK Qcw QhT Qde QgF QjV QpB Qd9 Qdq QiJ QNl QbV Qa2 Qa3 Qbd QaS QbU Qbe Qar QaX QbI Qam Qad Qae QaD QOF Qg4 Qn8 QdT QaP Qah Qby Qac QU QY QN QJ Qaf QQ QG.
Import QrE Qlg QbHo.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem warm_message_retains_regions {F}(s t:state 64 F) child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx) ->
w2n tx<=w2n tab ->
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx).
Proof.
intros Cover G (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in *.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(warm_message_table s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
split;[exact Updated|].
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(state_frame setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:allocated_through(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact Hp|lia]. }
destruct(setter_keeps_frontier (w2n hp) setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C & P).
exact(run_keeps_key _ _ C (delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,contained_word b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(warm_message_observes_segment s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(warm_message_retains_peers s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & os & fs & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Active:active_block_transaction_tables s bs pl rows n bo arr tx log builder)
by(exact(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:instance_group s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item (in_or_app _ _ _ (or_introl In)))as(R & A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q (in_or_app _ _ _ (or_introl R)) (in_or_app _ _ _ (or_introl Q)) Ne). }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->table_address r<>tab).
{ destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(gas_cell s msg 152=Word(table_address selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite (map_app table_address pre) in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2 (map table_address(old++fresh)++map table_address pre)
(map table_address post)(table_address selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h & oq & fq & H & _ & _ & BoundsBs & BoundsTx & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(table_groups_data_frame s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a (in_or_app _ _ _ (or_introl In)) (OldPeers r In) Seg C))
as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(directory_piece_bounds s hp directory segments records zones Dir b len D)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads b len D));lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:instance_ready t top item).
{ pose proof Ready as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item) _ Content (proj1 Span) W eq_refl Domain Byte).
intros b len a S C;destruct(table_contents_segments _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1(proj1(proj2 Reads) item Index Ready b len S));lia|exact C]. }
exists top,segments,records,zones;split.
- exact(catalog_directory_piece_frame s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _ (or_introl eq_refl)) DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ intros high post fresh' H' B' T' G';unfold heap_ptr_at in H';unfold heap_ptr_at in Top.
rewrite Top in H';injection H' as <-.
destruct(record_groups_agree t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+ split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(catalog_reads_within_frame s t hp top directory segments segments records zones (bounded_reads area tx) item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End QcES.

Module QbTb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import words alignment.
Import panSem panProps.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import QbN Qog Qaw QbI QbG QxF Qby Qas Qbzy QY QT Qah Qca QiQ QU QapW QOF QahV Qaqt QbEf QbLZ QJs Qpl QR1 Qpy Quc Qav Q3k Qcdr QbiB Qbn QaDI Qcm QarA QZp QauC Qap QZ Qaq Qjq Qak QaHo QaWq QbiA QHT QaD QQ Q80 Qa6 QkC Qx2 QbXX Qab QaNl Qai Qbz Qh7 Qfa QXO Qakp QJ QaY Qac Qco QFa Qaa QN Qam QhK Qar QG QuU Qaz QaJ QaIF Qa1E Qad Qbe Qbs QaS QbHo Q3U QbL0 QbM6.
Import Qlg QpB.
Import QbJl QaMS QcES QrE.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

 
Theorem finished_warming_catalog_headers_history {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_within copied bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_within warmed bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(active_catalog_older_frame_within copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(bounded_reads area tx) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before & Kept).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(returning_delegation_fee_catalog_within s t child fee bs pl rows n bo arr tx log buf cell directory floor
(bounded_reads area tx) Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_ & _ & Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(tx_below_child s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|
exact(tx_below_child s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before & Kept).
split;[exact(proj2(warm_message_retains_regions s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write))|].
destruct(warm_message_table s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_ & _ & Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j & tb & Ij & Gj & Ca).
destruct(warm_message_retains_peers s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)
as(hq & oq & fq & wq & Hq & Blq & Trq & Wmq & Grq & NDq & Peer).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fq r Trq Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(row_binding_member s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))
as(xs' & w0 & ys' & Eq' & ((_ & Gw) & _)).
change(gas_cell s msg 152=Word(table_address w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(table_address q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(nodup_app_disjoint _ _ (table_address q) NDq).
+ rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+ rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.

Definition dispatch_copy_headers_history {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\(forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\state_frame t=state_frame ended /\
has_word gate(strlit "msg")msg /\leaf_table_slot gate msg 152 first /\
message_tables_owning gate bs tx msg fence first owns /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\
((raised=false /\delegation_exit gate ended gate false rv /\
active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within gate bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx))
\/ exists end_arm key stop copied last,
reached delegation_guard_tail gate dispatch_copy_rest copied /\(forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) /\
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within copied bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
leaf_table_slot copied msg 152 first /\message_warm_handle copied child msg /\delegation_exit gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\
state_frame last=state_frame fin /\has_word warmed(strlit "daddr")key /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_within warmed bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).

Theorem dispatch_through_delegation_copy_headers_history {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->frame_record child ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->leaf_table_slot s msg 152 first ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome raised rv,t) ->
dispatch_copy_headers_history s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold dispatch_copy_headers_history.
change(evaluate(code_resume_tail,s)=(preparation_outcome raised rv,t))in Run.
assert(Guard:exists gate ended,reached code_resume_tail s delegation_guard_tail gate /\
has_word gate(strlit "msg")msg /\state_frame gate=state_frame s /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\state_frame t=state_frame ended).
{ destruct raised;[eapply exceptional_delegation_guard|eapply returning_delegation_guard];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(active_block_transaction_tables(state_frame gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(withdrawal_catalog_within_same_frame s gate bs pl rows n bo arr tx log buf cell directory floor
(bounded_reads area tx) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a)
by(intros a _;change(memory(state_frame gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(finished_delegated_buffer gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(QHT.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_within gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TF0 & FM0 & MF0 & FH0 & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-;destruct In;lia.
- destruct(header_above_block gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1 & H1 & _ & Hi1).
unfold heap_ptr_at in H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:leaf_table_slot copied child 168 first).
{ split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact WarmCell]. }
refine(finished_warming_catalog_headers_history copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia) _ Tail).
exact(allocated_message_query hp stop owns Al Room).
Qed.

Theorem delegated_code_headers_history input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_within bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(bounded_reads area tx)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_within bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(bounded_reads area tx)post /\
(forall a,contained_word tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_within_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (bounded_reads area tx)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_within input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(bounded_reads area tx)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
assert(TxEf:forall a0,contained_word tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(system_owned_ext_code_headers input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time (conj(proj1 Before)(read_ceiling _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(catalog_message_within_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (bounded_reads area tx)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.

Theorem system_dispatch_recipient_owned_headers_history input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within post bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
leaf_table_slot post msg 152 first /\message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
(message_warm_order s msg ->message_warm_order post msg) /\
(forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:withdrawal_catalog_within ent bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx)).
{ exact(withdrawal_catalog_within_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx)
(eq_trans En Same) C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_within input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (bounded_reads area tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_within_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx) Frame Catalog)|].
assert(TxRecip:forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(system_owned_ext_code_headers input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand (read_ceiling _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)) Base Front (conj CopyFit Query) Addr U P Call Cut)as TxK.
intros a In;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':contained_word tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(state_frame ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:message_warm_order s msg ->message_warm_order post msg).
{ apply warm_frame_slots;intros i RangeI;unfold gas_cell;apply Observed;left.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem normal_dispatch_headers_history input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
dispatch_copy_headers_history post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_within ended bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
txh_keep post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & TxGate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_within ended bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
txh_keep s ended tx).
{ intros s At Tables Catalog Final.
destruct(history_final_dispatch area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(message_tables_owning(state_frame ended)bs tx msg fence first base);now rewrite Frame.
- exact(withdrawal_catalog_within_same_frame last ended bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx)Frame Before).
- intros a H0;change(memory(state_frame ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart /\a<>(msg+n2w 112)%w /\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(tx_below_msg s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low & N1).
destruct(tx_below_msg s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_ & N2);auto.
- destruct(header_msg_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc & Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low & N1 & N2).
exact(final_dispatch_heap_word start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & TxCopied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- destruct(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval)as(T1 & C1 & K1).
exact(conj T1(conj C1(txh_trans post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before & TxWarm).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(delegated_code_headers_history input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & TxDone).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(history_delegated_result area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:txh_keep done_ tail tx).
{ intros a H0.
pose proof(narrow_message_tables done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a (memory done_ a) Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(tx_below_msg done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(header_msg_layout done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(tx_below_child done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(header_child_apart done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm)) as(T1 & C1 & K1);[| |exact Eval|].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_within_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx)Frame AfterCatalog).
+ split;[exact T1|split;[exact C1|]].
exact(txh_trans post gate ended tx Fit TxGate(txh_trans gate copied ended tx Fit TxCopied(txh_trans copied warmed ended tx Fit TxWarm
(txh_trans warmed done_ ended tx Fit TxDone(txh_trans done_ tail ended tx Fit TxTail(txh_trans tail end_arm ended tx Fit(txh_frame tail end_arm tx Frame)K1)))))).
Qed.

Theorem history_dispatch_headers input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(dispatch_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
txh_keep s t tx /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(system_dispatch_recipient_owned_headers_history input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)
as(post & last & value & Post & Continue & Return & Message & _ & New & NewCatalog & FirstPost & HandlePost & WarmPost & _ & TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Post)))as Mp.
pose proof(dispatch_through_delegation_copy_headers_history post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(normal_dispatch_headers_history input ctxt s0 k out sys s t post last lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P
SystemTime Cut Fr Ev Link Run Return Cover Copy)as(_ & BoundEnd & TxEnded).
split;[|exact BoundEnd].
refine(txh_trans s post t tx _ TxRecip TxEnded).
destruct Warm as(h & _ & _ & _ & _ & _ & _ & _ & TF & _ & _ & _).
pose proof(w2n_lt fence);lia.
Qed.
End HistoryHeaderArea.
End QbTb.

Module Qdyf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import panLang.
Import Qdu QbN Qog Qaw QbI QaA Qb7 QbG Qa3 Qas QY QT QU QOF QOq Qj3 Qav Qap QZ Qaq QbU Qak QQ Q80 Qa6 Qg0 QuC QGJ Qa2 QpH Qx2 QazU Qab QaNl Qai Qfa Qbd QbQ QJ Qac QrE QaMS Qco Qey QfB Qaa QN Qam Qmk Qar QG Qaz QaJ Qad Qcr Qbe QaS QbV.
Import QbJl QJs QcEQ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

 
Theorem system_owned_catalog_ext_code_within_local input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_within bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in *.
pose proof(@catalog_message_within_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(system_owned_catalog_account_within input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(output_active_catalog_get_code_within input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words_local input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_within_same_frame post t bs pl rows count bo arr tx log buf cell directory floor area
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qdyf.

Module Qdyg.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbzx Qbwd QpB QJs Qa6 QOq Qfa.
Import QbzB Qx8 Qlf Qn2 Qbv.
Import QbHn Qog Qmk Qey QwU Qav QuC Qbk QbQ QfB.
Import QbzA.
Import Qx2 QazU QbDh Qaw Q80 QGJ QdK Qn3 QnV Qdq Qde Qcw QbN QgF Qd9 Qaz Qb7 QpH QbG Qak Qap Qcc Qai QaA Qaf Qab Qaa.
Import Qb0 QbQ0 QaVv Qe4 Qfk QaO Qbd QbU Qa1.
Import Qas.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Import QdO Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF QXb QbN Qaz.
Import QvX.
Import QbM5 QcBB QclN Qfy QZ Qam Qcbt QbiB QaHo QbHE Qad.
Import QbL2 QbzB QbzA Qx8 QbU Qbd.
Import QbXX.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).
Local Abbreviation getcode:=(function_body guestFn_get_code).

 
Theorem system_owned_ext_code_headers_local input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\forall a,contained_word tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(system_owned_account_headers input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(output_storage_key_binding input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(block_key_address bs))by lia.
assert(BkHi:w2n(block_key_address bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(state_frame t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a0)by(right;destruct In;lia).
exact(active_code_region_operand_tx code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(active_code_headers code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(header_slot_kept code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End Qdyg.

Module QcET.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import words alignment.
Import panSem panProps.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import QbN Qog Qaw QbI QbG QxF Qby Qas Qbzy QY QT Qah Qca QiQ QU QapW QOF QahV Qaqt QbEf QbLZ QJs Qpl QR1 Qpy Quc Qav Q3k Qcdr QbiB Qbn QaDI Qcm QarA QZp QauC Qap QZ Qaq Qjq Qak QaHo QaWq QbiA QHT QaD QQ Q80 Qa6 QkC Qx2 QbXX Qab QaNl Qai Qbz Qh7 Qfa QXO Qakp QJ QaY Qac Qco QFa Qaa QN Qam QhK Qar QG QuU Qaz QaJ QaIF Qa1E Qad Qbe Qbs QaS QbHo Q3U QbL0 QbM6.
Import Qlg QpB.
Import QbJl QaMS QcES QrE.
Import QbTb Qdyf Qdyg.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).

 
Theorem system_dispatch_recipient_owned_headers_history_local input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(dispatch_body,s))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_within post bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
leaf_table_slot post msg 152 first /\message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
(message_warm_order s msg ->message_warm_order post msg) /\
(forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:withdrawal_catalog_within ent bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx)).
{ exact(withdrawal_catalog_within_same_frame s ent bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx)
(eq_trans En Same) C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_within_local input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (bounded_reads area tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_within_same_frame ef post bs pl rows n bo arr tx log buf cell directory floor (bounded_reads area tx) Frame Catalog)|].
assert(TxRecip:forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(system_owned_ext_code_headers_local input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n tx)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand (read_ceiling _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)) Base Front (conj CopyFit Query) Addr U P Call Cut)as TxK.
intros a In;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':contained_word tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(state_frame ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:message_warm_order s msg ->message_warm_order post msg).
{ apply warm_frame_slots;intros i RangeI;unfold gas_cell;apply Observed;left.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.

Theorem delegated_code_headers_history_local input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_within bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(bounded_reads area tx)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_within bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(bounded_reads area tx)post /\
(forall a,contained_word tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_within_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (bounded_reads area tx)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_within_local input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(bounded_reads area tx)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
assert(TxEf:forall a0,contained_word tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(system_owned_ext_code_headers_local input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time (conj(proj1 Before)(read_ceiling _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(catalog_message_within_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (bounded_reads area tx)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.

Theorem normal_dispatch_headers_history_local input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(dispatch_body,dispatch))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
dispatch_copy_headers_history area post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_within ended bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
txh_keep post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & TxGate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_within ended bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) /\
txh_keep s ended tx).
{ intros s At Tables Catalog Final.
destruct(history_final_dispatch area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(message_tables_owning(state_frame ended)bs tx msg fence first base);now rewrite Frame.
- exact(withdrawal_catalog_within_same_frame last ended bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx)Frame Before).
- intros a H0;change(memory(state_frame ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart /\a<>(msg+n2w 112)%w /\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(tx_below_msg s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low & N1).
destruct(tx_below_msg s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_ & N2);auto.
- destruct(header_msg_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc & Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low & N1 & N2).
exact(final_dispatch_heap_word start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & TxCopied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- destruct(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval)as(T1 & C1 & K1).
exact(conj T1(conj C1(txh_trans post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before & TxWarm).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(delegated_code_headers_history_local input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & TxDone).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(history_delegated_result area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:txh_keep done_ tail tx).
{ intros a H0.
pose proof(narrow_message_tables done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a (memory done_ a) Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(tx_below_msg done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(header_msg_layout done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(tx_below_child done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(header_child_apart done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm)) as(T1 & C1 & K1);[| |exact Eval|].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_within_same_frame tail end_arm bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx)Frame AfterCatalog).
+ split;[exact T1|split;[exact C1|]].
exact(txh_trans post gate ended tx Fit TxGate(txh_trans gate copied ended tx Fit TxCopied(txh_trans copied warmed ended tx Fit TxWarm
(txh_trans warmed done_ ended tx Fit TxDone(txh_trans done_ tail ended tx Fit TxTail(txh_trans tail end_arm ended tx Fit(txh_frame tail end_arm tx Frame)K1)))))).
Qed.

Theorem history_dispatch_headers_local input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(dispatch_body,s))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(dispatch_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
message_tables_owning t bs tx msg fence first owns /\txh_keep s t tx /\
withdrawal_catalog_within t bs pl rows n bo arr tx log buf cell directory floor(bounded_reads area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(system_dispatch_recipient_owned_headers_history_local input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)
as(post & last & value & Post & Continue & Return & Message & _ & New & NewCatalog & FirstPost & HandlePost & WarmPost & _ & TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Post)))as Mp.
pose proof(dispatch_through_delegation_copy_headers_history area post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(normal_dispatch_headers_history_local input ctxt s0 k out sys s t post last lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P
SystemTime Cut Fr Ev Link Run Return Cover Copy)as(TablesEnd & BoundEnd & TxEnded).
split;[exact TablesEnd|split;[|exact BoundEnd]].
refine(txh_trans s post t tx _ TxRecip TxEnded).
destruct Warm as(h & _ & _ & _ & _ & _ & _ & _ & TF & _ & _ & _).
pose proof(w2n_lt fence);lia.
Qed.

End HistoryHeaderArea.
End QcET.

Module QbYM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qaw QkF QkM QhU QxF QY QiQ Qsd Qbg QAE QaD QQ QaR Qd2 Qet Qk0 Qab Qbz Qh7 Qfa QJ Qac Qag QW2 Q4B Qco QeO Qaa QN Qad Qbk Qdo.
Import Base.
Import words.
Import Qav Qak Qab Q4B QarW QhK.
Import QkF QkM QhU Qb6 QxF Qjr QY QT QiQ Qap Qbg QAE QaL QaR Qvi Qa6 QRZ Qet Qk0 Qai Qaf QJ Qc9 Qac Qcn QeO Qaa QN Qar QG Qad Qbs Qae Qdo.
Import QU QaC Qaj QaI QaN QaF QgK QtW Qca Qbz QaY QW2 Qbk QuC QapS QZ QgN QQ Qd2 Qsd Qh7 QgT QSI QasC Qasi Qasj Qatf.
Import QbG QrE QbJl Qlg QCZ QbEf QaHo QaWq QbiA QaD QaPm QpB Qby Qas Qco Qaz Qaw QcET.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

 
Theorem prepared_launch_reads input ctxt s0 k out sys s post z x snap lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
evaluate(preparation,s)=(None,post) ->lower<=clock post ->
evaluate(snapshot_store,z)=(None,x) ->memory_globals z=memory_globals post ->has_word z(strlit "snapshot")snap ->
reached QG.entry_call start process_launch_tail x ->
opened_child_layout s child ->gas_cell s child 112=panSem.Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->leaf_table_slot s msg 152 first ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell dir floor(bounded_reads area tx) ->
message_tables_owning x bs tx msg fence first owns /\
withdrawal_catalog_within x bs pl rows n bo arr tx log buf cell dir floor(bounded_reads area tx) /\txh_keep s x tx.
Proof.
intros D start Out Sub Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm Slot0 Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Group Scan.
pose proof(reached_trans _ _ _ _ _ _ Out Sub)as Sys.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached process_child_tail s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
 
assert(Ready:message_tables_owning post bs tx msg fence first owns /\withdrawal_catalog_within post bs pl rows n bo arr tx log buf cell dir floor(bounded_reads area tx) /\txh_keep s post tx).
{ assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->memory_globals post=memory_globals finish ->mapped finish ->
message_tables_owning finish bs tx msg fence first owns ->withdrawal_catalog_within finish bs pl rows n bo arr tx log buf cell dir floor(bounded_reads area tx) ->txh_keep s finish tx ->
message_tables_owning post bs tx msg fence first owns /\withdrawal_catalog_within post bs pl rows n bo arr tx log buf cell dir floor(bounded_reads area tx) /\txh_keep s post tx).
{ intros finish Domain Byte Eq Mf G C Tk.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
assert(Dom:memaddrs post=memaddrs finish)by now rewrite Dp,Domain.
assert(B:be post=be finish)by now rewrite Bp,Byte.
pose proof(f_equal fst Eq:memory post=memory finish)as Em;pose proof(f_equal snd Eq:globals post=globals finish)as Eg.
pose proof G as(h & o1 & f1 & w1 & Hp & Al & Hi & _).
assert(Fr:table_heap_frame finish post h h).
{ constructor;try assumption;try lia;try now rewrite Eg.
- unfold heap_ptr_at;rewrite Eg;exact Hp.
- intros;now rewrite Em. }
destruct(owned_catalog_heap_frame_within finish post h h bs pl rows n bo arr tx log buf cell dir floor msg fence first
(bounded_reads area tx) owns Cover Mf G C Fr ltac:(now rewrite Eg) ltac:(now rewrite Eg))as(Gp & Cp).
split;[exact Gp|split;[exact Cp|]].
intros a Ha;rewrite Em;exact(Tk a Ha). }
destruct(source_work_total statement_steps preparation s)as(work & W).
destruct(normal_preparation_mapped_trace s post work (proj1 Ms) Prep W)as[(Data & _)|(depth & finish & v & j & _ & Entry & Call & _ & Data & _ & _ & At)].
- exact(Step s eq_refl eq_refl Data Ms Group Scan (fun _ _=>eq_refl)).
- pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record & Active & _).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:gas_cell depth child 112=panSem.Word msg)by(unfold gas_cell;now rewrite Mem).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
destruct Env as(_ & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)
by(apply(scalar_frame_access depth child 112 Md Record);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch false depth finish child msg te v (proj1 Md) Ev Dom K Te Zero Call)
as(dispatch & ended & val & Here & Frame & Eval & End).
pose proof(reached_trans _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(reached_trans _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(reached_trans _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & BT & TF & FM & MF & FH & _).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold heap_ptr_at;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
destruct(owned_catalog_heap_frame_within s dispatch hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
(bounded_reads area tx) owns Cover Ms Group Scan Fr ltac:(now rewrite G) ltac:(now rewrite G))as(Own & Bound).
assert(Slot1:leaf_table_slot dispatch msg 152 first)
by(destruct Slot0 as(Dm & Cm);split;[now rewrite D1|unfold gas_cell in *;now rewrite Dt]).
assert(Args:system_recipient_inputs dispatch msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Dt).
assert(Handle:message_warm_handle dispatch child msg)by(unfold message_warm_handle,gas_cell in *;now rewrite G,Dt).
assert(Slot:leaf_table_slot dispatch child 112 msg)
by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Mc);apply(scalar_frame_access dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:dispatch_order dispatch(child+n2w 168)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M
(declaration_base _ _ _ D) U P RootPrep ltac:(lia) Layout At Entry Here).
rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(dispatch_body,dispatch)))).
{ pose proof(reached_return_time _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
assert(EvD:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(rewrite G;exact Active).
assert(KD:gas_cell dispatch child 112=panSem.Word msg)by exact(proj2 Slot).
assert(EndCut:lower<=clock ended)by(rewrite Eval in Done;exact Done).
destruct(history_dispatch_headers_local area input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first owns
D Out (reached_trans _ _ _ _ _ _ Sub Site) Sub Site Done Record EvD KD Args Handle Ord Order Base Front CellFit BufFit KeyEarly ArrEnd
Cover Own Bound Slot1 Prior Saved Eval EndCut)as(Ge & Tx & Ce).
destruct(evaluate_invariants _ _ _ _ Eval)as(De & _ & Be & _).
refine(Step ended _ _ _ (mapped_preserved _ _ _ _ Eval Mc) Ge Ce _).
+ now rewrite De,D1.
+ now rewrite Be,Byte.
+ rewrite Data;exact(f_equal memory_globals End:memory_globals(state_frame finish)=memory_globals(state_frame ended)).
+ intros a Ha;rewrite <-Dt;apply Tx;destruct Ha as[Ha|Ha];[now left|right].
destruct Ha as(j0 & tb & Ij & Gj & Ca);exists j0,tb;split;[exact Ij|split;[unfold gas_cell in *;now rewrite Dt|exact Ca]]. }
 
destruct Ready as(Tables & Reads & Tk).
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(preparation_record_bounds input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec & Cur & Bottom & Room).
pose proof(normal_preparation_keys s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(gas_addr(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply gas_address_eval;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(stored_word _ _ _ _ _ _ Ea Ew Store)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Store)as(_ & Gs).
assert(Gl:globals x=globals post)by now rewrite Gs.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp & _ & Bp & _).
assert(Dom:memaddrs x=memaddrs post)by now rewrite(proj2 Mx),Dp,(proj2 Ms).
assert(Byte:be x=be post)by(rewrite Bp,(reached_byte_order _ _ _ _ Launch),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
assert(Words:forall a,w2n a+8<=w2n hp ->memory x a=memory post a).
{ intros a Bound;rewrite<-Mz;apply Keep;intro Eq;subst a.
rewrite frame_slot_offset in Bound by lia;change(w2n heap_limit)with scratchStart in Hi;lia. }
assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Prep Ms).
assert(Fr:table_heap_frame post x hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
unfold heap_ptr_at;rewrite Gl;exact Hp. }
destruct(owned_catalog_heap_frame_within post x hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
(bounded_reads area tx) owns Cover Mp Tables Reads Fr ltac:(now rewrite Gl) ltac:(now rewrite Gl))as(Gx & Cx).
split;[exact Gx|split;[exact Cx|]].
intros a Ha;rewrite <-(Tk a Ha),<-Mz;apply Keep;intro Eq.
assert(Below:w2n a<scratchStart).
{ destruct Ha as[In|Hd];[exact(proj1(tx_below_msg s bs tx msg fence first owns a 0 Group In ltac:(lia)))|].
pose proof(proj1(header_msg_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Hd));lia. }
subst a;rewrite frame_slot_offset in Below by lia;lia.
Qed.
End QbYM.

Module Qcfn.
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
Import Q8k Qco Qbn Q42 QSA QbX QdK Qaw QbN Qas QmM QFG QxF Qa6 Qso QbB QcZ Qbi QaR Qh5 Qd8 Qcz Qey Qba Qap QbG Qai QaA Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qak Qav QY QZ Qbp QaY QpB QaD.
Import QoF.
Import Q0N Q7m Qac9.
Import Qaes Qaej QeO Qbk QiQ Qet Q9j Qk0 QdR.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem initialized_system_open_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process after last frame msg te tx log buf address fence first,
reached body sys process_body process /\reached process_body process process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
opened_child_layout after frame /\gas_cell after frame 112=Word msg /\empty_message after msg te /\
active_message_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs after msg bs /\message_warm_handle after frame msg /\
empty_rollback_fields after tx log address /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(returning_system_catalog_at_reserved_process_with_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(process & mid & frame & msg & te & wrapper & returned & before & last0 & packet & tx & log & buf & directory & floor & fence & first
& (address & Fields) & _ & Wr & _ & ToProcess & Body & _ & _ & _ & _ & _ & Time & _ & Msg & Empty & Order & Front & _ & _ & _ & _ & Group & Active & Inputs & _).
pose proof(reached_trans _ _ _ _ _ _ Wr ToProcess)as From.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site From))as Root.
assert(U1:unpaired_releases_from QG.entry_call start(lower+1))by(intros p x f args b ls sh Pairs At Call Ent Enough;exact(U p x f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:saved_pair_words QG.entry_call start(lower+1))by(intros tag x sp fp A B;exact(P tag x sp fp A ltac:(lia))).
destruct(active_process_open_rollback_fields input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log (BuilderKeyBuffer buf) address
D U1 P1 Root Msg Empty Group Fields Body Time)
as(after & last & Visit & RunTail & _ & _ & _ & Layout & _ & Link & Env & _ & hp & Post & Fr & _ & Warm).
pose proof(frame_message_tables process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as ActiveAfter.
pose proof(message_before_frame process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as Fit.
exists process,after,last,frame,msg,te,tx,log,buf,address,fence,first.
exact(conj From(conj Visit(conj RunTail(conj Layout(conj Link(conj Env(conj ActiveAfter
(conj(system_recipient_inputs_frame process after msg bs hp hp Inputs Fr Fit)(conj(Warm fence first Active)(conj Post(conj Front Order))))))))))).
Qed.
End Qcfn.

Module Qdyh.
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
Import Qaw QaA QT Qca Q0N Q7K QbM QaK Qak QbHH QaWq Qmn QbS QQ QaR Qab Qai Qbz QfA Qaf QJ QW2 Qbx Qcn QeO Qaa QN Q4c QG Qao Qbs QSY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_seed_from_open input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
reached process_child_tail after process_launch_tail s ->lower<=clock s ->active_child s child ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->quiet_system_message s child ->
reached process_launch_tail s driver head ->
active_message_tables after bs pl rows n bo arr tx log builder msg fence first ->
empty_rollback_fields after tx log address ->txh_keep after s tx ->launch_journal_fields s log ->
launch_rollback_seed head tx log address.
Proof.
intros D start U Saved Sys After At Time Ev Run Quiet Visit Tables Fields Keep Journal.
pose proof(reached_trans _ _ _ _ _ _ After At)as Path.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(seed_from_after after after s bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) address (fun _ _ H=>H)
Tables (message_block_projection _ _ _ _ _ _ _ _ _ _ _ _ _ Tables) Fields (txh_refl after tx) Keep
(reached_domain _ _ _ _ At) Journal)as Seed.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec & Fr & Cur & Floor & Gap).

destruct(launch_tail_start _ _ _ Run)as(next & Call & Tail).
assert(Step:reached process_launch_tail s driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Empty:empty_word s)by exact(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(launch_seed_head s next actual child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.

pose proof(unique_system_driver sys actual head (path_code _ _ (proj1 M) _ _ Sys)
(reached_trans _ _ _ _ _ _ Path Rhead)(reached_trans _ _ _ _ _ _ Path Visit))as Same.
now rewrite <-Same.
Qed.
End Qdyh.

Module Qcp4.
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
Import Parameters.
Import Qaw QbAI Qb6 QbG QY QT Q0N QaEO QZ QaK Qak QaWq QbiA QaO QaL QQ QbAt QaR Qet Qk0 Qab Qai Qfa QgK QZy QfA Qaf Q9M QJ Qag QcER Qdyh Qcn QeO QgT Qaa QN Q4c Qam QSI QG.
Import Qac Qd2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem system_seed_dispatch input ctxt s0 k lower out sys after last s t head child bs pl rows n bo arr tx log builder msg te fence first address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start output_init out ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),last) ->
reached process_child_tail after process_launch_tail s ->lower<=clock s ->active_child s child ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->quiet_system_message s child ->
reached process_launch_tail s driver head ->
opened_child_layout after child ->gas_cell after child 112=Word msg ->empty_message after msg te ->
active_message_tables after bs pl rows n bo arr tx log builder msg fence first ->
empty_rollback_fields after tx log address ->
(forall depth dispatch ended v,reached preparation after depth_prepare depth ->
memory_globals depth=memory_globals after ->reached depth_prepare depth dispatch_body dispatch ->
state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended tx) ->
launch_rollback_seed head tx log address.
Proof.
intros D start U Saved Out To After Done At Time Ev Run Quiet Visit Layout Link Empty Tables Fields Keep.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys After)as Root.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(driver_requires_prepared after head (proj1 Ma)(reached_trans _ _ _ _ _ _ At Visit))as(q & Hit).
destruct(reached_prepared_normal after q (proj1 Ma)Hit)as(post & Prep).
assert(Ready:reached process_child_tail after prepared post).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact Prep].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Ret:evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last)).
{ change(evaluate(Seq Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),last))in Done.
rewrite skip_before_eval,evaluate_eqn in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate,Prep in Done;exact Done. }
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Ret)as(u & fin & Path & Launch & _ & End).
pose proof(unique_system_launch sys u s (path_code _ _ (proj1 M) _ _ Sys)
(reached_trans _ _ _ _ _ _ After Launch)(reached_trans _ _ _ _ _ _ After At))as Same;subst u.
pose proof(reached_trans _ _ _ _ _ _ Root(child_tail_preparation_site after))as Here.
destruct(preparation_record_bounds input ctxt s0 k lower after D U Saved Here
(N.le_trans _ _ _ Time (path_clock_bound _ _ _ _ At)))as(rec & Cur & Bottom & Room).
pose proof(normal_preparation_keys after post (proj1 Ma) Prep (strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Snap & Data).
destruct(snapshot_effect post z rec (path_code _ _ (proj1 Ma) _ _ Ready) Key Snap)as(G & Words).
injection Data as Mt Gt.
destruct(preparation_header_step after post child msg te tx Ma Layout Link Empty Prep Keep)as(K & J).
refine(system_seed_from_open input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address
D U Saved Sys After At Time Ev Run Quiet Visit Tables Fields _ _).
- intros a H;rewrite <-Mt,Words;[exact(K a H)|].
assert(L:w2n a+8<=scratchStart).
{ destruct H as[Cell|Header].
- destruct Tables as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & _).
unfold contained_word in Cell;change(w2n hp<=scratchStart)in Hi;lia.
- exact(proj1(header_msg_layout after bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) a (fun _ _ O=>O) Tables Header)). }
intro Eq;subst a;rewrite frame_slot_offset in L by lia;lia.
- pose proof(reached_trans _ _ _ _ _ _ To After)as A.
destruct(fixed_journal_pair start out s after _ _ (proj1 M) Out(reached_trans _ _ _ _ _ _ A At) A)as(EJ & EC).
destruct Fields as(_ & _ & Zero & Name & Cap & _).
unfold launch_journal_fields;rewrite EJ,EC;split;[rewrite <-Gt,G,J;exact Zero|exact(conj Name Cap)].
Qed.
End Qcp4.

Module QcZ3.
Import QrE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qca Qsd Qps QaHo QaWq QQ QaR Qd2 Qet Qk0 Qab QaN Qbz Qfa QJ Qag Qaa QaF.
Import Qac.
Import Qar QHT Qii QjV Qde Qil QhT QaX Qam Qby Qad Qaf QN QY.
Import Qj1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma history_limit_keys {F}(s t:state 64 F)dir ceiling:
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall hp,heap_ptr_at s hp ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
history_reads_within s dir ceiling ->history_reads_within t dir ceiling.
Proof.
intros M D B G Ac Ix Frame (hp & parts & records & zones & Dir & Pieces & Idx & Lists).
pose proof(proj1 Dir)as H.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite G).
assert(Keep:forall b len,directory_read_piece s hp dir parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len P a (L & R);destruct(directory_piece_bounds _ _ _ _ _ _ Dir b len P)as(_ & _ & End).
apply(Frame hp H);lia. }
exists hp,parts,records,zones;split.
- exact(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M D B Top
(N.le_refl _)(or_introl eq_refl) Ac Keep).
- split.
+ intros b len P;exact(Pieces b len(directory_read_piece_origin s t hp hp dir parts parts records zones Dir Keep b len P)).
+ split;[|exact(resident_reads_frame s t hp dir parts records zones ceiling Lists Keep)].
intros item Name (Lo & Width & Wide & Content) b len P;rewrite Ix in Name.
refine(Idx item Name (conj Lo(conj Width(conj Wide _))) b len P).
refine(table_contents_frame t s hp hp _ _ _ (table_lanes item) _ Content (N.le_refl _) Width eq_refl (eq_sym D)(eq_sym B) _).
intros x n a S (L & R);destruct(table_contents_segments _ _ _ _ _ _ Content Lo Wide x n S)as(_ & _ & End).
symmetry;apply(Frame hp H);lia.
Qed.

Lemma history_limit_prepared {F}(s t:state 64 F) child msg te area:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
evaluate(preparation,s)=(None,t) ->
(forall dir,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->history_reads_within s dir area) ->
(forall depth dispatch ended v,reached preparation s depth_prepare depth ->
memory_globals depth=memory_globals s ->reached depth_prepare depth dispatch_body dispatch ->
state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->
forall dir,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord dir) ->history_reads_within ended dir area) ->
forall dir,FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->history_reads_within t dir area.
Proof.
intros M (Rec & Ev & _) Link (Size & _ & Env & Zero) Run Seed Keep dir Account.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(source_work_total statement_steps preparation s)as(k & Work).
destruct(normal_preparation_mapped_trace s t k (proj1 M) Run Work)
as[(MG & _)|(depth & finish & rv & j & Code & InData & Body & _ & OutData & _ & _ & At)].
{ injection MG as Mem Gl;rewrite Gl in Account.
exact(history_limit_keys s t dir _ M D B ltac:(now rewrite Gl) ltac:(now rewrite Gl) ltac:(now rewrite Gl) (fun _ _ a _=>f_equal(fun m=>m a)Mem)(Seed dir Account)). }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch false depth finish child msg te rv Code Ed Dom L E Z Body)
as(en & last & v & Site & Init & Call & End).
specialize(Keep depth en last v At ltac:(unfold memory_globals;now rewrite Mem,Gl) Site Init Call).
pose proof(path_mapped _ _ _ _ Md Site)as Me.
pose proof(mapped_preserved _ _ _ _ Call Me)as Ml.
assert(G:globals t=globals last)by(rewrite Names;exact(f_equal (@globals _ _) End)).
rewrite G in Account.
refine(history_limit_keys last t dir _ Ml _ _ ltac:(now rewrite G) ltac:(now rewrite G) ltac:(now rewrite G) _ (Keep dir Account)).
- rewrite D.
exact(eq_trans (proj2 M) (eq_sym(proj2 Ml))).
- destruct(evaluate_invariants _ _ _ _ Call)as(_ & _ & Byte & _).
rewrite B,Byte,(f_equal (@be _ _) Init:be en=be depth).
symmetry;exact(QHT.reached_byte_order _ _ _ _ At).
- intros hp H a L0;rewrite Back;exact(f_equal(fun x=>memory x a)End).
Qed.
End QcZ3.

Module QcEU.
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
Import Q8k Qco Qbn Q42 QSA QbX QdK Qaw QbN Qas QmM QFG Qk0 QxF Qa6 Qso QbB QcZ Qbi QaR Qh5 Qd8 Qcz Qey Qba Qap QbG Qai QaA Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qak Qav QY Qbk QZ Qbp QaY QpB QaD.
Import QoF.
Import QbYL Qii Qbns.
Import Qj1 QrE QaPm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem history_process_limit input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx dir plan:
history_read_seed sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_body process ->
FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals process)(strlit "bal_accounts")=Some(ValWord dir) ->
history_reads_within process dir(plan tx).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit Hit Ts Accounts.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(history_wrapper_limit input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & owner & log & buf & directory & floor & fence & first & JournalName &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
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
destruct(returning_wrapper_process_catalog_within wrapper returned bs pl rows n bo arr owner log buf cell directory floor
msg ptr packet (plan owner) Mw Message Region Field Lo G
(withdrawal_catalog_within_same_frame call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C) R)
as(en & mid & frame & hp & top & Seen & _ & _ & _ & Tables & Scan).
assert(en=process)by exact(system_process_unique sys en process (proj1(path_mapped _ _ _ _ M At))
(reached_trans _ _ _ _ _ _ E Seen) Hit).
subst en.
destruct Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & T & _).
rewrite Ts in T;injection T as <-.
destruct Scan as(h & parts & records & zones & Dir & _ & _ & _ & _ & _ & Reads).
pose proof(proj1(proj2 Dir))as Name;rewrite Accounts in Name;injection Name as <-.
exists h,parts,records,zones;auto.
Qed.
End QcEU.

Module QbYN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QbG QxF Qby Qas QY QT QiQ QbX Qav Qbn QZ Qjq Qak QaWq QHT QaD QQ QaR Qd2 QtW Qbba Qx2 Qab Qai Qfa QaUD Qaf Q9M QJ QaY Qac Qag QbTb QeO Qaa QN QhK QG Qa4b Qad Qbk Qbs QPk.
Import QcEU Qii Qj1 QpB.
Import QrE QaPm.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem history_open_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction dir plan:
history_read_seed sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord dir) ->
history_reads_within x dir(plan transaction).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Ac.
pose proof(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
pose proof Warm as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof C as(_ & _ & _ & _ & (_ & Account & _) & _).
pose proof(history_process_limit input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx directory plan SeedArea
D Out Site U P Cut Run S CellFit Body Ts0 Account)as Lim.
pose proof(history_scan_region process bs pl rows n bo arr tx log buf cell directory floor _
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ C) Lim)as Tight.
destruct(process_open_preserves_owned_within input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (plan tx) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs Tight Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.

pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(unique_system_preparation sys x after (path_code _ _ (proj1 Mo) _ _ Site)).
- exact(reached_trans _ _ _ _ _ _ X(child_tail_preparation_site x)).
- exact(reached_trans _ _ _ _ _ _ AtTail(child_tail_preparation_site after)). }
subst x.
pose proof Wa as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
rewrite Ts in Tx;injection Tx as <-.
destruct Ca as(h & parts & records & zones & Dir & _ & _ & _ & _ & _ & Reads).
pose proof(proj1(proj2 Dir))as NameAfter;rewrite Ac in NameAfter;injection NameAfter as <-.
exists h,parts,records,zones;auto.
Qed.
End QbYN.

Module Qad9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QbG QxF Qby Qas QY QT QiQ QbX Qav Qbn QZ Qjq Qak QaWq QHT QaD QQ QaR Qd2 QtW Qbba Qx2 Qab Qai Qfa QaUD Qaf Q9M QJ QaY Qac Qag QbTb QeO Qaa QN QhK QG Qa4b Qad Qbk Qbs QPk.
Import QbYN Qj1 Qii QpB.
Import QrE QbJl QaPm Qlg.
Import Qcw.
Open Scope N_scope.

Lemma unrestricted_seed {F}(s:state 64 F)bo arr pl rows n bs cell:
prior_withdrawal_catalog s bo arr pl rows n bs cell ->
history_read_seed s (bounded_reads (fun _ _=>True)).
Proof.
intros S hp dir H A.
destruct(heap_read_seed s bo arr pl rows n bs cell S hp dir H A)as(h & ps & rs & zs & D & B & I & Lists).
exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(conj(B b len J)Logic.I).
- split;[intros r N R b len J;exact(conj(I r N R b len J)Logic.I)|].
intros ad A0 k;exact(resident_list_enlarge s (heap_reads hp) (bounded_reads (fun _ _=>True)hp) ad _ _
(fun b len P=>conj P Logic.I) (Lists ad A0 k)).
Qed.

Lemma bounded_read_limit {F}(s:state 64 F)dir tx area:
history_reads_within s dir (bounded_reads area tx) ->history_read_limit s dir(w2n tx).
Proof.
intros(h & ps & rs & zs & D & B & I & _);exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(proj1(B b len J)).
- intros r N R b len J;exact(proj1(I r N R b len J)).
Qed.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Theorem history_header_and_area_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v area:
history_read_seed sys (bounded_reads area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
reached preparation x depth_prepare depth ->memory_globals depth=memory_globals x ->
reached depth_prepare depth dispatch_body dispatch ->state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended transaction /\
(forall directory,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord directory) ->
history_reads_within ended directory(bounded_reads area transaction)).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
pose proof(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_before input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.

pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(unique_system_preparation sys x after (path_code _ _ (proj1 Mo) _ _ Site)).
- exact(reached_trans _ _ _ _ _ _ X(child_tail_preparation_site x)).
- exact(reached_trans _ _ _ _ _ _ AtTail(child_tail_preparation_site after)). }
subst x.
pose proof Wa as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
rewrite Ts in Tx;injection Tx as <-.
pose proof Ca as(_ & _ & _ & _ & (_ & Ac & _) & _).
pose proof(history_open_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx directory (bounded_reads area) SeedArea
D Out Site U P Cut Run S CellFit AtTail Ts Ac)as Lim.
pose proof(history_scan_region after bs pl rows n bo arr tx log buf cell directory floor _
(withdrawal_catalog_before_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ca) Lim)as Tight.
pose proof(child_tail_preparation_site after)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Prep (reached_trans _ _ _ _ _ _ Depth DepthDispatch))as Dispatch.
pose proof S as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(DispatchTime:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(reached_return_time _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.

pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->dispatch_order dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(reached_return_time _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(opened_slot_order_at_dispatch start after depth dispatch lower child _ M
(declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))
ltac:(lia) Layout Depth DepthData DepthDispatch).
destruct(frame_record_room child (proj1 Layout))as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168 (N.le_refl _))as SlotOrder.

pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ Prep Depth))as Md.
pose proof(f_equal fst DepthData:memory depth=memory after)as Mem.
pose proof(f_equal snd DepthData:globals depth=globals after)as Globals.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(rewrite Globals;exact(proj1(proj2 Layout))).
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
pose proof Wa as(hp0 & old & fresh & warm & Ptr & Ali & Hi & _).
assert(Top:heap_ptr_at depth hp0)by(unfold heap_ptr_at;now rewrite Globals).
pose proof(reached_domain _ _ _ _ Depth)as Domain.
pose proof(QHT.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame after depth hp0 hp0).
{ constructor;try assumption;try now rewrite Globals.
- exact(conj(N.le_refl _)Hi).
- intros;now rewrite Mem. }
pose proof(owned_catalog_heap_frame_within after depth hp0 hp0 bs pl rows n bo arr tx log buf cell directory floor
msg fence first (bounded_reads area tx) owns Cover Ma Wa Tight Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Globals))as Kept.
destruct(catalog_message_within_at_frame bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(bounded_reads area tx) depth dispatch DispatchFrame Kept)as(WarmE & Bound).
assert(Ready:system_recipient_inputs dispatch msg bs).
{ change(system_recipient_inputs(state_frame dispatch)msg bs);rewrite DispatchFrame;change(system_recipient_inputs depth msg bs).
unfold system_recipient_inputs,gas_cell in Recipient|-*;now rewrite Mem. }
assert(WarmHandle:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite DispatchFrame;change(message_warm_handle depth child msg).
unfold message_warm_handle,gas_cell in Handle|-*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(state_frame dispatch))(strlit "ev")=Some(ValWord child));now rewrite DispatchFrame).
assert(Dl:gas_cell dispatch child 112=Word msg)by(change(gas_cell(state_frame dispatch)child 112=Word msg);now rewrite DispatchFrame).
assert(Slot:leaf_table_slot dispatch msg 152 first).
{ change(leaf_table_slot(state_frame dispatch)msg 152 first);rewrite DispatchFrame.
change(leaf_table_slot depth msg 152 first).
destruct(FirstChild First)as[Dm F'];split;[now rewrite Domain|unfold gas_cell in F'|-*;now rewrite Mem]. }
destruct(history_dispatch_headers area input ctxt s0 k out sys dispatch ended v child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out (reached_trans _ _ _ _ _ _ After Dispatch) Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout) De Dl Ready WarmHandle SlotOrder Order ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
Cover WarmE Bound Slot U P Eval DispatchTime)as(Keep & h & endParts & endRecords & endZones & Dir & _ & _ & _ & _ & _ & Reads).
split;[exact Keep|intros d A].
pose proof(proj1(proj2 Dir))as Account;rewrite A in Account;injection Account as <-.
exists h,endParts,endRecords,endZones;auto.
Qed.

Theorem history_header_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->
reached preparation x depth_prepare depth ->memory_globals depth=memory_globals x ->
reached depth_prepare depth dispatch_body dispatch ->state_frame dispatch=state_frame depth ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return v),ended) ->txh_keep dispatch ended transaction.
Proof.
intros D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
exact(proj1(history_header_and_area_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v
_ (unrestricted_seed sys bo arr pl rows n bs cell S) D Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval)).
Qed.
End Qad9.

Module QcEV.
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
Import Qaw QbG QxF Qas QY QT QiQ QU QbX Qcg Q5W Q15 Qap QZ QaD QaR Qa6 QkC Qet Qk0 Qai Qaej Qaf Q9M QJ QeO Qaa QN QG Qad Qbk QPk.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Theorem history_prepared_order input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x post child m te0 transaction lg buffer edge top:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail x ->
opened_child_layout x child ->gas_cell x child 112=Word m ->empty_message x m te0 ->
system_recipient_inputs x m bs ->message_warm_handle x child m ->
active_message_tables x bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)m edge top ->
storage_key_order bs transaction ->w2n sponge_frontier<=w2n bs ->
evaluate(preparation,x)=(None,post) ->
has_word x(strlit "msg")m /\message_warm_order post m.
Proof.
intros D start Out Site U P Cut Run S CellFit Hit Lay MsgSlot Empty Inputs Handle Group Order Floor Prep.
destruct(system_process_warm input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & frame & msg & te & wrapper & tx & log & buf & address & fence & first & ak & hpP &
Wr & Pr & Body & Time & Msg & Env & Active & W & Fields & S152 & S160 & E1 & E2 & Hp & L1 & L2 & L3).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Wr Pr)))as Root.
assert(U1:unpaired_releases_from QG.entry_call start(lower+1))by(intros p x0 f args b ls sh Pairs At Call Ent Enough;exact(U p x0 f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:saved_pair_words QG.entry_call start(lower+1))by(intros tag x0 sp fp A B;exact(P tag x0 sp fp A ltac:(lia))).
destruct(active_process_open_rollback_fields input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address
D U1 P1 Root Msg Env Active Fields Body Time)
as(after & last & Visit & RunTail & _ & (rec & Cur & Rs & Rd) & (_ & Name) & Layout & _ & Link & _ & _ & hp & Post & Fr & _ & _).
pose proof(frame_message_tables process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp W Fr)as ActiveAfter.
destruct Fr as[Hb Ha _ _ _ _ Dom _ Keep].
assert(Eh:hp=hpP)by(unfold heap_ptr_at in *;rewrite Hp in Hb;injection Hb as E0;exact(eq_sym E0));subst hp.
assert(Slot:forall off t,off+8<=176 ->leaf_table_slot process msg off t ->leaf_table_slot after msg off t).
{ intros off t Lo0(Dm & Cm);split;[rewrite Dom;exact Dm|unfold gas_cell in *;rewrite Keep;[exact Cm|]].
rewrite frame_slot_offset by(pose proof(w2n_lt hpP);lia);lia. }
assert(Root0:forall t,w2n t+88<=w2n hpP ->root_known_empty process t ->root_known_empty after t).
{ intros t Fit0 E0;unfold root_known_empty,gas_cell in *;rewrite Keep;[exact E0|].
rewrite frame_slot_offset by(pose proof(w2n_lt hpP);lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Sys.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Sys)as C.
assert(x=after).
{ apply(unique_system_preparation sys x after C).
- exact(reached_trans _ _ _ _ _ _ Hit(child_tail_preparation_site x)).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Wr (reached_trans _ _ _ _ _ _ Pr Visit))(child_tail_preparation_site after)). }
subst x.
pose proof(proj1(proj2 Lay))as E;rewrite (proj1(proj2 Layout)) in E;injection E as <-.
rewrite Link in MsgSlot;injection MsgSlot as <-.
split;[exact Name|].
pose proof(proj2(Slot 152 first ltac:(lia)S152))as Wa.
pose proof(proj2(Slot 160 ak ltac:(lia)S160))as Wz.
destruct(aa_truncate_at after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top first Group Wa (Root0 first ltac:(lia)E1))
as(h1 & a & H1 & Ta & A & Small).
destruct(ak_truncate_at after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top ak Group Wz (Root0 ak ltac:(lia)E2))
as(h2 & z & H2 & Tz & Z).
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
destruct(prep_prefix_access_tables 152 (or_introl eq_refl) input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg (BuilderKeyBuffer buffer) edge top h1 a D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Ta ltac:(rewrite A;exact Wa) H1 (fun _=>Small) Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepA & _).
destruct(prep_prefix_access_tables 160 (or_intror eq_refl) input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg (BuilderKeyBuffer buffer) edge top h2 z D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Tz ltac:(rewrite Z;exact Wz) H2 ltac:(intros F;discriminate F) Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepZ & _).
change(w2n msg+176<=w2n(theWord(gas_cell post msg 152)) /\w2n(theWord(gas_cell post msg 152))+88<=w2n(theWord(gas_cell post msg 160))).
rewrite KeepA,KeepZ,A,Z;exact(conj L1 L2).
Qed.
End QcEV.

Module QafC.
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
Import QaA Qca Q0N Q7K QbM Qak QbHH Qmn QbS QQ Qab Qbz QW2 Qbx Qao Qbs QSY.
Import Qaw QbAI QbG QxF Qas QY QT Qah QiQ QbX QFx Q15 Qap QaK QaWq Qcfn QbAt QaR Qa6 Qet Qk0 Qai Qfa QZy QfA Qaf Q9M QJ QaY Qag Qcp4 Qcn QeO Qaa QN Q4c QG QPk.
Import Qac Qd2.
Import QZ QgK QcZ3 QbYN Qad9 Qii QbHG Qby Qae Qad.
Import QcEV QkC QU.
Import Qj1 Qlg.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Local Example child_tail_ts:keeps_key (strlit "ts") no_fresh_tx process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.

Local Example catalog_start_keys:
start_key_check(strlit "bal_accounts")=true /\ start_key_check(builder_index_name false)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem history_head_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log dir area:
history_read_seed sys (bounded_reads area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys process_child_tail after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
active_child launch child ->quiet_system_message launch child ->
FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->
reached process_launch_tail launch driver head ->
(forall hp,heap_ptr_at launch hp ->w2n hp<=scratchStart) ->
FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->
history_reads_within head dir(bounded_reads area tx) /\
(forall m,has_word after(strlit "msg")m ->message_warm_order head m).
Proof.
intros SeedArea D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Cap Account.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ M _ _ Sys)as C.
pose proof(path_code _ _ C _ _ Tail)as A.
destruct(initialized_system_open_rollback_fields input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)
as(process & other & last & frame & msg & te & tx0 & log0 & buf & address & fence & first & En & Child & Ret &
Layout & Link & Empty & Tables & Inputs & Handle & Fields & OldFloor & Order).
assert(other=after).
{ apply(unique_system_preparation sys other after C).
- exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ En Child)(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ Tail(child_tail_preparation_site after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec & Cur & Gap).
destruct(child_tail_launch after last _ rec A Cur Ret)as[(r & failed & Fail)|(post & u & z & Prep & Launch & Body & Words & Gl & Dom & Byte)].
{ destruct(driver_requires_prepared after head A (reached_trans _ _ _ _ _ _ At Head))as(q & Hit).
destruct(reached_prepared_normal after q A Hit)as(mid & Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(unique_system_launch sys u launch C (reached_trans _ _ _ _ _ _ Tail Launch) Site)as Same;subst u.
rewrite Call in Body;injection Body as FrameEq _;subst frame.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(proj1(forallb_forall _ _)miss_layout_keys (strlit "ts") ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_ & _ & _ & J0 & _).
rewrite(proj1(fixed_journal_pair start out after sys _ _ M Out(reached_trans _ _ _ _ _ _ To Tail) To)),J in J0.
injection J0 as <-.
assert(Time:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
assert(Map:mapped start)by exact(conj M(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Tail)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(path_mapped _ _ _ _ Map Entry)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower launch child D U1 P1 Entry Time Active)as(r & Fr & Cr & Floor & Bound).
pose proof(normal_preparation_keys after post A Prep (strlit "cur_cont")(or_intror eq_refl))as K.
rewrite Gl,K,Cur in Cr;injection Cr as <-.
assert(Lim:forall d,FLOOKUP(globals post)(strlit "bal_accounts")=Some(ValWord d) ->history_reads_within post d(bounded_reads area tx)).
{ refine(history_limit_prepared after post child msg te (bounded_reads area tx) Ma Layout Link Empty Prep _ _).
- intros d Name;exact(history_open_region input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx d (bounded_reads area) SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Name).
- intros depth dispatch ended v Depth Data Hit SameFrame Eval.
exact(proj2(history_header_and_area_at_open input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx depth dispatch ended v area SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Depth Data Hit SameFrame Eval)). }
assert(Ready:forall d,FLOOKUP(globals launch)(strlit "bal_accounts")=Some(ValWord d) ->history_reads_within launch d(bounded_reads area tx)).
{ intros d Name;rewrite Gl in Name.
refine(history_limit_keys post launch d _ (mapped_preserved _ _ _ _ Prep Ma) Dom Byte
ltac:(now rewrite Gl) ltac:(now rewrite Gl) ltac:(now rewrite Gl) _ (Lim d Name)).
intros hp H a L;assert(Hi:w2n hp<=scratchStart)by(apply Cap;unfold heap_ptr_at;now rewrite Gl).
apply Words;intro E;subst a;rewrite frame_slot_offset in L by(pose proof(w2n_lt child);lia);lia. }
destruct(launch_tail_start _ _ _ Call)as(next & Start & Rest).
assert(Step:reached process_launch_tail launch driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Start]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next launched _ eq_refl Rest)as(back & Drive & ReturnLast).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & retvalue & drvlast & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd Look)as ->.
set(actual:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail launch driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(EmptyL:empty_word launch)by exact(installed_frame_words input ctxt s0 k _ _ launch(strlit "evm_empty")D Entry ltac:(cbn;auto)).
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Ms);apply(scalar_frame_access launch child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
assert(Eq:head=actual).
{ exact(unique_system_driver sys head actual C (reached_trans _ _ _ _ _ _ Site Head)(reached_trans _ _ _ _ _ _ Site Rhead)). }
subst head.
assert(CurL:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl,K,Cur.
destruct(launch_start_low launch next child rec Ms Active CurL Floor Bound Cells EmptyL (or_introl Quiet) Start)as(Low & Heap & _ & Domain & OrderB).
pose proof(launch_start_key launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet (proj1 catalog_start_keys) Start)as Ac.
pose proof(launch_start_key launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet (proj2 catalog_start_keys) Start)as Ix.
change(FLOOKUP(globals next)(strlit "bal_accounts")=Some(ValWord dir))in Account;rewrite Ac in Account.
split.
{ refine(history_limit_keys launch actual dir _ Ms Domain OrderB Heap Ac Ix _ (Ready dir Account)).
intros hp H a L;apply Low;specialize(Cap hp H);lia. }
intros m LocalMsg.
destruct(history_prepared_order input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after post child msg te _ _ buf fence first
D Out To U P Cut Run Prior Cell Tail Layout Link Empty Inputs Handle Tables Order OldFloor Prep)as(Name & Warm).
unfold has_word in Name,LocalMsg;rewrite Name in LocalMsg;injection LocalMsg as <-.
destruct Tables as(hp & os & fs & warms & _ & _ & Hi & _ & _ & _ & Fit & Top & _).
change(w2n heap_limit)with scratchStart in Hi.
refine(message_warm_order_frame post actual msg ltac:(pose proof(w2n_lt hp);lia) _ Warm).
intros a [_ End];change(memory next a=memory post a).
rewrite Low by lia;apply Words;intro E;subst a.
rewrite frame_slot_offset in End by(pose proof(w2n_lt child);lia);lia.
Qed.
End QafC.

Module Qcfo.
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
Import Qaw QkF QhU QT QZ QbM QaK Qak Qmn QbS QVs QQ QaR QuC Qab Qai QasA QfA QXO QJ Qac QapS Qco Qapx Qcn Qaa QN QG Qjt Qad Qdo.
Import Base Classical.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QkF QhU QEf Q2B QY Qdl QaK QaE QaR Qa6 QdF Qai QfA QJ Qac Qkf QpP Qas2 QeB QN Q4c Qam Qar QG Qdo.
Import Qao Qbx QQ QgN Qcn Qey Qas1 QasD.
Import QbG QrE QbJl Qlg QCZ QbEf QaHo QaWq QbiA QaD QaPm QpB Qas Qco Qaz Qaw QcET.
Import Qby Qca Q7K QbM Qmn QbS Qbz QbHG Qbk QafC QO9 QbYM.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent guest_table.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

 
Lemma started_head_low input ctxt s0 k lower s y head child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->quiet_system_message s child ->
evaluate(start_call,s)=(None,y) ->state_frame head=state_frame y ->
forall a,w2n a+8<=scratchStart ->memory head a=memory s a.
Proof.
intros D start Prior Saved Site Time Active Quiet StartRun Head.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec & Fr & Cur & Floor & Bound).
assert(Empty:empty_word s)by exact(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
destruct(launch_start_low s y child rec Ms Active Cur Floor Bound Cells Empty (or_introl Quiet) StartRun)as(Low & Heap & Tables & Domain & Byte).
intros a L;change(memory(state_frame head)a=memory s a);rewrite Head;exact(Low a L).
Qed.

 
Theorem started_head_reads input ctxt s0 k lower s y head child bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->
saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_launch_tail s ->lower<=clock s ->
active_child s child ->quiet_system_message s child ->
evaluate(start_call,s)=(None,y) ->state_frame head=state_frame y ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_within s bs pl rows n bo arr tx log buf cell dir floor area ->
message_tables_owning head bs tx msg fence first owns /\
withdrawal_catalog_within head bs pl rows n bo arr tx log buf cell dir floor area /\
forall a,w2n a+8<=scratchStart ->memory head a=memory s a.
Proof.
intros D start Prior Saved Site Time Active Quiet StartRun Head Cover Own Scan.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec & Fr & Cur & Floor & Bound).
assert(Empty:empty_word s)by exact(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
destruct(launch_start_low s y child rec Ms Active Cur Floor Bound Cells Empty (or_introl Quiet) StartRun)as(Low & Heap & Tables & Domain & Byte).
pose proof(launch_start_key s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity) StartRun:FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))as Ac.
pose proof(launch_start_key s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity) StartRun:FLOOKUP(globals y)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))as Ix.
assert(BsKey:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by exact(launch_start_key s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity) StartRun).
assert(TsKey:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by exact(launch_start_key s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity) StartRun).
pose proof Own as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Fy:table_heap_frame s y hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at in *;now rewrite Heap.
- intros a L;apply Low;change(w2n hp<=scratchStart)in Hi;lia. }
destruct(owned_catalog_heap_frame_within s y hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
area owns Cover Ms Own Scan Fy Ac Ix)as(Gy & Cy).
split;[change(message_tables_owning(state_frame head)bs tx msg fence first owns);rewrite Head;exact Gy|].
split;[exact(withdrawal_catalog_within_same_frame y head bs pl rows n bo arr tx log buf cell dir floor area Head Cy)|].
intros a L;change(memory(state_frame head)a=memory s a);rewrite Head;exact(Low a L).
Qed.
End Qcfo.

Module Qdyi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.

Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QxT Qlu.
Import QN QQ Qa7 QJ Qan QU QaH QoG Qfx Quy QaE Qae Qat QdG Qa9 Qa1 Qhl QcS Qbp Qbl Qag QxU Qhr QkA QlH QdS Qod Qdy Qcj Quj QZ Qjj.
Import alignment.

Import Qdh QbT QlM QeJ QaG QdG Qap.
Import QnR QeK QhH QkR QjB Qau Qaj QhG Qa9 Qbl.
Import QxT QEr Qa3 QvB.
Import Qxc QBz QAu Qvv QwS Qc5 QbE Qaw Qaq Qjq Qax Qbi QB2 QuM QN Qsj Qg0 QaS QaJ Qas Qa6 Qbv QaE.
Open Scope N_scope.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import Qxc QwS Qsj Qp2 Qc8 Qlu QZ Qas Qg0.
Import QF8 QBx QFB QiL Qxp QkA QuM Qa7 QaB QAj QcM QCA QCt QCQ Qhw Qab QBg Qrt QoW.
Import Qac.
Import Qdh Qar Qaw Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA Qfx QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke Qam.
Import QGo Qy5.

Import QaS Qa2 QaD Qd4 Qh6 QoG.
Import QyD Qv6 Qn4 QDh Qia QaG.
Import QDu QxY QAt QlT QlN.
Import Qi4 Qlz.
Import QHj.
Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QGc QCl.
Import QHB QAZ QtD QAw QwI Qwe.
Import QHF QGv QHU.
Import QHZ QAp QHb Qjz.
Import QFE.
Import QGR QHc QHV QBQ QsY QGX QxU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import Qaw Qco Qbk QQ ProtectedGlobal Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qpw QoO QeJ QdG Qa1 QaG Qmv Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3 QaU QaA Qnn Qbo Qdy QbK QoD.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QkS Qbgu QB3 Qa72 QeR Qbl Qel Qbt Qa4 QQ QbK QiL QaE Qbk Qae QXP Qaf ProtectedGlobal QnR.
Import Qb3r QbRk QbeG Qb3q Qbwg QbpY QbsN Q5V QbW0 QKJ QdM QeT.
Import Q9W Q8m QHw Qr7 Qbiz QaAG.
Import QclV.
Import QaY2 Qcyu QbQ8 QbRl QJh Q9l QaA Qgf Qah QjZ.
Import QclW Qtk QRw QarH.
Local Opaque guest_table guestAst evaluate.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.






 


 


 


Section RecordRead3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first /\linked_rows x bs tx msg.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
 


End RecordRead3.
End Qdyi.

Module QbqW.
Import panProps.
Import QcZ QY QaO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qm1 Qbpz QaXv Qnv Qm0 Qnl QhX Qcc Qhc Qap Qac Qd0 Qa5 Qa6 Qaz Qah QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst system_fork_return.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import SourceSemantics.
Import QajG Qhp Qn9 Qbq Qai QbJ QDp Qak Qav.
Lemma system_target_aligned {F}(start owner:state 64 F)cell:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body owner ->has_word owner(strlit "target")cell ->aligned 3 cell.
Proof.
intros M Base Owned Target.
destruct(system_target_origin start owner cell (proj1 M) Owned Target)as(name & Member & Bind).
destruct(system_fork_frame_with_prefix start owner (proj1 M) Owned)
as(entry & final & ret & last & At & Run & Frame & OwnerPath & Code & Prefix).
destruct(returned_fork_target_order start entry final name ret Member M Base At Run)
as(ptr & nib & Name & Nib & Al & Nlo & Sp).
assert(Key:keeps_key name after_fork_routine post_fork=true).
{ destruct sys_heap_checks as(_ & _ & _ & _ & Keys);exact((proj1(forallb_forall _ _))Keys name Member). }
assert(OwnerKey:FLOOKUP(globals last)name=FLOOKUP(globals owner)name).
{ pose proof((proj1(forallb_forall _ _))verify_system_target_allocations name Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
symmetry;exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Key OwnerPath)). }
assert(GlobalEq:globals last=globals final)by exact(f_equal (@globals 64 F) Frame).
rewrite <-GlobalEq,OwnerKey,Bind in Name;injection Name as <-.
exact Al.
Qed.




Import Qdyi Qr7.
End QbqW.

Module Quu.
Import Qjm.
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
Import panLang.
Import Qaw Qcdj Qa3 Qrx Qd0 Qas QY QT QU Qbe7 Qbn Qap QZ Qep QaBv Qaa2 Qapy Qai0 Qdh QFI Qamu QIp Qai Qbd QJ Qac QbL Qu7 QdI Qhz Qaa Qye QNE QaH QaQ QN Qam Qar QG QpS Qh1 Qad QaX Qbe QbV.
Open Scope N_scope.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque evaluate guest_table guestAst.

 
Definition mark_covered {F}(s:state 64 F)bs (tx:word 64)(X:word 64->N->Prop) :=
forall h r,reusable_instance_ready s h r ->gas_cell s bs 72=panSem.Word(table_address r) ->
forall b len,instance_segments r b len ->w2n b<w2n tx ->X b len.

Definition mark_step {F}(s t:state 64 F)bs tx :=
forall X,mark_covered s bs tx X ->mark_covered t bs tx X.

Lemma mark_step_frame {F}(s t:state 64 F)bs tx:
state_frame t=state_frame s ->mark_step s t bs tx.
Proof.
intros E X Prev hp r (Base & Width & Wide & Live) Slot b len Seg Early.
assert(Mem:memory t=memory s)by exact(f_equal (@memory 64 _) E).
refine(Prev hp r (conj Base(conj Width(conj Wide _))) _ b len Seg Early).
- refine(reusable_contents_frame t s hp hp _ _ _ (table_lanes r) _ Live (N.le_refl _) Width eq_refl
(eq_sym(f_equal (@memaddrs 64 _) E)) (eq_sym(f_equal (@be 64 _) E)) _).
intros;now rewrite Mem.
- unfold gas_cell in *;now rewrite Mem in Slot.
Qed.

Lemma reusable_index_segment {F}(s:state 64 F)(hp:word 64)top r q b k:
reusable_instance_ready s top q ->table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
instance_segments q b k ->instance_segments r b k \/w2n hp<=w2n b.
Proof.
intros(_ & _ & _ & Live) Addr [->|Low] Seg;[left;exact Seg|].
destruct Live as(Min & Ak & An & Ao & End & Shape).
destruct Shape as(pos & next & live & slots & ((F0 & N0 & O0) & K0 & K1 & _) & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.

Lemma mark_step_growth {F}(s t:state 64 F)bs tx h top r q:
reusable_instance_ready s h r ->gas_cell s bs 72=panSem.Word(table_address r) ->
reusable_instance_ready t top q ->gas_cell t bs 72=panSem.Word(table_address q) ->
w2n tx<=w2n h ->table_address q=table_address r ->
(q=r \/w2n h<=w2n(array_keys(table_arrays_at q))) ->mark_step s t bs tx.
Proof.
intros R A Q B Low Eq Loc X Prior hp u Ru Slot p len Seg Early.
rewrite B in Slot;injection Slot as Same.
assert(q=u)by exact(reusable_address_unique t top hp q u Q Ru Same).
subst u;destruct(reusable_index_segment t h hp r q p len Ru Eq Loc Seg)as[Old|New];[exact(Prior h r R A p len Old Early)|lia].
Qed.

Theorem storage_mark_step input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret (wanted:word 64->Prop) X(scope:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys index_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X en dir packet) ->
account_scan_workspace en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->
sourceBase<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
index_message_separation en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n /\contained_word b n a) ->
(forall h,heap_ptr_at en h ->w2n bo+72<=w2n h) ->
(forall addr,has_word en(strlit "addr")addr ->indexed_transaction_address en tx addr) ->
scoped_storage_sites start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room ArgKey Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(indexed_storage_workspace_layout en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Name & Size & (Live & CProt) & H & Group & Priv & Dir & Db & AT & Bind & Ready & W & Str & Bound & Buffer & Apart & Ret & RowLow & PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr & slot & ws & item & A & S & Suffix & Alloc & CacheSites & WsLow & WC & (HeadEnd & CacheSeg) & Peer & InitialCache & PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,retained_read_regions bs r b n ->segment_apart b n buf 64).
{ intros b0 size [(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(row_binding_member en bs _ _ account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & _).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(gas_cell en bs 72=Word(table_address q))in Field.
assert(q=r)by(apply(reusable_address_unique en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J) buf 64 b0 size Scratch Seg)as Apart0;unfold segment_apart in *;lia. }
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht & os & fs & ws0 & Ptr & Pal & Lim & BL & TL & MF & Fst & Limit & _).
assert(ht=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en (builder_read_body true)g ->has_word g(strlit "addr")addr ->Tables g ->index_message_separation g msg ->indexed_transaction_address g tx addr ->evaluate(builder_read_body true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg (outer & SlotField & Indexed) Get Time.
exact(proj1(proj1(covered_initialized_storage_getter input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G) U Pair Low Tg Sg Arg SlotField Indexed Owned (fun u h Site=>Suffix u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en (index_record_alloc true)pre ->Tables pre ->heap_ptr_at pre h ->exists Z,(forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n h) /\(forall b n,Z b n ->segment_apart b n buf 64) /\storage_index_live pre h buf Z /\runtime_tables_owning pre bs tx msg fence first owns /\covers_runtime_lookup pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z & B & Diff0 & NewLive & C & Rest);exists Z;exact(conj B(conj Diff0(conj NewLive(conj(proj1 Tb) C)))). }
destruct(scan_row_separation input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret
D Sys At U Pair Ret RowLow Room ltac:(lia) H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia) SepBuf CacheSites
ltac:(lia) ltac:(lia) ltac:(lia) Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)
as(h & q & P & _ & _ & Eq & Loc & Final & _).
exact(mark_step_growth en t bs tx hp h r q (fresh_instance_is_reusable en hp r Ready) (proj2 Bind)
(proj1(proj2(proj2(proj2(proj2(proj2 Final)))))) (proj2(proj1(proj2 Final))) ltac:(lia) Eq Loc).
Qed.

Lemma mark_step_trans {F}(s u t:state 64 F)bs tx:
mark_step s u bs tx ->mark_step u t bs tx ->mark_step s t bs tx.
Proof. intros A B X H;exact(B X(A X H)). Qed.

Lemma mark_step_writer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
covers_runtime_lookup s bs tx msg owns X ->owns_kept X s t ->mark_step s t bs tx.
Proof.
intros((h & os & fs & ws & H & _ & _ & BT & TF & _ & _ & _ & _ & _ & B & T & W & Group & _) &
hp & parts & records & zones & old & fresh & index & _ & _ & Bl & _ & _ & Ready & _) Cover Keep.
specialize(Cover h os fs ws H B T W Group).
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(r & I & (_ & Field) & _).
change(gas_cell s bs 72=panSem.Word(table_address r))in Field.
pose proof(Ready r(in_or_app _ _ _(or_introl I))(or_introl I))as R.
destruct(source_forall2_left _ _ _ B account_index_table ltac:(apply in_or_app;right;now left))
as(other & J & (_ & Nm) & _).
change(gas_cell s bs 72=panSem.Word(table_address other))in Nm.
rewrite Field in Nm;injection Nm as Eq.
assert(Old:gas_cell t bs 72=panSem.Word(table_address r)).
{ rewrite <-Field;unfold gas_cell.
assert(InBs:contained_word bs 80 (bs+n2w 72)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia).
destruct(Cover (bs+n2w 72)%w (or_introl InBs))
as(b & k & A & C);exact(Keep b k _ A C). }
intros Z Prev top q Q Fld b len Seg Early.
rewrite Old in Fld;injection Fld as Addr.
assert(q=r).
{ refine(unchanged_row_header_identity s t hp top r q (fresh_instance_is_reusable s hp r R)
Q (eq_sym Addr) _).
intros a C.
assert(Cell:lookup_layout_cell bs tx msg ((os++fs)++ws) a).
{ right;right;right;exists other,(table_address r),88;split.
- apply in_or_app;left;apply in_or_app;now left.
- exact(conj (or_introl(conj Eq eq_refl)) C). }
destruct(Cover a Cell)as(p & l & A & D).
exact(Keep p l a A D). }
subst q;exact(Prev hp r (fresh_instance_is_reusable s hp r R) Field b len Seg Early).
Qed.
End Quu.

Module Qwv.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qbj Qa3 QY QZ QIp Qa2 Qac QbL Qads QaH QN QKa Qam Qar Qh1 Qamk QaJ QaS QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Definition block_scan_snapshot {F}(s t:state 64 F)bs :=
forall spec,List.In spec block_rows ->forall z h br,instance_ready z h br ->
gas_cell s bs(record_offset spec)=panSem.Word(table_address br) ->
owns_kept(instance_segments br)z s ->
gas_cell t bs(record_offset spec)=panSem.Word(table_address br) /\
owns_kept(instance_segments br)z t.

Lemma block_snapshot_start {F}(s:state 64 F)bs:block_scan_snapshot s s bs.
Proof. intros spec I z h br R Name Keep;exact(conj Name Keep). Qed.

Lemma block_snapshot_frame {F}(s u v:state 64 F)bs:
state_frame v=state_frame u ->block_scan_snapshot s u bs ->block_scan_snapshot s v bs.
Proof.
intros Frame P spec I z h br R Name Keep.
change(gas_cell(state_frame v)bs(record_offset spec)=panSem.Word(table_address br) /\
owns_kept(instance_segments br)z(state_frame v)).
rewrite Frame;exact(P spec I z h br R Name Keep).
Qed.

Lemma block_snapshot_trans {F}(s u v:state 64 F)bs:
block_scan_snapshot s u bs ->block_scan_snapshot u v bs ->block_scan_snapshot s v bs.
Proof.
intros A B spec I z h br R Name Keep.
destruct(A spec I z h br R Name Keep)as(Nm & K).
exact(B spec I z h br R Nm K).
Qed.

Lemma block_snapshot_kept {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
List.NoDup(map table_address((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->owns_kept(scan_kept s bs tx(os++fs))s t ->
block_scan_snapshot s t bs.
Proof.
intros Bl Tl Rd ND Fit Keep spec J z h br R Name Old.
split.
- rewrite(kept_gas_cell s t _ bs 80 (record_offset spec) Keep (or_introl(conj eq_refl eq_refl))
ltac:(pose proof(block_row_offsets spec J);lia) Fit);exact Name.
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix & tail & B & T & ->).
inversion T as[|spec0 mark sl ol Bound Nil];subst;inversion Nil;subst.
destruct(source_forall2_left _ _ _ B spec J)as(q & I & (_ & Stamp) & _).
rewrite Name in Stamp;injection Stamp as Addr.
assert(Incl:List.In q((prefix++[mark])++fs))by(apply in_or_app;left;apply in_or_app;now left).
assert(Head:instance_segments br(table_address br)88)by(left;auto).
pose proof(proj2(instance_span z h br _ _ R Head))as Room.
pose proof(w2n_lt h)as Cap.
assert(W:forall i,i<=80 ->gas_cell s(table_address br)i=gas_cell z(table_address br)i).
{ intros i Low;unfold gas_cell;apply(Old _ _ _ Head).
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Same:br=q).
{ pose proof(read_reusable_instance s hp q(Rd q Incl))as Read.
rewrite <-Addr in Read;unfold read_table_instance,read_table_word in Read.
rewrite !W in Read by lia.
exact(eq_trans(eq_sym(read_reusable_instance z h br(fresh_instance_is_reusable z h br R)))Read). }
subst br;intros b k a Seg Cell;refine(eq_trans (Keep b k a _ Cell)(Old b k a Seg Cell)).
right;right;exists q;split;[exact Incl|split;[|split;[|exact Seg]]].
+ destruct Bound as((_ & M) & _);change(gas_cell s bs 72=panSem.Word(table_address mark))in M.
change(table_address q<>theWord(gas_cell s bs 72));rewrite M.
rewrite <-!List.app_assoc in ND;apply(distinct_parts prefix _ q mark ND I);now left.
+ destruct(source_forall2_left _ _ _ Tl (Build_record_table 40 52 56 8) ltac:(cbn;tauto))
as(codeRow & Ic & (_ & Code) & _).
change(gas_cell s tx 40=panSem.Word(table_address codeRow))in Code.
change(table_address q<>theWord(gas_cell s tx 40));rewrite Code.
rewrite <-List.app_assoc in ND.
apply(distinct_parts (prefix++[mark]) _ q codeRow ND);[apply in_or_app;now left|apply in_or_app;now left].
Qed.
End Qwv.

Module QZ9.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qa3 QY QIp Qa2 Qwv QtZ QNE QN QKa Qar Qamk QaJ QbV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma storage_scan_snapshot {F}(mid s:state 64 F)bs tx sources:
w2n bs+72<dimword 64 ->history_stable_rows mid s bs tx sources ->
block_scan_snapshot mid s bs.
Proof.
intros Fit (h & os & fs & Bl & _ & Ready & _ & Keep) spec J z h0 br R Name Old.
pose proof(eq_trans(kept_gas_cell mid s _ bs 72 (record_offset spec) Keep
(or_introl(conj eq_refl eq_refl))(block_row_offsets spec J)Fit)Name)as Slot.
split;[exact Slot|].
destruct(source_forall2_left _ _ _ Bl spec J)as(cur & InB & (_ & B) & _).
rewrite Slot in B;injection B as Addr.
pose proof(in_or_app os fs cur (or_introl InB))as I.
assert(Same:cur=br).
{ refine(unchanged_row_header_identity z s h0 h br cur (fresh_instance_is_reusable z h0 br R)
(Ready cur I)(eq_sym Addr) _).
intros a C;refine(eq_trans(Keep (table_address br) 88 a _ C)
(Old _ _ a(or_introl(conj eq_refl eq_refl))C)).
right;right;exists cur;split;[exact I|left;auto]. }
subst cur;intros b k a Seg Cell.
exact(eq_trans(Keep b k a(or_intror(or_intror(ex_intro _ br(conj I Seg))))Cell)(Old b k a Seg Cell)).
Qed.
End QZ9.

Module Q0a.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qbj Qa3 QY QZ QIp Qa2 Qac QbL Qads QaH QN QKa Qam Qar Qh1 Qamk QaJ QaS QbV.
Import Quu QZ9 Qa51 QbE QNE.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

 
Lemma mark_step_header {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
List.NoDup(map table_address((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->owns_kept(scan_kept s bs tx(os++fs))s t ->
(forall r,List.In r os ->table_address r=load_table(memory s)bs 72 ->instance_ready s hp r) ->
(forall r,List.In r os ->table_address r<>load_table(memory s)tx 40 ->
forall a,contained_word(table_address r)88 a ->memory t a=memory s a) ->
mark_step s t bs tx.
Proof.
intros Bl Tl Rd ND Fit Keep Fresh Header X Old h row R Field b len Seg Early.
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Stamp) & _).
change(gas_cell s bs 72=panSem.Word(table_address q))in Stamp.
rewrite(kept_gas_cell s t _ bs 80 72 Keep (or_introl(conj eq_refl eq_refl)) ltac:(lia) Fit),Stamp in Field.
injection Field as Addr.
assert(Q:instance_ready s hp q).
{ apply(Fresh q I);change(table_address q=theWord(gas_cell s bs 72));now rewrite Stamp. }
assert(row=q).
{ refine(unchanged_row_header_identity s t hp h q row(fresh_instance_is_reusable s hp q Q)
R (eq_sym Addr) (Header q I _)).
destruct(source_forall2_left _ _ _ Tl (Build_record_table 40 52 56 8) ltac:(cbn;tauto))
as(codeRow & Ic & (_ & Code) & _).
change(gas_cell s tx 40=panSem.Word(table_address codeRow))in Code.
change(table_address q<>theWord(gas_cell s tx 40));rewrite Code.
rewrite <-List.app_assoc in ND.
apply(distinct_parts os _ q codeRow ND I);apply in_or_app;now left. }
subst row;exact(Old hp q (fresh_instance_is_reusable s hp q Q) Stamp b len Seg Early).
Qed.
End Q0a.

Module QKW.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qa9A Qar Qby QbV QbL Qae.

Import QFL Qam Qtp.
Open Scope N_scope.

 
Definition storage_window (dir buf limit:word 64)(keep:word 64->N->Prop) b len :=
w2n dir<=w2n b /\ w2n b+len<=w2n limit /\ segment_apart b len buf 64 /\
forall p k,keep p k ->segment_apart b len p k.

Definition named_storage_window {F}(s:state 64 F) dir buf limit keep :=
forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b len,instance_segments ix b len ->storage_window dir buf limit keep b len.

Lemma storage_window_origin {F}(s t:state 64 F) dir buf limit keep:
storage_index_origin s t ->named_storage_window s dir buf limit keep ->
named_storage_window t dir buf limit keep.
Proof.
intros O W h r H N R;destruct(O h r H N R)as(h0 & P & G & I);exact(W h0 r P G I).
Qed.

Lemma storage_window_span {F}(s:state 64 F)dir buf limit keep:
named_storage_window s dir buf limit keep ->named_storage_index_span s dir limit.
Proof.
intros W h r H N R b len Seg;destruct(W h r H N R b len Seg)as(L & U & _);auto.
Qed.




Lemma storage_window_from_instance {F}(s:state 64 F) dir buf limit keep hp ix:
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->(forall b len,instance_segments ix b len ->storage_window dir buf limit keep b len) ->
named_storage_window s dir buf limit keep.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(reusable_address_unique s hp h ix q (fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.
End QKW.

Module Qcfp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qfy QlN Qby Qas QhT QY QT Qah QakZ QHG QaJq Qbn QZ QQ Qa6 QKW QbE Qa9B Qu7 Qhz QaH Qam Qar Qaz Qtp QasS QaxI Qaun QauV QaEn QaJ Qad QaX Qbe QaS.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Theorem window_code_lookup (reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X Y:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,heap_ptr_at s hp ->reusable_instance_ready s hp r ->gas_cell s tx 40=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
named_storage_window s dir buf tx reserve ->
w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(load_table(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,heap_ptr_at s hp ->heap_ptr_at t top ->storage_region_extension hp top X Y) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership Y t dir packet) /\ storage_index_origin s t /\ named_storage_window t dir buf tx reserve /\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(code_lookup_storage_extension s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & FM & MF & FP & _ & Ts & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,instance_segments q p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qfy.active_key_region) S)as Ap.
unfold segment_apart in *;lia. }
destruct(code_lookup_physical_frame s t hp tx key q rv M H A L Sk ltac:(lia) ltac:(pose proof(w2n_lt fence);lia) Ts Slot Row Safe Run)as(Top & KeptName & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Top as(top & Pt & Al & Grow).
assert(Addr:load_table(memory s)tx 40=table_address q).
{ unfold load_table;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(table_address q))in V;now rewrite V. }
rewrite Addr in RowFloor.
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(body,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Live:instance_ready t top item).
{ pose proof(Span hp item H Named Ready60)as Window.
destruct Ready60 as(Base0 & Wi & Wide & Old).
refine(conj Base0(conj Wi(conj Wide _))).
apply(table_contents_frame s t hp top _ _ _ (table_lanes item)_ Old (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C.
destruct(table_contents_segments _ _ _ _ _ _ Old Base0 Wide b len Seg)as(Lo & Size & End).
destruct(Window b len Seg)as(Left & Right & _);apply(Keep b len a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(reusable_segment_above_address s hp q c k Row Src);left;lia. }
destruct Accounts as(_ & Base & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
split;cycle 1.
{ split;[exact(storage_index_origin_from_row s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(storage_window_from_instance t dir buf tx reserve top item NamedT Live (Span hp item H Named Ready60))|].
unfold load_table;rewrite(Keep tx 72 (tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq & _)& _);destruct Dir as(_ & _ & LD & _);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k (or_intror(conj eq_refl eq_refl)) S).
- unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60 (conj Live Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Pt (proj1 Grow)(or_introl eq_refl) KeptName _).
intros p len Piece a Cell;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low & Width' & End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_ & _ & _ & _ & KeyPart);exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir (Cover hp q H Row (proj2 Slot) c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qcfp.

Module Qdyj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn QbU QaG QIp Quu QdI QNN Qtw Qamf Qbh QbN QaKB Qaw QY QbL QaS Qa2 QZ QaJ QU QaX Qas QaH Qrx QaO1 QVH QQ QG QN Qbd Qbe QbV Qa3 Qar Qam QJ QaQ QQe Qad Qbj QT Qac.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Lemma mark_step_back {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall h r,heap_ptr_at t h ->instance_ready t h r ->gas_cell t bs 72=Word(table_address r) ->
exists hp,heap_ptr_at s hp /\instance_ready s hp r /\gas_cell s bs 72=Word(table_address r)) ->
mark_step s t bs tx.
Proof.
intros(_ & hp & parts & records & zones & old & fresh & index & H & _ & Bl & _ & _ & Ready & _) Back X Prev h r R Name b len Seg Early.
destruct(source_forall2_left _ _ _ Bl account_index_table ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Stamp) & _).
change(gas_cell t bs 72=Word(table_address q))in Stamp.
pose proof(Ready q(in_or_app _ _ _(or_introl I))(or_introl I))as Q.
destruct(Back hp q H Q Stamp)as(h0 & _ & R0 & Slot).
rewrite Name in Stamp;injection Stamp as Addr.
assert(r=q)by exact(reusable_address_unique t h hp r q R
(fresh_instance_is_reusable t hp q Q)Addr).
subst r;exact(Prev h0 q (fresh_instance_is_reusable s h0 q R0) Slot b len Seg Early).
Qed.

Theorem account_key_mark_step {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->mark_step s t bs tx.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov h r Rt Bd.
destruct(index_key_registered_scan_tables s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Plain as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Rest).
assert(Own:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,instance_ready s hp r ->(forall b len,instance_segments r b len ->segment_apart buf 64 b len) ->read_table_instance t(table_address r)=read_table_instance s(table_address r)).
{ intros rr Rdy A;assert(S:instance_segments rr(table_address rr)88)by(left;auto).
pose proof(instance_span s hp rr _ _ Rdy S)as(_ & End);specialize(A _ _ S).
assert(W:forall off,List.In off [0;8;32;40;48;80] ->gas_cell t(table_address rr)off=gas_cell s(table_address rr)off).
{ intros off O;unfold gas_cell;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);unfold segment_apart in A;lia. }
unfold read_table_instance,read_table_word;repeat rewrite W by(cbn;tauto);reflexivity. }
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(gas_cell s bs 72=Word(table_address q))in S.
assert(Kept:gas_cell t bs 72=gas_cell s bs 72)by(unfold gas_cell;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);left;lia).
pose proof(Strong q InQ (or_introl Q))as Live.
rewrite Kept,S in Bd;injection Bd as Id.
assert(Away:forall b len,instance_segments q b len ->segment_apart buf 64 b len)
by(intros b len S0;exact(proj2(proj1 G q InQ) buf 64 b len Own S0)).
assert(E:r=q)by(rewrite <-(read_reusable_instance t h r Rt),<-Id,(Same q Live Away);exact(read_reusable_instance s hp q(fresh_instance_is_reusable s hp q Live))).
subst r;exact(Cov hp q (fresh_instance_is_reusable s hp q Live) S).
Qed.
End Qdyj.

Module Qb6i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbRx QU8 Qacz Qbgx Qaw QlN Qb7 Qtw Qby Qrx QVH QdE QbsL Qas Qn3 Qdq QhT QT Qah QZh QU Qbn Qap QZ Qak QaFq QaKB Qep QQ Qcc Qab Qai ProtectedGlobal QJ QbL QKW QbE Qa9B Qa0m Qu7 Qhz Qcf Qam Qar QG Qtp QasS QaxI QaLY Qaun QauV QxV Qad QaX QbV Qan2 Qe4 Qfk.
Open Scope N_scope.
Import panLang.
Import lemmas.
Import alignment.

Local Abbreviation allocation:=(index_record_alloc false).
Theorem window_account_index_key_indexed_scan (reserve:word 64->N->Prop) {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
X buf 64 ->account_index_tables_covered s bs X ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
named_storage_window s dir buf tx reserve ->evaluate(p,s)=(None,t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X t dir packet) /\storage_index_origin s t /\ named_storage_window t dir buf tx reserve /\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(account_index_key_storage s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(index_key_registered_scan_tables s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact H).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
assert(Ret:instance_ready t hp item).
{ destruct Ready60 as(Base & WidthI & Wide & Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item)_ Live (N.le_refl _) WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named (conj Base(conj WidthI(conj Wide Live))) b len Seg);unfold storage_window,segment_apart in *;unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row s t hp hp item H Named Ready60 ltac:(now rewrite Gl) Ret)|split]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60 (conj Ret Guard));[|now rewrite Gl].
refine(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g (strlit "bal_accounts"))Gl) _).
intros b len Part a C;apply Words.
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb (proj1(proj2(proj2(proj2 Regions)))) b len (or_intror Part))as Away.
unfold contained_word,segment_apart in *;lia.
- apply(storage_window_from_instance t dir buf tx reserve hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold load_table;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & Tx & _).
rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.

Theorem window_account_allocation_indexed_scan (reserve:word 64->N->Prop) {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
X buf 64 ->(forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b len,instance_segments ix b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
index_message_separation s msg ->named_storage_window s dir buf tx reserve ->named_builder_indices_apart s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
storage_index_origin s t /\ named_storage_window t dir buf tx reserve /\named_builder_indices_apart t /\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(account_index_allocation_storage initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(registered_account_index_allocation initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB (registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init) Stable Run)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
set(keep:=fun b len=>storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len \/ instance_segments item b len \/ (b=tx /\len=72)).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & Hp & Al & Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap & os & fs & ws & P & _ & _ & BL & TL & MF & Fst & Limit0 & _).
assert(heap=hp)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs & Tx & Cell & Buf & Key).
assert(Bounds:forall b n0,with_builder_buffer keep buf b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros b n0 [[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0 & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:apart_from(with_builder_buffer keep buf)ix).
{ intros b n0 c k [[Phys|[Seg|TxSeg]]|BufReg] Piece;[|exact(builder_indices_apart_sym _ _ (Pairs hp ix item H Name Named Ready Ready60) b n0 c k Seg Piece)|exact(IXapart _ _ _ _ (or_intror(or_introl TxSeg)) Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir (Cov hp ix H Name Ready c k Piece)(SI c k Piece) b n0 Phys). }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv keep M Base Root H Al ltac:(lia) Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Hit & A & Grow & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run)).
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(allocation,s)(proj1 Ms) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0 & Wi & Wide & Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item)_ Live (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg)) C);specialize(Slab b len Seg);unfold storage_window,segment_apart in *;unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row s t hp top item H Named Ready60 NamedT Ret)|split;[exact(storage_window_from_instance t dir buf tx reserve top item NamedT Ret (Span hp item H Named Ready60))|split]]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir Ms Dom Byte Hit (proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a (or_introl Phys) C).
pose proof(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold contained_word,segment_apart in *;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(reusable_address_unique t h top st item(fresh_instance_is_reusable t h st Rs)(fresh_instance_is_reusable t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=replace_arrays ix arrays).
{ apply(reusable_address_unique t h top ac _ (fresh_instance_is_reusable t h ac Ra)(fresh_instance_is_reusable t top _ New)).
assert(NamedA:FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)))by(rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index) _ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(builder_indices_apart_relocate s t hp top ix item _ Ready60 New eq_refl Origin (Pairs hp ix item H Name Named Ready Ready60)).
- unfold load_table;rewrite(Words tx 72 _ (or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.

Theorem window_account_witness_indexed_scan (reserve:word 64->N->Prop) input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X en dir packet) ->
named_storage_window en dir buf tx reserve ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_with last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X last dir packet) /\ storage_index_origin en last /\ named_storage_window last dir buf tx reserve /\load_table(memory last)tx 40=load_table(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(account_witness_registered_storage input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(account_witness_registered_tables input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro en hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv (proj1 Me) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next & Hn & Grow).
pose proof(proj1 Final)as(other & os & fs & ws & Other & Align & Hi & _).
assert(E:other=next)by(unfold heap_ptr_at in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(run_keeps_key _ _ (proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key) _ _ Run)as Gl.
assert(Lower:catalog_address_floor dir records zones lo)by(destruct Floor as(Lo & Recs & Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(witness_word_kept en last a rv (proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in *;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(builder_index_name true)=Some(ValWord(table_address item))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base & W & Wide & Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame en last hp next _ _ _ (table_lanes item)_ Live (proj1 Grow) W eq_refl Dom Byte).
intros b len a Seg C;destruct(Slab b len Seg)as(LowDir & _);pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD & _);apply Keep;unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(register_independent_storage_index last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame en last hp next dir parts parts records zones Dir Me Dom Byte Hn (proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:storage_index_private_reads en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(storage_private_reads_floor X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(storage_private_reads_bounds X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_ & _ & End).
apply Keep;unfold contained_word in C;lia.
- exact(storage_window_from_instance last dir buf tx reserve next item NamedT Ret (Span hp item H Named Ready60)).
- unfold load_table;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h & os0 & fs0 & ws0 & Ptr & A & Lim & BT & TF & FM & MF & FP & _);
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qb6i.

Module QbTc.
Import Quu Qdyj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import alignment.
Import panLang.
Import Qb3M Qb3N QbRx QU8 Qa4d Qa1W Qa92 QcbA Qavv QaFv QcbB QbMh Qaw QlN Qa2V QbWV Qb3o Qb7 QbG Qa3 Qtw Qby Qrx QVH Qa91 QbsL Qd0 Qas Qh8 QhT QY QT Qah QZh QU Qj3 Qav Qbn Qap QZ Qak Qep QaO1 Q1U Qvq QaAJ Qbwu QUA QQ QFI Qcc QKD Qab Qai Qay1 Qhy Qaf QJ QaY Qac QbL QKW Qb6i QbE Qa9B Qaje QNN Qu7 QdI Qhz QkB Qaa Qye QaH QN QHx Qam Qar QG Qtp QasS QaxI Qaun QauV QaJ Qad QaX Qbe QaS QbV.
Open Scope N_scope.
 
Lemma scan_window_frame {F}(s t:state 64 F)dir buf tx reserve:
state_frame t=state_frame s ->named_storage_window s dir buf tx reserve ->named_storage_window t dir buf tx reserve.
Proof. intros E;exact(storage_window_origin s t dir buf tx reserve(storage_index_origin_frame s t E)). Qed.

Theorem window_registered_block_insert_indexed_scan (reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->table_address r=dst ->forall c k,instance_segments r c k ->X c k) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
named_storage_window s dir buf tx reserve ->named_storage_index_apart s dst ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
(br=account_index_table ->mark_step s t bs tx) /\
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
storage_index_origin s t /\ named_storage_window t dir buf tx reserve /\named_storage_index_apart t dst /\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(registered_block_insert_storage s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(registered_scan_with_tables s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(registered_indexed_block_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt & Cat).
destruct(bound_block_insert_origin s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)
as((h & top & r & q & Ph & Hit & A & Grow & Ready & New & Id & IdT & Origin) & W).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & IxReady & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item0 & Named & Width60 & Ready60 & Guard) & IX).
assert(E:hp=h)by(unfold heap_ptr_at in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_ & Addr & AC);destruct(accounts_at_intro s hp dir _ _ AC)as(ks & ns & ord & half & AT).
destruct(row_binding_member s bs _ _ br B Bin)as(xs & item & ys & Eq & Bind & _).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(reusable_address_unique s hp hp r item(fresh_instance_is_reusable s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(gas_cell s bs(record_offset br)=Word(table_address item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item0))).
{ rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named. }
assert(Ret:instance_ready t top item0).
{ destruct Ready60 as(Base & Wi & Wide & Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item0)_ Live (proj1 Grow) Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(L & Size0 & End).
apply(reusable_set_segment s t hp r key value rv (fresh_instance_is_reusable s hp r Ready)H ltac:(lia) M ltac:(now rewrite Id) Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(apart_as_segments(instance_segments item0)r)(builder_indices_apart_sym r item0 Separated) b len Seg). }
split.
{ intros ->.
pose proof Runtime as(h0 & os0 & fs0 & ws0 & Ptr & _ & _ & Low & High & FM & MF & FH & _).
assert(h0=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
refine(mark_step_growth s t bs tx hp top r q (fresh_instance_is_reusable s hp r Ready) _ (fresh_instance_is_reusable t top q New) _ ltac:(lia) (eq_trans IdT(eq_sym Id)) Origin).
- rewrite Id;exact D.
- rewrite IdT;change(gas_cell s bs 72=Word dst)in D;rewrite <-D;unfold gas_cell.
apply(W bs 80);[left;left;left;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
split;[|split;[exact(storage_index_origin_from_row s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(storage_window_from_instance t dir buf tx reserve top item0 NamedT Ret (Span hp item0 H Named Ready60))|split]]].
- refine(register_independent_storage_index t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Hit (proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:storage_index_private_reads s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(storage_private_reads_bounds X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L & Size0 & End).
apply(reusable_set_segment s t hp r key value rv (fresh_instance_is_reusable s hp r Ready)H ltac:(lia) M ltac:(now rewrite Id) Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(apart_as_segments(fun c k=>c=b /\k=len)r));[|auto].
intros c k p size (-> & ->) Seg;exact(storage_private_reads_apart X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir (Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg) b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(reusable_address_unique t h top ix' item0(fresh_instance_is_reusable t h ix' ReadyI)(fresh_instance_is_reusable t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(reusable_address_unique t h top r' q(fresh_instance_is_reusable t h r' ReadyR)(fresh_instance_is_reusable t top q New));congruence).
subst ix' r';exact(builder_indices_apart_relocate s t hp top r item0 q Ready60 New (eq_trans IdT(eq_sym Id)) Origin Separated).
- unfold load_table;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & TF & _);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem window_account_read_mark_indexed_scan (reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
named_storage_window s dir buf tx reserve ->named_storage_index_apart s (load_table(memory s)bs 72) ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
mark_step s t bs tx /\
storage_index_origin s t /\named_storage_window t dir buf tx reserve /\named_storage_index_apart t (load_table(memory t)bs 72) /\load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y,(forall b len,X b len ->Y b len) /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
forall h r,heap_ptr_at t h ->instance_ready t h r ->gas_cell t bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h & os & fs & ws & _ & _ & _ & BL & TL & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) rv (proj1 M) Bs Slot Run)as(en & fin & ret & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(indexed_storage_ownership_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,heap_ptr_at en h ->instance_ready en h r ->table_address r=table_address q ->forall b len,instance_segments r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(heap_ptr_at(state_frame en)hp)in P;now rewrite Entry in P|change(instance_ready(state_frame en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:load_table(memory s)bs 72=table_address q)by(change(theWord(gas_cell s bs(record_offset account_index_table))=table_address q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(window_registered_block_insert_indexed_scan reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first account_index_table spec _ aw addr (n2w 1) ret X Me Ie Cov Member InSpec eq_refl D S I T K V (scan_window_frame s en dir buf tx reserve Entry Span)(named_storage_apart_frame s en _ Entry Away) Body)
as(MarkStep & FinalIx & Origin & SpanF & ApartF & ReadF).
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(registered_block_insert_storage en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first account_index_table spec _ aw addr (n2w 1) ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)
as(Final & W & top & row & Hp & R & Id & All).

set(Y:=read_mark_regions en fin X)in *.
assert(Cell:gas_cell fin bs 72=gas_cell en bs 72).
{ unfold gas_cell;apply(W bs 80);[left;left;left;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:load_table(memory t)bs 72=table_address q).
{ change(load_table(memory(state_frame t))bs 72=table_address q);rewrite Exit;unfold load_table;change(theWord(gas_cell fin bs 72)=table_address q);rewrite Cell;change(theWord(gas_cell en bs(record_offset account_index_table))=table_address q);rewrite D;reflexivity. }
split;[exact(mark_step_trans s en t bs tx(mark_step_frame s en bs tx Entry)(mark_step_trans en fin t bs tx(MarkStep eq_refl)(mark_step_frame fin t bs tx Exit)))|].
split;[exact(storage_index_origin_trans s en t (storage_index_origin_frame s en Entry)(storage_index_origin_trans en fin t Origin (storage_index_origin_frame fin t Exit)))|].
split;[exact(scan_window_frame fin t dir buf tx reserve Exit SpanF)|split;[rewrite BindT;exact(named_storage_apart_frame fin t _ Exit ApartF)|split]].
- change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(indexed_storage_ownership_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:instance_ready fin hp r)by(change(instance_ready(state_frame t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:gas_cell fin bs 72=Word(table_address r))by(change(gas_cell(state_frame t)bs 72=Word(table_address r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(reusable_address_unique fin hp top r row(fresh_instance_is_reusable fin hp r Rf)(fresh_instance_is_reusable fin top row R));change(gas_cell en bs 72=Word(table_address q))in D;congruence).
subst r;exact All.
Qed.
Theorem window_initialized_prior_account_indexed_scan (reserve:word 64->N->Prop) input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
named_storage_window s dir buf tx reserve ->scan_index_separation s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
mark_step s t bs tx /\
storage_index_origin s t /\named_storage_window t dir buf tx reserve /\ scan_index_separation t bs /\ load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\builder_index_origin s t /\block_index_covered t bs Y /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[exact(mark_step_frame s t bs tx Eq)|]. split;[exact(storage_index_origin_frame s t Eq)|]. split;[exact(scan_window_frame s t dir buf tx reserve Eq Span)|split;[exact(scan_index_separation_frame s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>load_table(memory z)tx 40) Eq)|]]].
exists X;split;[auto|];split;[exact(lookup_coverage_same_frame s t bs tx msg owns X Eq)|];split;[exact(builder_index_origin_frame s t Eq)|split;[exact(block_index_covered_frame s t bs X Eq Cover)|]];exact(indexed_storage_ownership_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(indexed_storage_ownership_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,heap_ptr_at en h ->instance_ready en h r ->gas_cell en bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(heap_ptr_at(state_frame en)hp)in Hp;now rewrite Entry in Hp|change(instance_ready(state_frame en)hp r)in R;now rewrite Entry in R|change(gas_cell(state_frame en)bs 72=Word(table_address r))in S;now rewrite Entry in S]. }
destruct(window_account_read_mark_indexed_scan reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE (scan_window_frame s en dir buf tx reserve Entry Span)(proj2(scan_index_separation_frame s en bs Entry InitialSep)) Exec)as(MarkStep & OriginM & SpanM & ApartM & WM & Y & Ext & Reg & Block).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(account_mark_keeps_builder_index en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me (registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te) In Exec)as Am.
pose proof(account_witness_keeps_builder_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(account_witness_keeps_block_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(window_account_witness_indexed_scan reserve input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (Ext _ _ Xprefix) Wide (indexed_storage_ownership_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(scan_window_frame fin before dir buf tx reserve Next SpanM) RunW ltac:(lia))as(Done & OriginW & SpanW & WW).
assert(SepF:scan_index_separation fin bs)by(exact(conj(builder_pair_from_origins en fin Am OriginM (proj1(scan_index_separation_frame s en bs Entry InitialSep))) ApartM)).
assert(SepW:scan_index_separation last bs).
{ apply(scan_index_separation_from_coverage before last bs OriginW);[|exact(block_pointer_from_runtime last bs tx msg fence first owns (proj1 Done))|exact(scan_index_separation_frame fin before bs Next SepF)].
intros h r P0 R0 [B0|N0] W Older.
- destruct(Bw h r P0 R0 B0)as(h0 & Ptr & R & B1);exact(Older h0 r Ptr R (or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0 & Ptr & R & N1);exact(Older h0 r Ptr R (or_intror N1)). }
split.
{ exact(mark_step_trans s en t bs tx(mark_step_frame s en bs tx Entry)
(mark_step_trans en fin t bs tx MarkStep
(mark_step_trans fin before t bs tx(mark_step_frame fin before bs tx Next)
(mark_step_trans before last t bs tx
(mark_step_back before last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(registered_scan_with_tables last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done) Bw)
(mark_step_frame last t bs tx Exit))))). }
split;[exact(storage_index_origin_trans s en _ (storage_index_origin_frame s en Entry) (storage_index_origin_trans en fin _ OriginM (storage_index_origin_trans fin before _ (storage_index_origin_frame fin before Next) (storage_index_origin_trans before last _ OriginW (storage_index_origin_frame last t Exit)))))|].
split;[exact(scan_window_frame last t dir buf tx reserve Exit SpanW)|split;[exact(scan_index_separation_frame last t bs Exit SepW)|split]].
{ change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-Entry;change(load_table(memory last)tx 40=load_table(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40) Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(account_mark_lookup_coverage en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me (proj1 Te)(registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(lookup_coverage_same_frame s en bs tx msg owns X Entry Cs) Ext Block Exec)as Cf.
apply(lookup_coverage_same_frame last t bs tx msg owns Y Exit).
exact(account_witness_keeps_lookup_coverage input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next (registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) RunW ltac:(lia) Y (lookup_coverage_same_frame fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(builder_index_origin_trans s en t (builder_index_origin_frame s en Entry)(builder_index_origin_trans en fin t _ (builder_index_origin_trans fin before t (builder_index_origin_frame fin before Next)(builder_index_origin_trans before last t _ (builder_index_origin_frame last t Exit))))).
- exact(account_mark_keeps_builder_index en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me (registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te) In Exec).
- exact(account_witness_keeps_builder_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next (registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) RunW ltac:(lia)). }
split.
{ apply(block_index_covered_frame last t bs Y Exit);intros hp r H R S.
destruct(account_witness_keeps_block_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next (registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) RunW ltac:(lia) hp r H R S)as(h0 & P0 & R0 & S0).
exact(block_index_covered_frame fin before bs Y Next Block h0 r P0 R0 S0). }
exact(indexed_storage_ownership_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.

Theorem window_initialized_account_miss_indexed_scan (reserve:word 64->N->Prop) input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->index_message_separation s msg ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
named_storage_window s dir buf tx reserve ->scan_index_separation s bs ->evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx /\
storage_index_origin s t /\named_storage_window t dir buf tx reserve /\scan_index_separation t bs /\load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\account_index_tables_covered t bs Y /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(window_initialized_prior_account_indexed_scan reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (scan_window_frame s g dir buf tx reserve En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(MarkStep & OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).
assert(IndexA:forall h r,heap_ptr_at a h ->FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address r)) ->instance_ready a h r ->forall b len,instance_segments r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(builder_index_origin_trans s g a (builder_index_origin_frame s g En)(builder_index_origin_trans g m a Origin(builder_index_origin_frame m a After)) h r P0 R0 N0)as(h0 & H0 & Ready0 & Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P (registered_scan_with_tables g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(indexed_storage_ownership_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(scan_index_separation_frame m a bs After SepM)as SepA.
destruct(window_account_allocation_indexed_scan reserve start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA RegA (index_separation_same_frame m a msg After Sep)(scan_window_frame m a dir buf tx reserve After SpanM)(proj1 SepA) Alloc)as(DoneI & OriginS & SpanZ & PairZ & WZ).
destruct(account_index_allocation_storage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Ext _ _ Buf) IndexA (forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (index_separation_same_frame m a msg After Sep) Alloc)as(Done & top & ix & Ptr & IxR & NewCover & IxName).
assert(SepZ:scan_index_separation z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(block_pointer_from_runtime z bs tx msg fence first owns (proj1 DoneI))as(tab & Cell).
change(table_address r=theWord(gas_cell z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0 & H0 & Ready0 & B0).
destruct(OriginS h st P0 N0 Rs)as(h1 & H1 & St & SR).
unfold heap_ptr_at in H0,H1;rewrite H0 in H1;injection H1 as <-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(table_address r=theWord(gas_cell a bs 72));now rewrite B0. }
split.
{ exact(mark_step_trans s g t bs tx(mark_step_frame s g bs tx En)
(mark_step_trans g m t bs tx MarkStep
(mark_step_trans m a t bs tx(mark_step_frame m a bs tx After)
(mark_step_trans a z t bs tx
(mark_step_back a z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(registered_scan_with_tables z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DoneI)
(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) Alloc))
(mark_step_frame z t bs tx Exit))))). }
split;[exact(storage_index_origin_trans s g _ (storage_index_origin_frame s g En) (storage_index_origin_trans g m _ OriginM (storage_index_origin_trans m a _ (storage_index_origin_frame m a After) (storage_index_origin_trans a z _ OriginS (storage_index_origin_frame z t Exit)))))|].
split;[exact(scan_window_frame z t dir buf tx reserve Exit SpanZ)|split;[exact(scan_index_separation_frame z t bs Exit SepZ)|split]].
{ change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-En;change(load_table(memory z)tx 40=load_table(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40) After). }
exists(read_mark_regions a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(lookup_coverage_same_frame m a bs tx msg owns Y After (Track(lookup_coverage_same_frame s g bs tx msg owns X En Cs)))as Ca.
pose proof(account_allocation_lookup_coverage start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (index_separation_same_frame m a msg After Sep) Alloc Y Ca)as Cz.
apply(lookup_coverage_same_frame z t bs tx msg owns _ Exit).
exact(lookup_coverage_ext z bs tx msg owns Y(read_mark_regions a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(indexed_storage_ownership_frame z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(account_index_covered_frame z t bs _ Exit);intros hp r H R [Field|Name] b0 len Piece.
- destruct(account_allocation_keeps_block_index start a z bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns ret M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (registered_scan_tables_frame m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After (registered_scan_with_tables m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) Alloc hp r H R Field)as(h0 & P0 & R0 & Field0).
left;exact(block_index_covered_frame m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(reusable_address_unique z hp top r ix(fresh_instance_is_reusable z hp r R)(fresh_instance_is_reusable z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
Theorem window_initialized_account_index_indexed_scan (reserve:word 64->N->Prop) input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y u dir packet) /\ named_storage_window u dir buf tx reserve /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory en)tx 40 /\storage_index_origin en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x (function_body guestFn_idx_start_account) en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered en bs X ->Reg en X ->
aligned 3 buf ->index_message_separation en msg ->evaluate((function_body guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
mark_step en t bs tx /\
exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\account_index_tables_covered t bs Y /\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>mark_step en a bs tx /\Reg a X /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns X) /\account_index_tables_covered a bs X /\index_message_separation a msg).
set(Post:=fun a=>mark_step en a bs tx /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns Y) /\account_index_tables_covered a bs Y /\Reg a Y).
assert(RegFrame:forall u v Y,state_frame v=state_frame u ->Reg u Y ->Reg v Y).
{ intros u v Y E (T & Span & S & W & OrU);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(scan_window_frame u v dir buf tx reserve E Span)(conj(scan_index_separation_frame u v bs E S)(conj (eq_trans (f_equal(fun z=>load_table(memory z)tx 40) E) W)(storage_index_origin_trans en u v OrU(storage_index_origin_frame u v E))))). }
assert(Fr:forall a b,state_frame b=state_frame a ->Pre a ->Pre b).
{ intros a b E (Hist & T & Cx & Mk & A);split;[exact(mark_step_trans en a b bs tx Hist(mark_step_frame a b bs tx E))|]. refine(conj(RegFrame a b X E T)(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns X E(Cx Ce))(conj(account_index_covered_frame a b bs X E Mk)(index_separation_same_frame a b msg E A)))). }
assert(After:forall a b,state_frame b=state_frame a ->Post a ->Post b).
{ intros a b E (Hist & Y & Ext & Cx & C & T);split;[exact(mark_step_trans en a b bs tx Hist(mark_step_frame a b bs tx E))|]. exists Y;exact(conj Ext(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns Y E(Cx Ce))(conj(account_index_covered_frame a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
apply(After(state_frame t)t(eq_sym(Id t))).
refine(builder_index_miss_post false en buf Pre Post _ Me _ _ t ret KB (Fr en _ (Id en)(conj (mark_step_frame en en bs tx eq_refl)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))) Run).
- intros a (Hist & T & Trk & I0 & _);split;[exact Hist|]. exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev))|].
apply(Fr b _ (Id b));destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as(Hist & (Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(window_account_index_key_indexed_scan reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(account_key_keeps_index_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:scan_index_separation b bs).
{ apply(scan_index_separation_from_coverage a b bs Origin);[|exact(block_pointer_from_runtime b bs tx msg fence first owns (proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))).
split;[exact(mark_step_trans en a b bs tx Hist(account_key_mark_step a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev))|].
refine(conj Rb(conj _ (conj Cb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Sa Ev)))).
intro Ce;exact(account_index_key_lookup_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1(proj1 Initial)) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib))by(rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached (function_body guestFn_idx_start_account) en (builder_read_bind false)a)in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _ (Id b));destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as(Hist & (Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(window_initialized_account_miss_indexed_scan reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide (fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N)) Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(MarkStep & Origin & SpanB & SepB & WB & Y & Ext & Step & Covered & Done).
split;[exact(mark_step_trans en a b bs tx Hist MarkStep)|]. exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered (conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))))).
Qed.
End QbTc.

Module QE0.
Import Qblm.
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
Import SourceSemantics Parameters.
Import QaWC QU8 Qat8 Qar6 QaIT QaES QaGw Qaw QjU QbG Qby Qd0 Qas Qh2 Qh8 Qlf QY QT Qah QaJB QZh QaWB QU Qbn Qap QZ Qak Qep QrB Q1U QvG QaUG QaAJ Qapt QaG9 QaWE QaHa QaIS QgO QQ Qa6 Qcc Qab Qai QcT Qay1 Qap1 Qaf QJ QaY QaWD Qac QKW Qcfp QbTc QbE Qax9 QNN Qu7 QdI Qhz Qaa QaH QaQ QN QHx QaGv QQe QatR Qam Qar Qa7 QG Qaz QpS Qtp QaJ Qfe QbZ QbB Qad QasT QIz Qyq QabK.
Import Qdj QhC.
Open Scope N_scope.
 
Definition window_scan_state (reserve:word 64->N->Prop) {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) /\
named_storage_window u dir buf tx reserve /\scan_index_separation u bs /\w2n tx<=w2n(load_table(memory u)tx 40) /\named_storage_index_covered u X.
Lemma window_scan_frame (reserve:word 64->N->Prop) {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
state_frame v=state_frame u -> window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
window_scan_state reserve v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E (Reg & Span & S & Ptr & Cov);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(scan_window_frame u v dir buf tx reserve E Span)|split;[exact(scan_index_separation_frame u v bs E S)|]]].
split;[change(w2n tx<=w2n(load_table(memory(state_frame v))tx 40));now rewrite E|exact(named_storage_coverage_origin u v X X (storage_index_origin_frame u v E)(fun _ _ H=>H) Cov)].
Qed.
Theorem window_vector (reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
named_storage_window u dir buf tx reserve ->storage_index_origin u z /\ named_storage_window z dir buf tx reserve /\load_table(memory z)tx 40=load_table(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime & Cat).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
assert(Body:List.In cmd vector_bodies)by(change(List.In cmd(map snd account_vector_targets));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key (builder_index_name flag)vector_index_family cmd=true).
{ intros [];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & Storage & ix & Named & Width60 & Ready60 & Guard) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & Max & BT & TF & FM & MF & FP & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(vector_preserves_catalog_instance start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) Operand (conj Ready60 Guard))
as(top & more & rs & zs & Grow & Step & End & Live & GuardT).
split;[exact(storage_index_origin_from_row u z hp top ix H Named Ready60 ltac:(rewrite(run_keeps_key _ _ vector_storage_index_closed (cmd,u) Code (Ks true) _ _ Run);exact Named) Live)|].
split.
- apply(storage_window_from_instance z dir buf tx reserve top ix);[rewrite(run_keeps_key _ _ vector_storage_index_closed (cmd,u) Code (Ks true) _ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) Operand)as(_top & _parts & _rs & _zs & _ & _ & _ & Keep).
unfold load_table;rewrite(Keep tx 72 _ (proj1(proj2 Regions)));[reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia].
Qed.

Theorem window_tracking (reserve:word 64->N->Prop) {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->sourceBase<=w2n msg ->runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->Tables x ->index_message_separation x msg ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->
lexical_frame_calls account_scan_body x Inv2 (listed_builder_call account_scan_remaining_calls) ->
evaluate(account_scan_body,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E (((X & Inc & T) & Su) & (Slot & Fields) & Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(window_scan_frame reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(account_workspace_frame u v bs tx buf arr msg owns X E Mk)]|exact(index_separation_same_frame u v msg E Su)]|].
split;[split|];[change(gas_cell(state_frame v)tx 16=gas_cell x tx 16);now rewrite E|intros aw H off I;change(gas_cell(state_frame v)aw off=gas_cell x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(state_frame v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,state_frame v=state_frame u ->Inv2 u ->Inv2 v)by(intros u v E [I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:lexical_frame_calls account_scan_body x Inv2 Qat8.account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold Qat8.account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(enter_observed_call account_scan_body x site caller f args body ls rt (lreach_reached _ _ _ _ Here) Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ C Here)in Look.
unfold listed_builder_call in Vec;apply existsb_exists in Vec as(name & Ns & Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)account_vector_targets).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look (function_body guestFn_add_balance_change)|lookup_merge_table_body Look (function_body guestFn_add_nonce_change)|lookup_merge_table_body Look (function_body guestFn_add_code_change)|lookup_merge_table_body Look (function_body guestFn_bal_remove_change)];cbn[account_vector_targets List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in *.
destruct(Frame (state_frame caller)u eq_refl Pre)as((Avail & Su) & Ret & Early).
destruct Avail as(X & Inc & Facts).
destruct(proj1 Facts)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(registered_scan_packet_view u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group & Cat).
pose proof(account_vector_keeps_indexed_storage_registration start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(window_vector reserve start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin & SpanT & Word).
pose proof(account_vector_retains_index_coverage start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:scan_index_separation last bs).
{ apply(scan_index_separation_from_coverage u last bs Origin);[|exact(block_pointer_from_runtime last bs tx msg fence first owns (proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n tx<=w2n(load_table(memory last)tx 40)) by (now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT (conj FloorT (named_storage_coverage_origin u last X X Origin(fun _ _ O=>O) CovIx)))))).
destruct(scan_vector_word_frame start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep & Slot & Fields).
enough(Old:Inv last).
{ split;[exact(Frame last (state_frame last) eq_refl Old)|exact(CF last (state_frame last) eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame (state_frame caller) u eq_refl Pre)Old(CF (state_frame caller) u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk & Buf & Prefix & Index & LC);split;[exact(account_vector_retains_read_mark start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(account_vector_retains_index_coverage start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(account_vector_retains_lookup_coverage start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(scan_vector_index_separation start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret)) off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L & U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:lexical_frame_calls account_scan_body x Inv2 (fun f=>listed_builder_call Qax9.scan_readers f ||Qat8.account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(scan_calls_from_writers account_scan_body x Inv2 [] C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2 (state_frame z)z eq_refl).
apply(checked_lexical_frame_control account_scan_body x Inv2 C (fun _=>false) _ Calls ltac:(intros p Bad;discriminate Bad) _ checked_account_scan_writers _ _ _ (lr0 _ _) Run Logic.I).
apply(Frame2 x (state_frame x) eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.

Theorem window_iteration (reserve:word 64->N->Prop) input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>window_scan_state reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
sourceBase<=w2n msg ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->Tables x ->
FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation x msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock z ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(state_frame caller) ->Inv(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(state_frame caller) ->Inv(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
Carry x ->evaluate(account_scan_body,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0 & Inc0 & Initial & Mark0);pose proof(registered_scan_with_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(path_code _ _ (proj1 M) _ _ Sx)as C.
refine(window_tracking reserve start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base (reached_trans _ _ _ _ _ _ Root Sys) Build Scan Range Msg (runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init)) Capture (ex_intro _ X0(conj Inc0(conj Initial Mark0))) Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev [Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||listed_builder_call [strlit "get_code"] f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(enter_observed_call account_scan_body x site caller _ args cmd ls rt (lreach_reached _ _ _ _ Here) Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ C Here)in Look.
lookup_merge_table_body Look (function_body guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in *.
pose proof(account_index_entry_frame start x u (proj1 M) Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)builder_key=Some(ValWord buf))by(change(FLOOKUP(globals(state_frame u))builder_key=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame u))nibble_key=Some(ValWord nib));now rewrite Fr).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(initialized_account_index_observations input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init))
(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init) Align(index_separation_same_frame x u msg Fr Stable) Ev ltac:(lia))
as((Tf & Sf) & Obs).
destruct(window_scan_frame reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input & Span & Apart & ReadFloor & CovIx).
destruct(account_workspace_frame x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX & Xb & Xp & IndexCov & LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(window_initialized_account_index_indexed_scan reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init)) Xb Xp Wide IndexCov (conj Input(conj Span(conj Apart (conj eq_refl(storage_index_origin_frame u u eq_refl))))) Align(index_separation_same_frame x u msg Fr Stable) Ev ltac:(lia))as(_ & Y & Ext & LookupAfter & NewIndexes & Got & NewSpan & NewSep & Eq40 & EndOrigin).
assert(FloorT:w2n tx<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:protected_account_read_mark u bs tx Y)by(destruct MkX as(Key0 & Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _ (Cover h r H R S b0 len Piece))]).
destruct(initialized_account_index_peer input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (Build_record_table 40 52 56 8) ltac:(cbn;tauto) D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init))
(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init) Align(index_separation_same_frame x u msg Fr Stable) Ev ltac:(lia))as(_ & Peer).
pose proof(protected_read_mark_observation u fin bs tx msg fence first owns Y (proj1(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)) Peer PrevMk)as Mk.
enough(Old:Inv(state_frame fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia) Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(account_workspace_frame fin (state_frame fin) bs tx buf arr msg owns Y eq_refl (conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(window_scan_frame reserve fin (state_frame fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl (conj Got(conj NewSpan(conj NewSep (conj FloorT (named_storage_coverage_origin u fin X0 Y EndOrigin Ext CovIx))))))|exact(index_separation_same_frame fin (state_frame fin) msg eq_refl Sf)]|].
pose proof(scan_observations_trans x u fin tx (index_scan_word owns lo bs arr buf) (scan_observations_same_frame x u tx _ Fr) Obs)as(Dsc & W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold listed_builder_call in Code;apply existsb_exists in Code as(nm & [<-|[]] & E);apply bool_decide_spec in E;subst f.
pose proof(enter_observed_call account_scan_body x site caller _ args cmd ls rt (lreach_reached _ _ _ _ Here) Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(lreach_code _ _ _ _ C Here)in Look.
lookup_merge_table_body Look (function_body guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in *.
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X & Inc & T & Mk) & Sc) & (Slot & Fields) & Early).
destruct(window_scan_frame reserve (state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(account_workspace_frame (state_frame caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover & Xb & Xp & Cov & LC).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct(get_code_preserves_protected_read_mark u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_ & Mf).
destruct(window_code_lookup reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord Low (proj1 Cover)(proj2 Cover) Strong Span KeyDir DirBuf ltac:(lia) ReadFloor Ev (fun hp top H T=>read_mark_regions_extend u fin hp top X H T))as(Done & Origin & NewSpan & Eq40).
assert(FloorT:w2n tx<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:scan_index_separation fin bs).
{ apply(scan_index_separation_from_coverage u fin bs Origin);[|exact(block_pointer_from_runtime fin bs tx msg fence first owns (proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(account_code_retains_index_coverage u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(account_code_retains_index_coverage u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:account_index_tables_covered fin bs (read_mark_regions u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(code_lookup_workspace_coverage u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord (proj1 Tu) LC (fun p len O=>or_introl O) Mf Ev)as FinalCov.
pose proof(code_lookup_index_separation u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu (index_separation_same_frame (state_frame caller)u msg eq_refl Sc) Ev)as Sf.
destruct(code_lookup_scan_words u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev)as((Slot' & Fields') & W).
enough(Old:Inv(state_frame fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(read_mark_regions u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(window_scan_frame reserve fin (state_frame fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Done(conj NewSpan(conj NewSep (conj FloorT (named_storage_coverage_origin u fin X (read_mark_regions u fin X) Origin (fun _ _ A=>or_introl A) CovIx))))))|exact(account_workspace_frame fin (state_frame fin) bs tx buf arr msg owns _ eq_refl (conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(index_separation_same_frame fin (state_frame fin) msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;destruct(Words a A)as(_ & _ & _ & _ & base & len & Own & Word).
exact(eq_trans(W base len a Own Word (Selected a A))(Early a A)).
Qed.
End QE0.
