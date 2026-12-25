From Candidate Require Import ProofBatch0062 ProofBatch0074 ProofBatch0053 ProofBatch0051 ProofBatch0061 ProofBatch0039 ProofBatch0060 ProofBatch0056 ProofBatch0059 ProofBatch0010 ProofBatch0002 ProofBatch0006 ProofBatch0000 ProofBatch0003 ProofBatch0072 ProofBatch0066 ProofBatch0029 ProofBatch0014 ProofBatch0028 ProofBatch0036 ProofBatch0044 ProofBatch0054 ProofBatch0021 ProofBatch0007 ProofBatch0004 ProofBatch0070 ProofBatch0057 ProofBatch0040 ProofBatch0052 ProofBatch0038 ProofBatch0073 ProofBatch0027 ProofBatch0001 ProofBatch0012 ProofBatch0043 ProofBatch0048 ProofBatch0011 ProofBatch0067 ProofBatch0045 ProofBatch0049 ProofBatch0024 ProofBatch0025 ProofBatch0022 ProofBatch0034 ProofBatch0042 ProofBatch0050 ProofBatch0023 ProofBatch0055 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0031 ProofBatch0032 ProofBatch0013 ProofBatch0069 ProofBatch0065 ProofBatch0030 ProofBatch0035 ProofBatch0064 ProofBatch0041 ProofBatch0005 ProofBatch0037 ProofBatch0071 ProofBatch0063 ProofBatch0009 ProofBatch0058 ProofBatch0033 ProofBatch0019 ProofBatch0020 ProofBatch0015 ProofBatch0017 ProofBatch0068 ProofBatch0046 ProofBatch0047.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src Require combin.
From Stdlib.Sorting Require Permutation.
From InitE.Baseline Require Submission.

Module Qz1800.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz11de Qz17d6 Qz17d4 Qz17d5 Qzd5a Qzc08 Qz11b4 Qz11b7 Qz11b8 Qz11dc Qz11dd Qz11db Qz1104 Qz670 Qzc06 Qz10e4 Qze97 Qz11bd Qz107e Qze99 Qz159 Qz4f.

Open Scope N_scope.
Import Qz17fe Qz676 Qz111f Qz116d Qz17ff Qz17a8 Qz17a3 Qz672 Qzd4 Qz17fb Qz111e Qz1 Qz1105 Qz67.
Theorem empty_catalog_registers_storage_index {F}(s:state 64 F) prior dir buf hp parts records zones:
slab_joint prior buf dir buf s ->
catalog_directory s hp dir parts records zones ->gas_cell s dir 24=Word(n2w 0) ->
exists ix more,
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\table_bytes ix=60 /\
(forall b len,parts b len ->more b len) /\
catalog_directory s hp dir more (fun _=>False)(fun _ _ _ _=>False) /\
catalog_instance s hp more (fun _=>False)(fun _ _ _ _=>False) ix.
Proof.
intros(top & acc & ks & ns & ord & half & ix & H & A & FH & Hi & PB & GA & Base & AT & AS & GI & Width & Ready & Span & Sep) Dir Count.
destruct(empty_directory_from_count s hp dir parts records zones Dir Count)as(Hp & Name & Low & Bounds & Index & Lists).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
rewrite Name in GA;injection GA as <-.
pose (more:=fun b len=>parts b len \/instance_segments ix b len).
assert(Protected:accounts_state s hp dir(instance_segments ix)(acc_vals empty_rows)).
{ apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
apply(accounts_at_frame s s hp hp dir _ _ _ _ ks ns ord half AT (N.le_refl _)eq_refl eq_refl);[intros;reflexivity| |auto].
apply separated_from_parts;intros b n B c k C;exact(Sep c k b n (or_introl(or_intror C)) B). }
exists ix,more;split;[exact GI|split;[exact Width|split;[intros;now left|split]]].
- split;[exact Hp|split;[exact Name|split;[exact Low|split]]].
+ intros b n [Part|Seg];[exact(Bounds b n Part)|].
destruct(fresh_instance_is_reusable s hp ix Ready)as(B & _ & Str & Live).
exact(reusable_table_contents_segments s hp _ _ _ _ Live B Str b n Seg).
+ split;[|constructor;intros;contradiction].
left;destruct Index as[(k & nd & o & h & Ly & Head & E & Min & Ak & An & Ao & End & Apart)|
((k & nd & o & h & pos & next & Apart & R & Nx & Twice & _) & _)].
* exists k,nd,o,h;split;[exact Ly|split;[exact Head|split;[exact E|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros p n [Part|Seg];[exact(Apart p n Part)|].
apply(separated_from_parts (instance_segments ix) dir k nd o (2*h));[|exact Seg].
intros b len B c m C;apply(account_table_piece_apart s hp dir _ _ parts c m b len Protected);[|exact B].
apply(accounts_at_table_piece s hp dir parts (acc_vals empty_rows) k nd o h c m);[left;auto 12|exact C].
* pose proof(proj1(proj1 R))as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Pos) & _).
change(gas_cell s dir 24=Word pos)in Pos;rewrite Count in Pos;injection Pos as <-;change(w2n(n2w 0:word 64))with 0 in Twice;lia.
- split;[exact Ready|intros b n Seg;split;[exists b,n;split;[now right|split;lia]|split;intros;contradiction]].
Qed.
End Qz1800.

Module Qz1801.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz11de Qz17d6 Qz17d4 Qz17d5 Qzd5a Qzc08 Qz11b4 Qz11b7 Qz11b8 Qz11dc Qz11dd Qz11db Qz1104 Qz670 Qzc06 Qz10e4 Qze97 Qz11bd Qz107e Qze99 Qz159 Qz4f.

Open Scope N_scope.
Import Qz17fe Qz676 Qz111f Qz116d Qz17ff Qz17a8 Qz17a3 Qz672 Qzd4 Qz17fb Qz111e Qz1 Qz1105 Qz67.
Import Qz1800 Qz1783 Qz16af Qz16ac Qz1180.
Import Qz17b5 Qz17a4.
Definition indexed_storage_scan_ownership {F} X (s:state 64 F) dir packet hp parts records zones :=
storage_scan_ownership X s dir packet hp parts records zones /\ exists ix,
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance s hp parts records zones ix.
Theorem registered_scan_storage_index_entry {F}(s:state 64 F) prior bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X s dir packet) ->
slab_joint prior buf dir buf s ->gas_cell s dir 24=Word(n2w 0) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(indexed_storage_scan_ownership X s dir packet).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & D & B & Y & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Warm) & origin & registry & regions & Inv & Ac & Private) & IX) Slab Count.
destruct(empty_catalog_registers_storage_index s prior dir buf hp parts records zones Slab D Count)
as(ix & more & Named & Size & Extend & Dir & Protected).
pose (none:=fun _:word 64=>False);pose (empty:=fun (_:word 64)(_:account_list_kind)(_:word 64)(_:N)=>False).
assert(Ret:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more none empty b len).
{ intros b len ((p & m & P & L & U) & _);split;[exists p,m;auto|split;intros;contradiction]. }
split;[exact T|exists hp,more,none,empty,old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- split;[exact(proj1 Floor)|split;intros;contradiction].
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|split;[|exists ix;auto]].
+ destruct Warm as(M & warm & Rows & Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R & P);split;[exact R|intros p len S;exact(Ret _ _ (P p len S))].
+ exists origin,registry,regions;split;[exact Inv|split;[exact Ac|]].
intros p len Owned;split;[intros ad Bad;contradiction|intros q m (ad & k & Bad & _);contradiction].
Qed.

Lemma forget_registered_storage_index {F}(s:state 64 F) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X s dir packet).
Proof.
intros(T & hp & parts & records & zones & old & fresh & index & A & B & C & D & E & F1 & G & H & I & J & K & L & M & N1 & O & P & Q & (Heat & Storage & _) & IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[exact(conj Heat Storage)|exact IX].
Qed.
End Qz1801.

Module Qz1802.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1398 Qz3ba Qz3b8 Qz1da Qz382 Qz4a2 Qz8b7 Qzddd Qzd66 Qzd62 Qzd65 Qz118e Qz107e Qzd4 Qz1 Qz54 Qz2ac Qz4a Qz18 Qz1e Qze1 Qz81.
Open Scope N_scope.


Import Qz15c1 Qz15bc Qz1394 Qzf0d Qz118d Qz159.
Import Qze99 Qz1144 Qz15be Qze97 Qzc08 Qz15c2 Qz107e.
Import Qz16af Qz16ac Qz1136 Qz15c3.
Import Qz17b5 Qz1783 Qz11b3 Qz11b7.
Import Qzd5a Qz1801 Qz17ff.
Lemma indexed_storage_ownership_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
state_frame t=state_frame s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X t dir packet).
Proof.
intros Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & (origin & registry & regions & Before & Accounts & Private) & ix & Named & Width60 & Live & Guard) & IX)].
assert(Move:forall h reg rs,reusable_instance_group s h reg rs ->reusable_instance_group t h reg rs).
{ intros h reg rs G;eapply runtime_group_data_frame;[exact G|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|].
intros;exact(f_equal(fun z=>memory z _) Frame). }
assert(After:indexed_storage_scan_ownership X t dir packet hp parts records zones).
{ split.
- exists origin,registry,regions;split;[exact(xinv_frame X origin s t hp registry regions packet Frame Before)|split;[change(accounts_inv(state_frame t)hp dir registry regions X);rewrite Frame;exact Accounts|exact Private]].
- exists ix;split;[change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)));rewrite Frame;exact Named|split;[exact Width60|split;[change(instance_ready(state_frame t)hp ix);rewrite Frame;exact Live|exact Guard]]]. }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- (_ /\ catalog_warm_rows _ _ _ _ _ _) /\ _ => split;[|exact After] end.
all:try match goal with |- _ /\ catalog_warm_rows _ _ _ _ _ _ =>
split;[exact Packet|eapply catalog_warm_rows_after_growth;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _) Frame)]] end.
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz1802.

Module Qz1803.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz159 Qzc08 Qz107e Qz10e4 Qzed2 Qz54.
Definition storage_index_origin {F}(s t:state 64 F):=
forall top item,heap_ptr_at t top ->FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address item)) ->instance_ready t top item ->
exists hp,heap_ptr_at s hp /\ FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address item)) /\instance_ready s hp item.
Lemma storage_index_origin_from_row {F}(s t:state 64 F) hp top r:
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) ->instance_ready s hp r ->
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address r)) ->instance_ready t top r ->
storage_index_origin s t.
Proof.
intros P A B C D h q _ N R;assert(q=r)by(apply(reusable_address_unique t h top q r(fresh_instance_is_reusable t h q R)(fresh_instance_is_reusable t top r D));rewrite C in N;now injection N).
subst q;exists hp;auto.
Qed.
Lemma storage_index_origin_frame {F}(s t:state 64 F):state_frame t=state_frame s ->storage_index_origin s t.
Proof.
intros E hp r H N R;exists hp;split;[change(heap_ptr_at(state_frame t)hp)in H;now rewrite E in H|split;[change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address r)))in N;now rewrite E in N|change(instance_ready(state_frame t)hp r)in R;now rewrite E in R]].
Qed.
Lemma storage_index_origin_trans {F}(s t u:state 64 F):storage_index_origin s t ->storage_index_origin t u ->storage_index_origin s u.
Proof. intros A B h r H N R;destruct(B h r H N R)as(p & P & G & Ready);exact(A p r P G Ready). Qed.
End Qz1803.

Module Qz1804.
Import Base.
Import words.
Import panSem.
Import Qz111f Qz11b8 Qz11b4 Qz1102 Qz17b7 Qz17b6 Qz17a8 Qz17a3 Qz1105 Qz1104 Qz159.
Open Scope N_scope.

Definition union_parts (P Q:word 64->N->Prop) b len:=P b len \/Q b len.

Theorem catalog_union_directory {F}(s:state 64 F)hp dir P Q records extra az bz:
catalog_directory s hp dir P records az ->catalog_directory s hp dir Q extra bz ->
catalog_directory s hp dir (union_parts P Q)(fun p=>records p /\extra p)(common_list_zones az bz).
Proof.
intros D E;pose proof(common_catalog_directory s hp dir P Q records extra az bz D E)as(H & Name & Low & PB & I & Lists).
destruct E as(_ & _ & _ & QB & J & _).
set(vals:=fun p=>records p /\extra p).
pose proof(I:accounts_state s hp dir P (framed_builder_value s P(fun _ p=>vals p)))as AI.
pose proof(J:accounts_state s hp dir Q (framed_builder_value s Q(fun _ p=>extra p)))as AJ.
destruct(accounts_at_intro _ _ _ _ _ AI)as(ks & ns & ord & half & AT).
split;[exact H|split;[exact Name|split;[exact Low|split]]].
- intros b len [B|B];auto.
- split.
+ apply(accounts_at_elim _ _ _ _ _ ks ns ord half).
eapply accounts_at_frame;[exact AT|reflexivity|reflexivity|reflexivity|intros;reflexivity| |].
* apply separated_from_parts;intros b len [B|B] c k S.
-- exact(account_table_piece_apart s hp dir _ _ _ c k b len AI (accounts_at_table_piece _ _ _ _ _ _ _ _ _ _ _ AT S) B).
-- exact(account_table_piece_apart s hp dir _ _ _ c k b len AJ (accounts_at_table_piece _ _ _ _ _ _ _ _ _ _ _ AT S) B).
* intros v V u Agree;exact(V s (fun _ _ _ _ _=>eq_refl)).
+ destruct Lists as[L R C A Pairs Limit];constructor;try assumption.
* intros ad Known;destruct(R ad Known)as(b & n & B & Lo & Hi);exists b,n;split;[now left|auto].
* intros ad k b n Known Z;destruct(C ad k b n Known Z)as(x & m & B & Lo & Hi);exists x,m;split;[now left|auto].
Qed.
End Qz1804.

Module Qz1805.
Import Base Classical.
Import words.
Import panSem.
Import Qz17b7 Qz16af Qz1783 Qz17b5 Qz111f Qze97 Qz1147 Qz1180 Qz116d Qz1105 Qz16ac Qz118b Qz114d Qz17a4 Qz670 Qz15bb Qz159 Qzd4 Qz4f.
Open Scope N_scope.

Import finite_map.
Import Qz1804 Qz1801 Qz17ff Qz107e Qzc08.
Theorem register_independent_storage_index {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
X hp privateParts privateRecords privateZones ix:
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (storage_scan_ownership X s dir packet) ->
catalog_directory s hp dir privateParts privateRecords privateZones ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->catalog_instance s hp privateParts privateRecords privateZones ix ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet).
Proof.
intros(T & h & parts & records & zones & old & fresh & index & H & Dir & B & Tx & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & origin & registry & R & Before & Accounts & Own) & IX)
Private Named Size (Live & Guard).
pose proof(proj1 Private)as P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
set(rs:=fun p=>records p /\privateRecords p);set(zs:=common_list_zones zones privateZones).
assert(Protect:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region (union_parts parts privateParts) rs zs b k).
{ intros b k (C & A & Z);split;[destruct C as(q & m & Q & L & U);exists q,m;split;[now left|auto]|split].
- intros p [O _];exact(A p O).
- intros p j q len [O _] [(v & size & Known & Lower & Upper) _];destruct(Z p j v size O Known);unfold segment_apart;lia. }
assert(JoinDir:catalog_directory s h dir (union_parts parts privateParts) rs zs)by exact(catalog_union_directory s h dir parts privateParts records privateRecords zones privateZones Dir Private).
assert(JoinFloor:catalog_address_floor dir rs zs floor).
{ destruct Floor as(Low & FloorRecord & Min);split;[exact Low|split;[intros p [O _];exact(FloorRecord p O)|]].
intros p j b k [O _] [(q & len & Known & L & U) _];specialize(Min p j q len O Known);lia. }
assert(JoinHeat:catalog_warm_rows s h (union_parts parts privateParts) rs zs msg).
{ destruct Heat as(C & warm & W & Each);split;[apply Protect;exact C|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(PeerLive & Tab);split;[exact PeerLive|intros b k Seg;apply Protect;exact(Tab b k Seg)]. }
assert(JoinPrivate:private_storage_apart registry R rs zs).
{ intros c k Src;destruct(Own c k Src)as(PR & PZ);split;[intros p [O _];exact(PR p O)|].
intros b len(p & j & [O _] & (q & size & Z & Low & High) & _).
destruct(PZ q size(ex_intro _ p(ex_intro _ j(conj O Z))));unfold segment_apart;lia. }
split;[exact T|exists h,(union_parts parts privateParts),rs,zs,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve.
all:try assumption.
- intros r I b k Seg;apply Protect;exact(Sep r I b k Seg).
- intros b k S;apply Protect;exact(Safe b k S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);repeat first[split;[apply Protect;assumption|]|apply Protect;assumption].
- split;[split;[apply Protect;exact Packet|exact JoinHeat]|split;[exists origin,registry,R;auto|exists ix]].
split;[exact Named|split;[exact Size|split;[exact Live|]]].
intros b len Seg;destruct(Guard b len Seg)as((p & m & Q & L & U) & RecordApart & ListApart).
split;[exists p,m;split;[now right|auto]|split].
+ intros ad [_ Known];exact(RecordApart ad Known).
+ intros ad k q cap [_ Known] [_ (v & size & Z & StartQ & EndQ)].
destruct(ListApart ad k v size Known Z);unfold segment_apart;lia.
Qed.
End Qz1805.

Module Qz1806.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz102e Qz103a Qzd60 Qz6a4 Qz8c5 Qzc0c Qzc08 Qzc09 Qzc06 Qz4a Qz670 Qz10bf Qz6a5.
Open Scope N_scope.
Import Parameters.
Import Qz8b7.
Import Qzd5a Qzcb7 Qze97 Qz107e Qzd5d Qz10e1 Qze96 Qze98 Qz5ad.
Import Qz10e2.
Import Qz159 Qz170d Qz378.
Definition builder_indices_apart ac st:=apart_from(instance_segments ac) st.
Lemma builder_indices_apart_sym ac st:builder_indices_apart ac st ->builder_indices_apart st ac.
Proof. intros A b n c k S T;specialize(A c k b n T S);unfold segment_apart in *;tauto. Qed.
Lemma builder_indices_apart_relocate {F}(s t:state 64 F)hp top a b a':
instance_ready s hp b ->instance_ready t top a' ->table_address a'=table_address a ->
(a'=a \/w2n hp<=w2n(array_keys(table_arrays_at a'))) ->
builder_indices_apart a b ->builder_indices_apart a' b.
Proof.
intros R A Addr Rel Before base len p k S P.
destruct(relocated_index_segment t hp top a a' base len A Addr Rel S)as[Old|New];[exact(Before base len p k Old P)|].
destruct(instance_span s hp b p k R P);right;lia.
Qed.
End Qz1806.

Module Qz1807.
Import Qz1803.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cd Qz11b8 Qz11b7 Qz11b3 Qz116d.

Import Qz17d3 Qz1155 Qz17db Qz17dc Qz1052 Qz170b Qzd5a Qz10e8 Qz378 Qz17dd Qz1102 Qz8b7 Qz4a Qz10e4 Qz111f Qz17cf Qz17a4 Qz107e Qz17d0 Qz1783 Qz17b5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz17f3 Qz1787 Qz178c Qz6aa Qz1458 Qzefe.
Import Qz17f4 Qz17fc Qz1801 Qz1805 Qz1806 Qz6f5 Qz11be Qz114b.
Definition named_storage_index_apart {F}(s:state 64 F)dst:=
forall hp ix r,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->instance_ready s hp r ->table_address r=dst ->builder_indices_apart r ix.
Theorem registered_block_insert_indexed_scan {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=read_mark_regions s t X in mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->table_address r=dst ->forall c k,instance_segments r c k ->X c k) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
named_storage_index_span s dir buf ->named_storage_index_apart s dst ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
storage_index_origin s t /\ named_storage_index_span t dir buf /\named_storage_index_apart t dst /\ load_table(memory t)tx 40=load_table(memory s)tx 40.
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
split;[|split;[exact(storage_index_origin_from_row s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(named_storage_index_span_from_instance t dir buf top item0 NamedT Ret (Span hp item0 H Named Ready60))|split]]].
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
End Qz1807.

Module Qz1808.
Import Qz1803.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1789 Qz16af Qz177c Qz15b8 Qzf0d Qz18 Qz1e Qze3 Qz54 Qz2ac Qz5 Qz3 Qze1 Qz81 Qz11e5 Qz1c3 Qz8f2 Qzce7 Qz10bc Qz64f Qz629 Qzd51 Qz6fe Qz8c Qzdf7 Qz23.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qz184 Qzdf6 Qz8b7 Qzd65 Qze97 Qze99 Qz1083 Qz874 Qz873 Qz178a Qzefe Qz670 Qzc08 Qz8c5 Qzc0c Qzc09 Qzed2 Qz159 Qzd4 Qzc06 Qz4a Qz6a5 Qz1 Qzd62 Qze9f Qzd60 Qz6a4 Qz378.
Import lemmas.
Import Qz17c8 Qz1148 Qz1147 Qzaa7 Qz16b0 Qz1030.
Import Qz17ca Qz1151 Qzdef Qzd5d Qzd5e Qz662 Qzd64 Qz8b7 Qz4a Qz8c3.
Import alignment.
Import Qzefe Qze98 Qz64c Qz672 Qz1045 Qz1148.
Import SourceSemantics Parameters.
Import Qz184 Qz4f Qz16b Qz17c Qz1101.
Import Qz17cb Qz17cc Qz17ce Qz17cd Qz11b8 Qz11b7 Qz11b3 Qz116d.

Import Qz17d3 Qz1155 Qz17db Qz17dc Qz1052 Qz170b Qzd5a Qz10e8 Qz378 Qz17dd Qz1102 Qz8b7 Qz4a Qz10e4 Qz111f Qz17cf Qz17a4 Qz107e Qz17d0 Qz1783 Qz17b5.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz17f3 Qz1787 Qz178c Qz6aa Qz1458 Qzefe.
Import Qz17f4 Qz8d5.
Import Qz1807 Qz17fc Qz1801 Qz1802 Qz6f5.
Lemma named_storage_span_frame {F}(s t:state 64 F)dir buf:
state_frame t=state_frame s ->named_storage_index_span s dir buf ->named_storage_index_span t dir buf.
Proof. intros E Old h r P N R;apply(Old h r);[change(heap_ptr_at(state_frame t)h)in P;now rewrite E in P|change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address r)))in N;now rewrite E in N|change(instance_ready(state_frame t)h r)in R;now rewrite E in R]. Qed.
Lemma named_storage_apart_frame {F}(s t:state 64 F)dst:
state_frame t=state_frame s ->named_storage_index_apart s dst ->named_storage_index_apart t dst.
Proof. intros E Old h ix r P N A B Id;apply(Old h ix r);[change(heap_ptr_at(state_frame t)h)in P;now rewrite E in P|change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)))in N;now rewrite E in N|change(instance_ready(state_frame t)h ix)in A;now rewrite E in A|change(instance_ready(state_frame t)h r)in B;now rewrite E in B|exact Id]. Qed.
Theorem account_read_mark_indexed_scan {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv (X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
named_storage_index_span s dir buf ->named_storage_index_apart s (load_table(memory s)bs 72) ->evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->
storage_index_origin s t /\named_storage_index_span t dir buf /\named_storage_index_apart t (load_table(memory t)bs 72) /\load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y,(forall b len,X b len ->Y b len) /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet) /\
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
destruct(registered_block_insert_indexed_scan en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first account_index_table spec _ aw addr (n2w 1) ret X Me Ie Cov Member InSpec eq_refl D S I T K V (named_storage_span_frame s en dir buf Entry Span)(named_storage_apart_frame s en _ Entry Away) Body)
as(FinalIx & Origin & SpanF & ApartF & ReadF).
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(registered_block_insert_storage en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first account_index_table spec _ aw addr (n2w 1) ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)
as(Final & W & top & row & Hp & R & Id & All).

set(Y:=read_mark_regions en fin X)in *.
assert(Cell:gas_cell fin bs 72=gas_cell en bs 72).
{ unfold gas_cell;apply(W bs 80);[left;left;left;left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:load_table(memory t)bs 72=table_address q).
{ change(load_table(memory(state_frame t))bs 72=table_address q);rewrite Exit;unfold load_table;change(theWord(gas_cell fin bs 72)=table_address q);rewrite Cell;change(theWord(gas_cell en bs(record_offset account_index_table))=table_address q);rewrite D;reflexivity. }
split;[exact(storage_index_origin_trans s en t (storage_index_origin_frame s en Entry)(storage_index_origin_trans en fin t Origin (storage_index_origin_frame fin t Exit)))|].
split;[exact(named_storage_span_frame fin t dir buf Exit SpanF)|split;[rewrite BindT;exact(named_storage_apart_frame fin t _ Exit ApartF)|split]].
- change(load_table(memory(state_frame t))tx 40=load_table(memory(state_frame s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(indexed_storage_ownership_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:instance_ready fin hp r)by(change(instance_ready(state_frame t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:gas_cell fin bs 72=Word(table_address r))by(change(gas_cell(state_frame t)bs 72=Word(table_address r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(reusable_address_unique fin hp top r row(fresh_instance_is_reusable fin hp r Rf)(fresh_instance_is_reusable fin top row R));change(gas_cell en bs 72=Word(table_address q))in D;congruence).
subst r;exact All.
Qed.
End Qz1808.

Module Qz1809.
Import Qz1803.
Import Qz8b7.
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
Import Qz10e9 Qz10e4 Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qz17ea Qz17ce Qz1783 Qz17b5 Qz11b8 Qz111f Qz17dd Qz1180 Qz17cf Qz17cd Qz11b3 Qz11b7.
Import Qz17f2 Qz17fc Qz1805 Qz1801 Qz6f5 Qz11be Qz107e Qz114b Qzc06.
Theorem account_witness_indexed_scan input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X en dir packet) ->
named_storage_index_span en dir buf ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_with last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X last dir packet) /\ storage_index_origin en last /\ named_storage_index_span last dir buf /\load_table(memory last)tx 40=load_table(memory en)tx 40.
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
intros b len a Seg C;pose proof(Slab b len Seg);pose proof(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD & _);apply Keep;unfold contained_word in C;lia. }
split;[|split;[exact(storage_index_origin_from_row en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(register_independent_storage_index last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60 (conj Ret Guard)).
refine(catalog_directory_piece_frame en last hp next dir parts parts records zones Dir Me Dom Byte Hn (proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:storage_index_private_reads en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(storage_private_reads_floor X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(storage_private_reads_bounds X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_ & _ & End).
apply Keep;unfold contained_word in C;lia.
- exact(named_storage_index_span_from_instance last dir buf next item NamedT Ret (Span hp item H Named Ready60)).
- unfold load_table;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h & os0 & fs0 & ws0 & Ptr & A & Lim & BT & TF & FM & MF & FP & _);
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1809.

Module Qz180a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import Qzd59 Qzd5d Qzcb7 Qzd46 Qz4f Qz159.
Theorem initialized_first_slab_layout input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b first bs pl rows n bo arr lo buf hp,reached Qz1e.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame b /\
(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
sourceBase<=w2n bs /\FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\prepared_block_tables first bs pl rows n bo arr /\
w2n sponge_frontier<=w2n bs /\w2n(block_key_address bs)+64<=w2n arr+128 /\
initialized_builder_tables first lo buf builder_rows /\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
88<=w2n lo /\sourceBase<=w2n lo /\heap_ptr_at first hp /\w2n buf+64<=w2n hp<=w2n heap_limit.
Proof.
intros D start Sys Cut U P.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)as M.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & At & First & Same & Which & J & W & Key & Hb & Block & Builders).
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Same W Block Key Hb
(initialized_system_key_address input ctxt s0 k first _ first D Root(reached_root _ _)) J Builders)as Prepared.
destruct(initialized_ordered_replay_block input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & top & ws & wslo & hi & base0 & r & Site & _ & H & Layout & O).
pose proof(unique_beacon_call_state start b b0(proj1 M)At Site)as <-.
destruct Layout as(_ & _ & Front & Early & _ & Ws & _ & Base & _);destruct W as(_ & B & _ & _ & Rlo & Rend & _).
rewrite B in Base;injection Base as <-;pose proof(proj1 O)as Before.
pose proof(proj1(proj2 Block))as BsKey;destruct Builders as(lo & buf & hp & Earlier & Ptr & Al & Size & Buf & Built).
destruct J as(h & key & log & rec & tab & _ & _ & _ & _ & _ & _ & _ & Sep & _).
exists b,first,bs,pl,rows,n,bo,arr,lo,buf,hp;refine(conj At(conj First(conj Same(conj Which(conj _(conj _(conj Prepared(conj _(conj _(conj Built(conj Buf(conj _(conj _(conj Ptr Size))))))))))))));try lia.
change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B.
Qed.
End Qz180a.

Module Qz180b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import Qzd59 Qzd5d Qzcb7 Qzd46 Qz4f Qz159.
Import Qz5ff Qz11e9 Qz11e7 Qz11e0 Qz628 Qz180a.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz11ed Qz600 Qz3b7.
Definition system_message_requirements {F}(start first:state 64 F)lower lo buf:=
slab_callee_ok sys_body first first lo buf(strlit "process_message_call") \/
(exists previous,lower=previous+1 /\msg_slab_sites start first lower lo buf).
Theorem first_system_incorporation_slab input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sys_body sys ->lower<=clock sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
exists b first lo buf,reached Qz1e.entry_call start beacon_call_site b /\reached beacon_call_site b sys_body first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
initialized_builder_tables first lo buf builder_rows /\FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
sourceBase<=w2n lo /\(exists hp,heap_ptr_at first hp /\w2n buf+64<=w2n hp<=w2n heap_limit) /\
forall fin rv,lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
system_message_requirements start first lower lo buf ->
exists before last,reached sys_body first system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\setup_inv first lo buf before.
Proof.
intros D start Sys Cut U P.
destruct(initialized_first_slab_layout input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & bs & pl & rows & n & bo & arr & lo & buf & hp & At & First & Same & Which & Low & Bs & Prepared & Front & Key & Builder & Buf & Lo & BaseLo & H & Size).
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Init:setup_inv first lo buf first).
{ split;[exact(path_mapped _ _ _ _ M Root)|split;[reflexivity|split;[intros a _ _;reflexivity|exists hp;split;[exact H|lia]]]]. }
exists b,first,lo,buf;refine(conj At(conj First(conj Same(conj Which(conj Builder(conj Buf(conj BaseLo(conj(ex_intro _ hp(conj H Size))_)))))))).
intros fin rv Time Run [Msg|(prev & -> & Sites)].
- exact(system_slab_arena input ctxt s0 k first fin lower bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Msg).
- exact(system_slab_sites input ctxt s0 k first fin prev bs pl rows n bo arr rv lo buf D Root U P Time Run Low Bs Prepared Front Key Builder Buf Lo Init Sites).
Qed.
End Qz180b.

Module Qz180c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Import Qze1 Qz1b3 Qz1b4.
Import Qz5d7 Qz5d5 Qz32d Qz330.
Import Qz5f7 Qz5c0 Qz3b3 Qz382 Qz67 Qz5f9 Qz4f Qz316.
Import alignment.

Import Qz5ff Qz5be Qzc54 Qz7c1 Qz3ac Qz3ad Qz333 Qz3ae Qz2db Qz334 Qz3ab.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Definition before_incorporation(p:prog 64):=match p with
|Seq(panLang.Call(Some(None,None))f []) _=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Lemma incorporation_frame_checks:
forallb(excluded_entry before_incorporation arena_family)(functions guestAst)=true /\
forallb(excluded_entry before_incorporation init_only)(functions guestAst)=true /\
forallb(excluded_entry before_incorporation writer_family)(functions guestAst)=true /\
check_marks [] sys_body=true /\writes_other_heap sys_body=true /\excludes_site mem_init_mark after_memory_init sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma incorporation_site_marked:before_incorporation system_incorporate_then_mark=true.
Proof. rewrite system_incorporate_shape;reflexivity. Qed.
Theorem incorporation_entry_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start system_incorporate_then_mark s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P At Time;destruct incorporation_frame_checks as(W & I & _).
refine(paired_source_arena before_incorporation start s _ lower W I eq_refl eq_refl _ _ _ M B U P incorporation_site_marked At Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem incorporation_heap_frontier {F}(first before:state 64 F)low:
code first=guest_table ->allocated_through low(globals first) ->reached sys_body first system_incorporate_then_mark before ->
allocated_through low(globals before).
Proof.
intros C Init At;destruct incorporation_frame_checks as(_ & _ & Table & Marks & Pure & No).
assert(NoInit:forall q y args,reached sys_body first q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from sys_body first low 0).
{ apply(all_saved_floors sys_body first low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property sys_body first lower (above_floor low) C (reachable_floor_writer sys_body first low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(reached_pointer_property sys_body first 0 (above_floor low) C (reachable_floor_writer sys_body first low C NoInit 0 Saved)
before_incorporation Table Init Pure _ _ At incorporation_site_marked(N.le_0_l _)).
Qed.
End Qz180c.

Module Qz180d.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz140a Qze2f.
Import Qzd59 Qzd5d Qzcb7 Qzd46 Qz4f Qz159.
Import Qz5ff Qz11e9 Qz11e7 Qz11e0 Qz628 Qz180a.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz180b Qz180c Qz11de Qz11df Qz8c7 Qz8b8 Qz5ff Qz63 Qz3ab Qzd5a.
Import Qz110b Qz189 Qz184 Qz4a.
Import Qzed2 Qz169c Qz1806 Qzc06 Qz10e4 Qzc08 Qz107e Qz670.
Definition named_builder_indices_apart {F}(s:state 64 F):=forall hp ac st,heap_ptr_at s hp ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ac)) ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp ac ->instance_ready s hp st ->builder_indices_apart ac st.
Example system_account_index_name:
forallb(Qz17c.entry_ok(builder_index_name false)Qz1051.after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)Qz1051.after_builder_name sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem system_slab_keeps_builder_pair {F}(s t:state 64 F)lo buf (hp top:word 64) p:
code s=guest_table ->reached sys_body s p t ->sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->
initialized_builder_tables s lo buf builder_rows ->slab_kept lo buf s t ->
memaddrs t=memaddrs s ->be t=be s ->w2n hp<=w2n top ->named_builder_indices_apart t.
Proof.
intros C At Low Fit Built Keep Dom Byte Grow.
destruct(initialized_builder_index_pair s lo buf hp Low Fit Built)as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(Move:forall r,instance_ready s hp r ->(forall b n,instance_segments r b n ->w2n lo<=w2n b /\ w2n b+n<=w2n buf) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Span;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b n a S Cell;pose proof(Span b n S);unfold contained_word in Cell;apply Keep;lia. }
pose proof(Sa (table_address ac)88 (or_introl(conj eq_refl eq_refl)))as LA.
pose proof(Ss (table_address st)88 (or_introl(conj eq_refl eq_refl)))as LS.
assert(Ar:instance_ready t top ac)by(apply(Move ac Ra);intros b n S;pose proof(Sa b n S);lia).
assert(Sr:instance_ready t top st)by(apply(Move st Rs);intros b n S;pose proof(Ss b n S);lia).
intros h a b Ptr N0 N1 R0 R1.
rewrite(proj2(reached_keeps_key _ _ (proj1 system_account_index_name) _ _ _ _ C (proj2 system_account_index_name) At)),Na in N0.
rewrite(proj1(system_reached_builder_globals s t p C At)),Ns in N1.
assert(a=ac)by(apply(reusable_address_unique t h top a ac(fresh_instance_is_reusable t h a R0)(fresh_instance_is_reusable t top ac Ar));now injection N0).
assert(b=st)by(apply(reusable_address_unique t h top b st(fresh_instance_is_reusable t h b R1)(fresh_instance_is_reusable t top st Sr));now injection N1).
subst a b;intros x k y l X Y;left;pose proof(Sa x k X);pose proof(Ss y l Y);lia.
Qed.
End Qz180d.

Module Qz180e.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz180d Qz1807 Qz1803 Qz17fa Qz17e1 Qz1806 Qzc08 Qz107e Qz159 Qz6f5 Qzd4 Qz670.
Open Scope N_scope.

Lemma builder_pair_from_origins {F}(s t:state 64 F):
builder_index_origin s t ->storage_index_origin s t ->named_builder_indices_apart s ->named_builder_indices_apart t.
Proof.
intros Ac St Old h a b P N M A B;destruct(Ac h a P A N)as(h0 & H & R & G);destruct(St h b P M B)as(h1 & H1 & G1 & R1).
unfold heap_ptr_at in H,H1;rewrite H in H1;injection H1 as <-;exact(Old h0 a b H G G1 R R1).
Qed.

Definition scan_index_separation {F}(s:state 64 F)bs :=
named_builder_indices_apart s /\ named_storage_index_apart s (load_table(memory s)bs 72).

Lemma scan_index_separation_from_coverage {F}(s t:state 64 F)bs:
storage_index_origin s t ->
(forall h item,heap_ptr_at t h ->instance_ready t h item ->
gas_cell t bs 72=Word(table_address item) \/ FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address item)) ->
forall W,account_index_tables_covered s bs W ->forall b len,instance_segments item b len ->W b len) ->
(exists tab,gas_cell t bs 72=Word tab) ->
scan_index_separation s bs ->scan_index_separation t bs.
Proof.
intros Origin Advance (tab & Cell) (Names & Block).
assert(Transfer:forall h st r,heap_ptr_at t h ->FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready t h st ->instance_ready t h r ->(gas_cell t bs 72=Word(table_address r) \/ FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address r))) ->builder_indices_apart r st).
{ intros h st r P Name Rs Rr Select;destruct(Origin h st P Name Rs)as(h0 & H & N & Ready).
intros b len c k S T.
refine(Advance h r P Rr Select (fun b len=>forall c k,instance_segments st c k ->segment_apart b len c k) _ b len S c k T).
Unshelve. intros p ac Hp A Choice.
unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
intros b0 n0 S0 c0 k0 T0;destruct Choice as[C|G];[|exact(Names h0 ac st H G N A Ready b0 n0 c0 k0 S0 T0)].
assert(Eq:table_address ac=load_table(memory s)bs 72)by(change(table_address ac=theWord(gas_cell s bs 72));now rewrite C).
exact(Block h0 st ac H N Ready A Eq b0 n0 c0 k0 S0 T0). }
split.
- intros h ac st P Na Ns A B;exact(Transfer h st ac P Ns B A (or_intror Na)).
- intros h st r P N B A Eq;apply(Transfer h st r P N B A);left.
change(table_address r=theWord(gas_cell t bs 72))in Eq;rewrite Cell in Eq;cbn in Eq;now rewrite Eq.
Qed.
End Qz180e.

Module Qz180f.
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
Import Qz170b Qz1782 Qz17ee Qz17e8 Qz17ef Qz177c Qzcdb.
Import Qz17f0 Qz17f1 Qz15b8.
Import Qz17f2 Qz17b5 Qz1783 Qzc08 Qz670 Qz159.
Import Qz17f5 Qz17f6 Qz17f7 Qz107e.
Import Qz17e5 Qz17f9 Qz171c Qz17fa Qz17fc Qz1801 Qz1802 Qz1808 Qz1809 Qz180e Qz1803 Qz6f5 Qz1807 Qz180d.
Lemma block_pointer_from_runtime {F}(s:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->exists tab,gas_cell s bs 72=Word tab.
Proof.
intros(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _).
destruct(row_binding_member s bs _ _ account_index_table Rows ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & _ & (S & _)).
exists(table_address q);exact(proj2 S).
Qed.
Lemma scan_index_separation_frame {F}(s t:state 64 F)bs:
state_frame t=state_frame s ->scan_index_separation s bs ->scan_index_separation t bs.
Proof.
intros E (A & B);split;[exact(builder_pair_from_origins s t (builder_index_origin_frame s t E)(storage_index_origin_frame s t E) A)|].
change(named_storage_index_apart t (load_table(memory(state_frame t))bs 72));rewrite E;exact(named_storage_apart_frame s t _ E B).
Qed.
Theorem initialized_prior_account_indexed_scan input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret (X:word 64->N->Prop) prefix:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
storage_index_origin s t /\named_storage_index_span t dir buf /\ scan_index_separation t bs /\ load_table(memory t)tx 40=load_table(memory s)tx 40 /\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(covers_runtime_lookup s bs tx msg owns X ->covers_runtime_lookup t bs tx msg owns Y) /\builder_index_origin s t /\block_index_covered t bs Y /\registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[exact(storage_index_origin_frame s t Eq)|]. split;[exact(named_storage_span_frame s t dir buf Eq Span)|split;[exact(scan_index_separation_frame s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>load_table(memory z)tx 40) Eq)|]]].
exists X;split;[auto|];split;[exact(lookup_coverage_same_frame s t bs tx msg owns X Eq)|];split;[exact(builder_index_origin_frame s t Eq)|split;[exact(block_index_covered_frame s t bs X Eq Cover)|]];exact(indexed_storage_ownership_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(indexed_storage_ownership_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,heap_ptr_at en h ->instance_ready en h r ->gas_cell en bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(heap_ptr_at(state_frame en)hp)in Hp;now rewrite Entry in Hp|change(instance_ready(state_frame en)hp r)in R;now rewrite Entry in R|change(gas_cell(state_frame en)bs 72=Word(table_address r))in S;now rewrite Entry in S]. }
destruct(account_read_mark_indexed_scan en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE (named_storage_span_frame s en dir buf Entry Span)(proj2(scan_index_separation_frame s en bs Entry InitialSep)) Exec)as(OriginM & SpanM & ApartM & WM & Y & Ext & Reg & Block).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(registered_scan_with_tables fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(account_mark_keeps_builder_index en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me (registered_scan_with_tables en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te) In Exec)as Am.
pose proof(account_witness_keeps_builder_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(account_witness_keeps_block_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(account_witness_indexed_scan input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D (reached_trans _ _ _ _ _ _ Root To) Nb L F I U P (Ext _ _ Xprefix) Wide (indexed_storage_ownership_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(named_storage_span_frame fin before dir buf Next SpanM) RunW ltac:(lia))as(Done & OriginW & SpanW & WW).
assert(SepF:scan_index_separation fin bs)by(exact(conj(builder_pair_from_origins en fin Am OriginM (proj1(scan_index_separation_frame s en bs Entry InitialSep))) ApartM)).
assert(SepW:scan_index_separation last bs).
{ apply(scan_index_separation_from_coverage before last bs OriginW);[|exact(block_pointer_from_runtime last bs tx msg fence first owns (proj1 Done))|exact(scan_index_separation_frame fin before bs Next SepF)].
intros h r P0 R0 [B0|N0] W Older.
- destruct(Bw h r P0 R0 B0)as(h0 & Ptr & R & B1);exact(Older h0 r Ptr R (or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0 & Ptr & R & N1);exact(Older h0 r Ptr R (or_intror N1)). }
split;[exact(storage_index_origin_trans s en _ (storage_index_origin_frame s en Entry) (storage_index_origin_trans en fin _ OriginM (storage_index_origin_trans fin before _ (storage_index_origin_frame fin before Next) (storage_index_origin_trans before last _ OriginW (storage_index_origin_frame last t Exit)))))|].
split;[exact(named_storage_span_frame last t dir buf Exit SpanW)|split;[exact(scan_index_separation_frame last t bs Exit SepW)|split]].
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
End Qz180f.

Module Qz1810.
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
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz1783 Qz17b5 Qz17b8 Qz17c6.
Import Qzc06 Qz1801 Qz17ff.
Example vector_storage_index_closed:forallb(Qz17c.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_vector_keeps_indexed_storage_registration {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
registered_scan_with z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X z dir packet).
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained.
pose proof(forget_registered_storage_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
pose proof(scan_keeps_registered_tables start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Low Tables Rx Capture Retained)as Next.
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
split;[exact(proj1 Next)|].
eapply transport_growing_packet_catalog;[exact Cat|exact Dom|exact Byte|exact(run_keeps_key _ _ vector_index_closed (cmd,u) Code (Ks false) _ _ Run)|].
intros hp parts records zones old fresh Dir Regions T G Sep ((Packet & Warm) & Storage & ix & Named & Width & Ready & Safe).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & Msg & Top & _).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(scan_catalog_key_operand u tx h old fresh _ parts records zones T G Sep Key)as Operand.
destruct(storage_vector_function start en u z cmd h dir parts records zones rv X packet Body M Base Root (reached_trans _ _ _ _ _ _ Build Here) Storage Dir
ltac:(intros key K;destruct(Operand key K);auto) Run)as(top & more & rs & zs & Grow & Step & End & Done).
destruct(vector_directory_and_protected_words start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) Operand)
as(_top & _parts & _rs & _zs & _ & _ & _ & Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
- split;[exact(proj1(registered_packet_after_growth u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End))|].
exact(catalog_warm_rows_after_growth u z h top dir parts records zones more rs zs msg Dir Step (proj1 Grow) Dom Byte Warm Keep).
- split;[exact Done|exists ix];split;[rewrite(run_keeps_key _ _ vector_storage_index_closed (cmd,u) Code (Ks true) _ _ Run);exact Named|split;[exact Width|split]].
+ destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame u z h top _ _ _ (table_lanes ix) _ Live (proj1 Grow) W eq_refl Dom Byte).
intros p len a S C;exact(Keep p len a (Safe p len S) C).
+ intros p len S;exact(catalog_protected_region_after_growth h _ _ _ _ _ _ _ _ (Safe p len S)(proj2(instance_span u h ix p len Ready S))Step).
Qed.
End Qz1810.

Module Qz1811.
Import Qz1803.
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
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz1783 Qz17b5 Qz17b8 Qz17c6.
Import Qzc06 Qz1801 Qz17ff.
Import Qz1810 Qz17fc Qz6f5.
Theorem account_vector_storage_index_span {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->
named_storage_index_span u dir buf ->storage_index_origin u z /\ named_storage_index_span z dir buf /\load_table(memory z)tx 40=load_table(memory u)tx 40.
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
- apply(named_storage_index_span_from_instance z dir buf top ix);[rewrite(run_keeps_key _ _ vector_storage_index_closed (cmd,u) Code (Ks true) _ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia) Operand)as(_top & _parts & _rs & _zs & _ & _ & _ & Keep).
unfold load_table;rewrite(Keep tx 72 _ (proj1(proj2 Regions)));[reflexivity|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia].
Qed.
End Qz1811.

Module Qz1812.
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
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Import Qz17e7 Qz180f Qz17fc Qz1801 Qz1802 Qz1808 Qz180e Qz1803 Qz6f5 Qz1811 Qz1810.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=
forall hp st,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp st ->forall b len,instance_segments st b len ->X b len.
Lemma named_storage_coverage_origin {F}(s t:state 64 F)(X Y:word 64->N->Prop):
storage_index_origin s t ->(forall b n,X b n ->Y b n) ->named_storage_index_covered s X ->named_storage_index_covered t Y.
Proof.
intros O Ext Cover hp st H N R b len Seg;destruct(O hp st H N R)as(h & P & G & Live);apply Ext;exact(Cover h st P G Live b len Seg).
Qed.
Import Qz17fb Qz17d6.
Lemma first_beacon_storage_index_coverage {F}(s:state 64 F)dir buf packet:
initial_physical_storage_index s dir buf packet ->named_storage_index_covered s(first_beacon_physical_regions s dir buf packet).
Proof.
intros(h & ix & H & Named & Width & Ready & Guard) hp st P N R b len Seg.
assert(st=ix)by(apply(reusable_address_unique s hp h st ix (fresh_instance_is_reusable s hp st R)(fresh_instance_is_reusable s h ix Ready));rewrite Named in N;now injection N).
subst st;exact(proj2(proj2(Guard b len Seg))).
Qed.
Definition indexed_account_scan_state {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X u dir packet) /\
named_storage_index_span u dir buf /\scan_index_separation u bs /\w2n buf<=w2n(load_table(memory u)tx 40) /\named_storage_index_covered u X.
Lemma indexed_account_scan_frame {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
state_frame v=state_frame u -> indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
indexed_account_scan_state v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E (Reg & Span & S & Ptr & Cov);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(named_storage_span_frame u v dir buf E Span)|split;[exact(scan_index_separation_frame u v bs E S)|]]].
split;[change(w2n buf<=w2n(load_table(memory(state_frame v))tx 40));now rewrite E|exact(named_storage_coverage_origin u v X X (storage_index_origin_frame u v E)(fun _ _ H=>H) Cov)].
Qed.
End Qz1812.

Module Qz1813.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import Qz1 Qz2ac Qze3 Qze1 Qz5.
Import finite_map.
Import Qze97 Qze99 Qz54 Qz670 Qz1321 Qz171c Qzf0d Qz11bd Qzc08 Qzd60 Qz10e4 Qzed2 Qzd5d Qz6a5 Qz6aa Qz159 Qzd4 Qz184 Qz107e Qz178f Qz81 Qz18 Qz1e Qz1052 Qz4f Qzc06 Qz378.
Open Scope N_scope.

Lemma segment_apart_from_word_cover (base other:word 64) len size (X:word 64->N->Prop):
8<=len ->w2n base+len<=dimword 64 ->0<size ->
(forall a,contained_word base len a ->exists b n,X b n /\contained_word b n a) ->
(forall b n,X b n ->segment_apart b n other size) ->segment_apart base len other size.
Proof.
intros Min End Pos Cover Away.
set(x:=N.max(w2n base)(N.min(w2n other)(w2n base+len-8))).
assert(B:w2n(n2w x:word 64)=x)by(rewrite w2n_n2w,N.mod_small;unfold x;lia).
destruct(Cover (n2w x) ltac:(unfold contained_word;rewrite B;unfold x;lia))as(p & cap & Own & Word).
specialize(Away p cap Own);unfold contained_word in Word;rewrite B in Word;unfold x in Word;unfold segment_apart in *;lia.
Qed.
Lemma block_row_apart_from_covered_index {F}(s t:state 64 F)bs tx msg fence first region X hp top r st:
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
heap_ptr_at s hp ->reusable_instance_ready s hp r ->gas_cell s bs 72=Word(table_address r) ->
instance_ready t top st ->apart_from X st ->apart_from(instance_segments r)st.
Proof.
intros(h & os & fs & ws & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & Gr & _) Cover H R Field Ready Apart.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(row_binding_member s bs _ _ account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs & q & ys & E & (_ & Slot) & _).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite E;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr q J)) R);change(gas_cell s bs 72=Word(table_address q))in Slot;rewrite Field in Slot;now injection Slot);subst q.
destruct R as(L & W & Wide & Live);destruct Ready as(Lt & Wt & Sz & Ct).
intros b n c k Seg Other;destruct(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b n Seg)as(_ & Mn & Fit).
pose proof(table_contents_segments t top _ _ _ _ Ct Lt Sz c k Other)as(_ & Mk & _).
apply(segment_apart_from_word_cover b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Apart p len c k O Other)].
intros a Cell;eapply(Cover hp os fs ws H Bl Tr Wa Gr);right;right;right;exists r,b,n;auto.
Qed.

Definition row_apart_from_storage_index {F}(s:state 64 F)row:=
forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->apart_from(instance_segments row)ix.
Lemma row_apart_storage_frame {F}(s t:state 64 F)row:
state_frame t=state_frame s ->row_apart_from_storage_index s row ->row_apart_from_storage_index t row.
Proof.
intros E Old h ix P N R;apply(Old h ix);[change(heap_ptr_at(state_frame t)h)in P;now rewrite E in P|change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)))in N;now rewrite E in N|change(instance_ready(state_frame t)h ix)in R;now rewrite E in R].
Qed.
Theorem allocation_block_row_separation {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X r:
mapped initial ->base_addr initial=n2w Parameters.sourceBase ->reached Qz1e.entry_call initial(index_record_alloc true)s ->
heap_ptr_at s hp ->alignment.aligned 3 hp ->w2n hp<=w2n heap_limit ->Parameters.sourceBase<=w2n hp ->
88<=w2n buf ->w2n buf+64<=w2n hp ->alignment.aligned 3 buf ->has_word s(mlstring.strlit "kb")buf ->
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall b n,X b n ->segment_apart b n buf 64) ->storage_index_live s hp buf X ->
runtime_tables_owning s bs tx msg fence first region ->covers_runtime_lookup s bs tx msg region X ->
reusable_instance_ready s hp r ->gas_cell s bs 72=Word(table_address r) ->
evaluate(index_record_alloc true,s)=(Some(panSem.Return ret),t) ->row_apart_from_storage_index t r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover R Field Run.
destruct(storage_allocation_runtime initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)
as((top & P & A & Grow & next & Name & Width & Ready & Apart) & _).
intros h ix _ N Ri;assert(ix=next)by(apply(reusable_address_unique t h top ix next(fresh_instance_is_reusable t h ix Ri)(fresh_instance_is_reusable t top next Ready));rewrite Name in N;now injection N).
subst ix;refine(block_row_apart_from_covered_index s t bs tx msg fence first region X hp top r next Tables Cover H R Field Ready _).
intros b n c k Z Seg;exact(Apart b n c k (or_introl Z) Seg).
Qed.
End Qz1813.

Module Qz1814.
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
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Import Qz17e7 Qz171d Qz17e4 Qz17e2 Qz8c.
Import Qz17d3 Qzc06.
Theorem storage_workspace_after_block_mark {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
(forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->gas_cell t msg(record_offset spec)=gas_cell s msg(record_offset spec)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall p,((exists os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address p))) ->gas_cell s bs 72<>Word(table_address p) ->unchanged_index_header s t(table_address p)) ->
(forall hp top r q,heap_ptr_at s hp ->heap_ptr_at t top ->instance_ready s hp r ->instance_ready t top q ->
gas_cell s bs 72=Word(table_address r) ->table_address q=table_address r ->q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
account_scan_workspace t bs tx buf arr msg owns(read_mark_regions s t X).
Proof.
intros (Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Span & Name & Width & Start & Ready & Rest)
(_ & top & ps & rs & zs & oldt & fresht & it & Pt & Dt & Bt & Tt & Gt & StrongT & RestT) ((Key & TxCoverage) & Buf & Prefix & Index & Cover) Bs Tx Msg NameEq Peer Reloc.
set(Y:=read_mark_regions s t X);assert(Ext:forall b len,X b len ->Y b len)by(intros;now left).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & mark & ys & E & Slot & _).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
pose proof(Strong mark(in_or_app _ _ _ (or_introl Old))(or_introl Old))as R.
pose proof(proj2 Slot)as Field;change(gas_cell s bs 72=Word(table_address mark))in Field.
destruct(row_binding_member t bs _ _ account_index_table Bt Member)as(xs1 & qt & ys1 & E1 & SlotT & _).
assert(OldT:List.In qt oldt)by(rewrite E1;apply in_elt).
pose proof(StrongT qt(in_or_app _ _ _ (or_introl OldT))(or_introl OldT))as Rt.
pose proof(proj2 SlotT)as FieldT;change(gas_cell t bs 72=Word(table_address qt))in FieldT.
pose proof(Bs account_index_table Member)as Bs72;change(gas_cell t bs 72=gas_cell s bs 72)in Bs72.
assert(Eq:table_address qt=table_address mark)by congruence.
assert(CoverMark:forall h q,reusable_instance_ready t h q ->table_address q=table_address mark ->forall b len,instance_segments q b len ->Y b len).
{ intros h q Q Loc;assert(q=qt)by(apply(reusable_address_unique t h top q qt Q(fresh_instance_is_reusable t top qt Rt));congruence).
subst q;exact(read_mark_relocated_segments s t hp top X mark qt H Pt Rt Eq (Reloc hp top mark qt H Pt R Rt Field Eq)(Index hp mark H R(or_introl Field))). }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Wa & Gr & _).
assert(Class:forall p q h,(List.In p((os++fs)++ws) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address p))) ->reusable_instance_ready s hp p ->reusable_instance_ready t h q ->table_address q=table_address p ->
q=p \/forall b len,instance_segments q b len ->Y b len).
{ intros p q h Track P Q Loc;destruct(classical_dec(table_address p=table_address mark))as[Same|Diff].
- right;apply(CoverMark h q Q);congruence.
- left;apply(unchanged_row_header_identity s t hp h p q P Q Loc);apply Peer;[destruct Track as[J|N];[left;exists os,fs,ws;auto|now right]|congruence]. }
assert(Ct:covers_runtime_lookup t bs tx msg owns Y)by(exact(lookup_coverage_row_changes s t bs tx msg owns hp os fs ws X Y H Bl Tr Wa Gr Cover Ext Bs Tx Msg
(fun p q h J _ Q Eq=>Class p q h(or_introl J)(proj1(proj1 Gr p J)) Q Eq))).
refine(conj(conj(Ext _ _ Key) _)(conj(Ext _ _ Buf)(conj(Ext _ _ Prefix)(conj _ Ct)))).
- intros h q Ph Q FieldHere;set(sp:=Build_record_table 40 52 56 8);assert(InS:List.In sp tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ sp Tr InS)as(us & p & vs & Ex & Fs & _).
assert(J:List.In p((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Ex;apply in_elt).
pose proof(proj1(proj1 Gr p J))as P;pose proof(proj2 Fs)as F0;change(gas_cell s tx 40=Word(table_address p))in F0.
pose proof(Tx sp InS)as Same;change(gas_cell t tx 40=gas_cell s tx 40)in Same.
destruct(Class p q h(or_introl J) P Q ltac:(congruence))as[->|New];[intros b len I;apply Ext;exact(TxCoverage hp p H P F0 b len I)|exact New].
- intros h q Ph Q [Post|Post].
+ apply(CoverMark h q(fresh_instance_is_reusable t h q Q));congruence.
+ assert(EqI:table_address q=table_address ix)by(rewrite NameEq,Name in Post;now injection Post).
destruct(Class ix q h(or_intror Name)(fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable t h q Q)EqI)as[->|New];[intros b len I;apply Ext;exact(Index hp ix H Ready(or_intror Name)b len I)|exact New].
Qed.
End Qz1814.

Module Qz1815.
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
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Import Qz17e7 Qz171d Qz17e4 Qz17e2 Qz8c.
Import Qz17d3 Qzc06.
Import Qz1814 Qz1055.
Theorem storage_workspace_from_returned_read_row {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
(forall spec,List.In spec(block_rows++[account_index_table]) ->gas_cell t bs(record_offset spec)=gas_cell s bs(record_offset spec)) ->
(forall spec,List.In spec tx_rows ->gas_cell t tx(record_offset spec)=gas_cell s tx(record_offset spec)) ->
(forall spec,List.In spec message_access_rows ->gas_cell t msg(record_offset spec)=gas_cell s msg(record_offset spec)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall p,((exists os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address p))) ->gas_cell s bs 72<>Word(table_address p) ->unchanged_index_header s t(table_address p)) ->
heap_ptr_at s cap ->retained_read_row s cap bo output bs row ->
(exists top q,heap_ptr_at t top /\table_address q=table_address row /\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t top bo output bs q) ->
account_scan_workspace t bs tx buf arr msg owns(read_mark_regions s t X).
Proof.
intros S T W Bs Tx Msg Name Peer H Row(top & new & Pt & Addr & Loc & Ret).
apply(storage_workspace_after_block_mark s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X S T W Bs Tx Msg Name Peer).
intros hp h r q Hr Hq Ri Qi Field E.
assert(hp=cap)by(unfold heap_ptr_at in H,Hr;rewrite H in Hr;now injection Hr);subst hp.
destruct Row as(_ & (_ & Field0) & _ & _ & _ & Ready & _).
assert(r=row)by(apply(reusable_address_unique s cap cap r row(fresh_instance_is_reusable s cap r Ri)Ready);congruence);subst r.
destruct Ret as(_ & _ & _ & _ & _ & ReadyT & _).
assert(q=new)by(apply(reusable_address_unique t h top q new(fresh_instance_is_reusable t h q Qi)ReadyT);congruence);now subst q.
Qed.
End Qz1815.

Module Qz1816.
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
Definition storage_peer_region {F}(s:state 64 F)bs tx msg b len:Prop:=
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/
exists p, b=table_address p /\len=88 /\gas_cell s bs 72<>Word b /\
((exists os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows ws /\List.In p((os++fs)++ws)) \/FLOOKUP(globals s)(builder_index_name false)=Some(ValWord b)).
Local Example storage_index_keeps_account_index:
forallb(Qz17c.entry_ok(builder_index_name false)after_builder_name)(functions guestAst)=true /\
keeps_key(builder_index_name false)after_builder_name(function_body guestFn_idx_start_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem storage_workspace_from_peer_words {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output rv:
mapped s ->evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
owns_kept(storage_peer_region s bs tx msg)s t ->
heap_ptr_at s cap ->retained_read_row s cap bo output bs row ->
(exists top q,heap_ptr_at t top /\table_address q=table_address row /\(q=row \/w2n cap<=w2n(array_keys(table_arrays_at q))) /\retained_read_row t top bo output bs q) ->
account_scan_workspace t bs tx buf arr msg owns(read_mark_regions s t X).
Proof.
intros M Run S T W Keep H Row Ret.
pose proof(proj1 S)as(h & os & fs & ws & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
assert(Word:forall p len off,storage_peer_region s bs tx msg p len ->off+8<=len ->w2n p+len<=dimword 64 ->gas_cell t p off=gas_cell s p off).
{ intros p len off Reg Bound Fit;unfold gas_cell;apply(Keep p len _ Reg);unfold contained_word;rewrite frame_slot_offset by lia;lia. }
eapply(storage_workspace_from_returned_read_row s t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X cap row output S T W);try eassumption.
- intros spec J;apply(Word bs 80);[left;auto| |pose proof(w2n_lt tx);lia].
apply in_app_or in J as[J|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ J)|reflexivity].
- intros spec J;apply(Word tx 72);[right;left;auto| |pose proof(w2n_lt fence);lia].
unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate || reflexivity.
- intros spec J;apply(Word msg 176);[right;right;left;auto| |pose proof(w2n_lt first);lia].
destruct J as[<-|[<-|[]]];vm_compute;discriminate || reflexivity.
- destruct storage_index_keeps_account_index as(Closed & AtKey);exact(run_keeps_key _ _ Closed (_,s)(proj1 M)AtKey _ _ Run).
- intros p Track Apart a C;apply(Keep(table_address p)88 a);[right;right;right;exists p;auto|exact C].
Qed.
End Qz1816.

Module Qz1817.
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
Import Qz1816 Qz17fa Qz6f5.
Lemma storage_peer_account_origin {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
owns_kept(storage_peer_region s bs tx msg)s t ->builder_index_origin s t.
Proof.
intros(_ & hp & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Span & Name & Width & Start & Ready & _) Names Keep h q P R N.
rewrite Names,Name in N;injection N as Eq.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Bl Member)as(xs & mark & ys & E & Slot & W & Str).
assert(Old:List.In mark old)by(rewrite E;apply in_elt).
assert(Im:List.In mark(old++fresh))by(apply in_or_app;now left).
assert(Away:gas_cell s bs 72<>Word(table_address ix)).
{ intro Bad;pose proof(proj2 Slot)as Field;change(gas_cell s bs 72=Word(table_address mark))in Field.
assert(mark=ix)by(apply(reusable_address_unique s hp hp mark ix (proj1(proj1 G mark Im))(fresh_instance_is_reusable s hp ix Ready));congruence).
subst mark;change(table_bytes ix=20)in W;lia. }
assert(Q:q=ix).
{ apply(unchanged_row_header_identity s t hp h ix q (fresh_instance_is_reusable s hp ix Ready)(fresh_instance_is_reusable t h q R));[congruence|].
intros a C;apply(Keep (table_address ix)88 a);[right;right;right;exists ix;auto 8|exact C]. }
subst q;exists hp;auto.
Qed.
End Qz1817.

Module Qz1818.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz1813 Qz1817 Qz180e Qz180d Qz1806 Qz1807 Qz17fa Qz6f5 Qze97 Qzed2 Qz10e4 Qzc08 Qzd4 Qz159 Qz107e Qz4f Qzc06 Qz670.
Open Scope N_scope.

Theorem updated_storage_index_separation {F}(s t:state 64 F)bs hp top ix next old q:
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
gas_cell s bs 72=Word(table_address old) ->instance_ready s hp old ->
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address next)) ->instance_ready t top next ->
table_address next=table_address ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->
gas_cell t bs 72=Word(table_address q) ->reusable_instance_ready t top q ->
(q=old \/row_apart_from_storage_index t q) ->builder_index_origin s t ->scan_index_separation s bs ->
scan_index_separation t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class A (Pair & Block).
assert(Identify:forall h st,FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) ->instance_ready t h st ->st=next).
{ intros h st N R;apply(reusable_address_unique t h top st next(fresh_instance_is_reusable t h st R)(fresh_instance_is_reusable t top next Rnext));rewrite Nt in N;now injection N. }
split.
- intros h a st H Na Ns Ra Rs;rewrite(Identify h st Ns Rs).
destruct(A h a H Ra Na)as(h0 & P0 & Ra0 & Na0);unfold heap_ptr_at in P0,P;rewrite P in P0;injection P0 as <-.
apply builder_indices_apart_sym;apply(builder_indices_apart_relocate s t hp top ix a next Ra0 Rnext Loc Move).
exact(builder_indices_apart_sym a ix (Pair hp a ix P Na0 Nx Ra0 Rx)).
- intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(table_address r=theWord(gas_cell t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(reusable_address_unique t h top r q(fresh_instance_is_reusable t h r Rr)Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite <-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply builder_indices_apart_sym;apply(builder_indices_apart_relocate s t hp top ix old next Rold Rnext Loc Move).
apply builder_indices_apart_sym;apply(Block hp ix old P Nx Rx Rold);change(table_address old=theWord(gas_cell s bs 72));now rewrite Read.
Qed.
End Qz1818.

Module Qz1819.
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
Import Qz15bc Qz15bb Qz15ba Qz116c Qz1094 Qz107e Qz15b7 Qz17c Qz10e3 Qz1180.
Import Qz16ac Qz16ae Qzd65 Qz114d.
Import Qz16af Qz177c Qz177d Qz1455 Qz105f Qz1454 Qz1010 Qz64f Qz64e.
Import Qz177e Qz1781 Qz170b Qz1782.
Import Qz1783 Qz17b5.
Import Qz17d7.
Import Qz17e1 Qz17e3.
Import Qz17e5 Qz171c Qz17e6.
Import Qz17e7 Qz171d Qz17e4 Qz17e2 Qz8c.
Import Qz1812 Qz1803 Qz180e Qz180f Qz1818 Qz1801 Qz1802 Qz6f5 Qz11bd.
Definition storage_index_header_floor {F}(s:state 64 F)(bs:word 64):=
forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s h ix ->w2n bs<=w2n(table_address ix).
Definition indexed_storage_loop_state {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
registered_scan_with s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(indexed_storage_scan_ownership X s dir packet) /\
named_storage_index_covered s X /\scan_index_separation s bs /\storage_index_header_floor s bs.
Lemma storage_index_header_origin {F}(s t:state 64 F)bs:
storage_index_origin s t ->storage_index_header_floor s bs ->storage_index_header_floor t bs.
Proof. intros Orig Bound h ix P N R;destruct(Orig h ix P N R)as(h0 & H & G & Ready);exact(Bound h0 ix H G Ready). Qed.
Lemma indexed_storage_loop_frame {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
state_frame t=state_frame s ->indexed_storage_loop_state s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
indexed_storage_loop_state t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E (Reg & Cov & Sep & Floor);pose proof(storage_index_origin_frame s t E)as O.
exact(conj(indexed_storage_ownership_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)(conj(named_storage_coverage_origin s t X X O(fun _ _ A=>A) Cov)(conj(scan_index_separation_frame s t bs E Sep)(storage_index_header_origin s t bs O Floor)))).
Qed.
Theorem indexed_storage_writer_frame {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
indexed_storage_loop_state s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
registered_scan_with t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(indexed_storage_scan_ownership X t dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->owns_kept X s t ->
indexed_storage_loop_state t bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros (Initial & Cov & Sep0 & Floor0) Done (_ & Buf & Prefix & Index & Cover) Nt Nf Keep.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Span & Name & Width & Start & Ready & Rest).
destruct Rest as(_ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & Size & Rst & Cst) & _).
assert(Origin:storage_index_origin s t).
{ intros top q P N R;rewrite Nt,Nx in N;injection N as Eq.
assert(q=st)by(apply(unchanged_row_header_identity s t hp top st q(fresh_instance_is_reusable s hp st Rst)(fresh_instance_is_reusable t top q R));[congruence|intros a C;exact(Keep _ _ a(Cov hp st H Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) C)]).
subst q;exists hp;auto. }
refine(conj Done(conj(named_storage_coverage_origin s t X X Origin(fun _ _ A=>A) Cov)(conj _ (storage_index_header_origin s t bs Origin Floor0)))).
apply(scan_index_separation_from_coverage s t bs Origin);[|exact(block_pointer_from_runtime t bs tx msg fence first owns (proj1 Done))|exact Sep0].
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Warm & Gr & Recover).
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs & row & ys & Er & Bound & _).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:instance_ready s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
intros top q P R Select W CW;refine(account_index_covered_words s t hp bs row ix W H Rdy Ready (proj2 Bound) Name _ Nf _ _ CW top q P R Select).
- unfold gas_cell;destruct(Cover hp os fs ws H Bl Tr Warm Gr (bs+n2w 72)%w ltac:(left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia))as(b & len & O & C);exact(Keep b len _ O C).
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _ (or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _ (or_introl(conj eq_refl eq_refl)))C).
Qed.
End Qz1819.

Module Qz181a.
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
Open Scope N_scope.
Import Qz4f.
Import Qz10e4.
Import Qz11bd.
Import Qz670.
Import Qz6a5.
Import Qz54.
Import Qz107e.
Import Qze97.
Import Qz159.
Import Qz1819 Qz15c5 Qz17e4 Qzed2 Qze98 Qz1321 Qz171c Qz17e7 Qz17e2 Qz1801 Qz1783 Qz15bc Qz10e1 Qzc0c Qz8c5 Qz6aa Qzc08 Qzd4 Qz4a Qz184.

(* S1-S3 for the live storage index against every reusable-ready block/tx row list: the
   address floor, apartness from the builder-protected segments and from the key buffer. *)
Definition storage_index_protected {F}(s:state 64 F)(bs tx buf arr:word 64):=
forall hp old fresh ix,heap_ptr_at s hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
(forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r) ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
w2n arr+128<=w2n(table_address ix) /\apart_from(builder_protected_segments bs tx(old++fresh))ix /\
apart_from(fun b len=>b=buf /\len=64)ix.

Lemma storage_index_protected_frame {F}(s t:state 64 F)bs tx buf arr:
state_frame t=state_frame s ->storage_index_protected s bs tx buf arr ->storage_index_protected t bs tx buf arr.
Proof.
intros E P hp old fresh ix H B T R G I.
change(heap_ptr_at(state_frame t)hp)in H;
change(List.Forall2(represents_block_row(state_frame t)bs)(block_rows++[account_index_table])old)in B;
change(List.Forall2(represents_block_row(state_frame t)tx)tx_rows fresh)in T;
change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)))in G;
change(instance_ready(state_frame t)hp ix)in I;rewrite E in H,B,T,G,I.
assert(Dom:memaddrs s=memaddrs t)by(exact(f_equal(fun z=>memaddrs z)(eq_sym E))||(change(memaddrs(state_frame s)=memaddrs(state_frame t));now rewrite E)).
assert(Be:be s=be t)by(change(be(state_frame s)=be(state_frame t));now rewrite E).
assert(Mem:memory s=memory t)by(change(memory(state_frame s)=memory(state_frame t));now rewrite E).
refine(P hp old fresh ix H B T _ G I).
intros r In;destruct(R r In)as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame t s hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.

Lemma reusable_rows_unique {F}(s:state 64 F)h1 h2 base specs xs ys:
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row s base)specs ys ->
(forall r,List.In r xs ->reusable_instance_ready s h1 r) ->(forall r,List.In r ys ->reusable_instance_ready s h2 r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:represents_block_row s base spec ?peer|-_=>
assert(E:r=peer)by(apply(reusable_address_unique s h1 h2 r peer(Rx r(or_introl eq_refl))(Ry peer(or_introl eq_refl)));
destruct Bound as((_ & A) & _);destruct Other as((_ & B) & _);unfold gas_cell in A,B;congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.

Lemma represents_list_kept {F}(s t:state 64 F)base specs xs(len:N):
memaddrs t=memaddrs s ->w2n base+len<dimword 64 ->(forall spec,List.In spec specs ->record_offset spec+8<=len) ->
(forall a,contained_word base len a ->memory t a=memory s a) ->
List.Forall2(represents_block_row s base)specs xs ->List.Forall2(represents_block_row t base)specs xs.
Proof.
intros D Fit Off K X;induction X as[|spec r rest xs((M & G) & W) X IH];constructor.
- split;[split;[now rewrite D|]|exact W].
unfold gas_cell in *;rewrite K;[exact G|].
pose proof(Off spec(or_introl eq_refl));unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply IH;intros q I;apply Off;now right.
Qed.

Lemma block_offsets:forall spec,List.In spec(block_rows++[account_index_table]) ->record_offset spec+8<=80.
Proof. intros spec I;cbn[block_rows account_index_table List.app List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
Lemma tx_offsets:forall spec,List.In spec tx_rows ->record_offset spec+8<=72.
Proof. intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.

(* The generic storage-tail step: a step that keeps the owned cells X, with the loop state at both
   ends and the workspace at the start, keeps S1-S3. *)
Theorem storage_index_protected_step {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
memaddrs v=memaddrs u ->be v=be u ->owns_kept X u v ->
indexed_storage_loop_state u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
account_scan_workspace u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(builder_index_name true)=FLOOKUP(globals u)(builder_index_name true) ->
storage_index_protected u bs tx buf arr ->storage_index_protected v bs tx buf arr.
Proof.
intros D Be Keep(Initial & Cov & _ & _)(_ & _ & _ & _ & Cover)Nt P hp' old' fresh' ix H' B' T' R' G' I'.
destruct Initial as(Runtime & hu & parts & records & zones & o0 & f0 & ix0 & Hu & Dir & B0 & T0 & G0 & Strong & Span & Name & Width & Start & Ready & Rest).
destruct Rest as(_ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & Size & Rst & Cst) & _).
(* the storage index at v is st *)
assert(Eix:ix=st).
{ apply(unchanged_row_header_identity u v hu hp' st ix(fresh_instance_is_reusable u hu st Rst)(fresh_instance_is_reusable v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) C). }
subst ix.
(* the rows at v are the rows at u *)
destruct(runtime_group_snapshot u bs tx msg fence first hu owns Runtime Hu)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
pose proof Runtime as(h1 & o1 & f1 & w1 & Ph1 & _ & Max & BsFit & TxFit & FM & MF & FH & _).
unfold heap_ptr_at in Ph1,Hu;rewrite Hu in Ph1;injection Ph1 as <-.
assert(LCell:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a L;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a L)as(b & n & Xb & C);exact(Keep b n a Xb C). }
assert(Bv:List.Forall2(represents_block_row v bs)(block_rows++[account_index_table])os).
{ refine(represents_list_kept u v bs _ os 80 D _ block_offsets _ Bl);[pose proof(w2n_lt heap_limit);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(represents_block_row v tx)tx_rows fs).
{ refine(represents_list_kept u v tx _ fs 72 D _ tx_offsets _ Tr);[pose proof(w2n_lt heap_limit);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->reusable_instance_ready v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L & W & Wide & Content) & _).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(reusable_rows_unique v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(reusable_rows_unique v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.
End Qz181a.

Module Qz181b.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qz1685 Qz181a Qz10e4 Qzed2 Qzc08 Qzc0c Qz8c5 Qz6aa Qze97 Qz4f Qz107e Qz159 Qzd5e Qzd5d.

(* P2 seed: S1-S3 from the separated storage index of the catalog pair, given fresh-ready row lists. *)
Theorem storage_index_protected_seed {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:
separated_storage_index s bs pl rows n bo arr tx log region buf segments records zones ->
(exists hp old fresh,heap_ptr_at s hp /\List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh)) ->
storage_index_protected s bs tx buf arr.
Proof.
intros Sep(hp & old & fresh & H & B & T & G) hp' old' fresh' ix H' B' T' R' G' I'.
assert(hp'=hp)by(unfold heap_ptr_at in H,H';rewrite H in H';now injection H');subst hp'.
destruct(Sep hp old fresh H B T G)as(r & Name & _ & S1 & Ready & S2 & S3 & _).
assert(ix=r).
{ apply(reusable_address_unique s hp hp ix r(fresh_instance_is_reusable s hp ix I')(fresh_instance_is_reusable s hp r Ready));rewrite Name in G';now injection G'. }
subst ix.
assert(Rd:forall q,List.In q(old++fresh) ->reusable_instance_ready s hp q)by(intros q Iq;exact(fresh_instance_is_reusable s hp q(proj1(proj1 G q Iq)))).
assert(old'=old).
{ apply(reusable_rows_unique s hp hp bs _ old' old B' B);[intros q Iq;apply R';apply List.in_or_app;now left|intros q Iq;apply Rd;apply List.in_or_app;now left]. }
assert(fresh'=fresh).
{ apply(reusable_rows_unique s hp hp tx _ fresh' fresh T' T);[intros q Iq;apply R';apply List.in_or_app;now right|intros q Iq;apply Rd;apply List.in_or_app;now right]. }
subst old' fresh';exact(conj S1(conj S2 S3)).
Qed.
End Qz181b.

Module Qz181c.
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
Open Scope N_scope.
Import Qz4f.
Import Qz10e4.
Import Qz11bd.
Import Qz670.
Import Qz6a5.
Import Qz54.
Import Qz107e.
Import Qze97.
Import Qz159.
Import Qz1819 Qz15c5 Qz17e4 Qzed2 Qze98 Qz1321 Qz171c Qz17e7 Qz17e2 Qz1801 Qz1783 Qz15bc Qz10e1 Qzc0c Qz8c5 Qz6aa Qzc08 Qzd4 Qz184.

Import Qze99 Qz181a Qzf0d Qz1394 Qz181b Qz173d Qz1691 Qz8b7 Qz6f5 Qzc06 Qz4a.

(* The message tables can acquire free nodes on rollback. Only the storage
   index itself, outside the rollback set, needs a fresh tree witness. *)
Definition beacon_storage {F}(s:state 64 F)bs tx buf arr (fence:word 64):Prop:=
storage_index_protected s bs tx buf arr /\
exists hp ix, heap_ptr_at s hp /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\
instance_ready s hp ix /\
forall b len,instance_segments ix b len ->w2n b+len<=w2n fence.

Definition beacon_runtime_pair {F}bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(s:state 64 F):Prop:=
runtime_tables_owning s bs tx msg fence first owns /\
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\
beacon_storage s bs tx buf arr fence.

Lemma beacon_runtime_seed {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
catalog_message_before_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns(w2n fence)s ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s.
Proof.
intros(Owned & hc & parts & records & zones & Dir & Snap & (Acc & Stor & Apart) & Floors & Bound & Regions & (Reads & Upper)).
split;[now apply seed_owned_runtime_tables|].
split.
- apply seed_runtime_catalog_before;exists hc,parts,records,zones.
exact(conj Dir(conj Snap(conj Acc(conj Floors(conj Bound(conj Regions Reads)))))).
- destruct Snap as(os & fs & B & T & G & _).
split;[exact(storage_index_protected_seed s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) buf parts records zones Stor
(ex_intro _ hc(ex_intro _ os(ex_intro _ fs(conj(proj1 Dir)(conj B(conj T G)))))))|].
destruct(Stor hc os fs(proj1 Dir)B T G)as(ix & Name & _ & _ & Ready & _).
exists hc,ix;exact(conj(proj1 Dir)(conj Name(conj Ready(Upper ix Name Ready)))).
Qed.

Lemma beacon_storage_keep {F}(u v:state 64 F)bs tx buf arr msg fence first owns:
runtime_tables_owning u bs tx msg fence first owns ->
beacon_storage u bs tx buf arr fence ->
memaddrs v=memaddrs u ->be v=be u ->
(forall h,heap_ptr_at u h ->heap_ptr_at v h) ->
FLOOKUP(globals v)(builder_index_name true)=FLOOKUP(globals u)(builder_index_name true) ->
(forall h,heap_ptr_at u h ->forall a,w2n a+8<=w2n h ->
(w2n a+8<=w2n msg+176 \/exists b len,contained_word b len a /\
forall c k,owns c k ->segment_apart c k b len) ->memory v a=memory u a) ->
beacon_storage v bs tx buf arr fence.
Proof.
intros (hu & os & fs & ws & Hu & Al & Max & BsFit & TxFit & FM & MF & FH & _ & _ & Bl & Tr & Warm & Gr & _)
(P & h & st & H & Nx & Rst & Upper) D Be Hp Nt Keep.
assert(h=hu)by(unfold heap_ptr_at in H,Hu;rewrite Hu in H;now injection H);subst h.
specialize(Keep hu Hu).
assert(RstV:instance_ready v hu st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame u v hu hu _ _ _ (table_lanes st)_ Live(N.le_refl _) W eq_refl D Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold contained_word in C;apply Keep;[lia|left;lia]. }
split;[|exists hu,st;rewrite Nt;exact(conj(Hp hu Hu)(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st).
{ apply(reusable_address_unique v hp' hu ix st(fresh_instance_is_reusable v hp' ix I')(fresh_instance_is_reusable v hu st RstV)).
rewrite Nt,Nx in G';now injection G'. }
subst ix.
assert(LCell:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory v a=memory u a).
{ intros a [BB|[TT|[Msg| (r & b & size & I & Seg & Cell)]]];apply Keep;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments u hu _ _ _ _ Live Base Wide b size Seg)as(_ & _ & End);lia.
- right;exists b,size;split;[exact Cell|intros c k O;exact(proj2(proj1 Gr r I)c k b size O Seg)]. }
assert(Bv:List.Forall2(represents_block_row v bs)(block_rows++[account_index_table])os).
{ refine(represents_list_kept u v bs _ os 80 D _ block_offsets _ Bl);[pose proof(w2n_lt heap_limit);lia|].
intros a C;apply LCell;left;exact C. }
assert(Tv:List.Forall2(represents_block_row v tx)tx_rows fs).
{ refine(represents_list_kept u v tx _ fs 72 D _ tx_offsets _ Tr);[pose proof(w2n_lt heap_limit);lia|].
intros a C;apply LCell;right;left;exact C. }
assert(Rv:forall r,List.In r(os++fs) ->reusable_instance_ready v hu r).
{ intros r In;destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as((L & W & Wide & Content) & _).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(reusable_contents_frame u v hu hu _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Be _).
intros b n a S C;apply LCell;right;right;right;exists r,b,n;split;[apply in_or_app;now left|exact(conj S C)]. }
assert(Eo:old'=os).
{ refine(eq_sym(reusable_rows_unique v hu hp' bs _ os old' Bv B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fs).
{ refine(eq_sym(reusable_rows_unique v hu hp' tx _ fs fresh' Tv T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(P hu os fs st Hu Bl Tr(fun r In=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl In))))Nx Rst).
Qed.

Import Qz1431.
Lemma beacon_runtime_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
state_frame t=state_frame s ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros E (T & C & S).
destruct(runtime_catalog_message_frame s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E(conj T C))as(T' & C').
split;[exact T'|split;[exact C'|]].
apply(beacon_storage_keep s t bs tx buf arr msg fence first owns T S).
- exact(f_equal (@memaddrs 64 F) E).
- exact(f_equal (@be 64 F) E).
- intros h H;change(heap_ptr_at(state_frame t)h);now rewrite E.
- exact(f_equal(fun z=>FLOOKUP(globals z)(builder_index_name true))E).
- intros h H a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qz181c.

Module Qz181d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qze6c.
Import Qz8b7 Qz1576 Qz15b0 Qzf0d Qz1394 Qz670 Qzd5d Qz107e.
Theorem catalog_from_older_heap {F}(s t:state 64 F)(top:word 64)bs pl rows n bo arr tx log buf cell dir floor ceiling msg fence first owns:
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
heap_ptr_at s top -> (forall a,w2n a+8<=w2n top ->memory t a=memory s a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M D Byte Keys Htop Words Cover Tables Cat.
pose proof Tables as(hp & os & fs & ws & Hp & Al & Max & BsT & TF & FM & MT & TH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(E:top=hp)by(unfold heap_ptr_at in Htop,Hp;rewrite Hp in Htop;injection Htop as E;exact(eq_sym E)). subst top. rename Words into Old.
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Hp).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;right;now left).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;right;right;now left).
split.
- exact(reserved_tables_across_older_frame s t bs tx msg fence first hp hp owns Tables Hp Ptr Al (conj(N.le_refl _)Max)B T D Byte Old).
- apply(older_frame_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor ceiling hp hp M Cat Hp Ptr(N.le_refl _)ltac:(lia) BsT);try assumption.
* apply Keys;right;right;right;now left.
* apply Keys;right;right;right;right;now left.
Qed.
End Qz181d.

Module Qz181e.
Import Qz1738.
Import Qz46c Qz1736 Qz1739 Qz1726 Qzd52.
Import Parameters.
Import Qz1bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz46d Qzf42 Qz46e Qz2e4 Qzf3d Qz1b3 Qz1 Qzd4 Qzd66 Qzd65 Qz8b7 Qz107e Qz159 Qz17c Qz54 Qz5 Qz81 Qze1 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz173a Qz173f Qz173d Qz2ac Qz15af Qz1742 Qz11df Qz1051 Qz17c Qz46e Qzf42 Qz1a9 Qz1b3 Qz1da.
Local Example dispatch_keeps_storage_name:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz15af Qz2e4 Qzd4.
Import Qz175f Qz129f Qz1765 Qz4a Qz177b.
Import Qz181c Qzf0d Qz181d Qz1741.
(* Both writer callbacks may use the ordering facts at the incoming state. *)
Theorem placed_beacon_driver_joint {F}(s t:state 64 F)rv lower bs pl rows n bo arr tx log buf cell directory floor msg fence first owns address lo(Q:state 64 F->Prop):
let G:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns in
let Live:=beacon_live bs pl rows n bo arr tx log buf address msg fence first lo in
let Exit:=beacon_returned bs pl rows n bo arr tx log buf address msg fence first lo in
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->Live s ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->G s ->Q s ->driver_stack_placed s ->
(forall x y,memory y=memory x ->Q x ->Q y) ->
(forall x y hp,reached driver s frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->heap_ptr_at x hp ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->Q x ->Q y) ->
(forall x y,reached driver s frame_finish_select x ->has_word x(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,x)=(None,y) ->lower<=clock y ->finish_origin s x y ->~simple_root_finish x ->G x ->driver_stack_placed x ->
Q x ->Live x ->((G y /\Q y) /\Exit y) /\(has_word y(strlit "go")(n2w 0) \/driver_stack_placed y /\Live y)) ->
(forall x y (op:word 8),reached driver s frame_dispatch_call x ->
eval x frame_opcode_fetch=Some(ValWord(w2w op)) ->~priced_stack_at x op ->evaluate(frame_dispatch_call,x)=(None,y) ->
lower<=clock y ->G x ->driver_stack_placed x ->Q x ->Live x ->(G y /\Q y) /\driver_stack_placed y /\(~rollback_priced_dispatch x ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->(G t /\Q t) /\Exit t.
Proof.
intros G Live Result Low Before After Addr LS Cover M Start QS Stack QM QH Finish Dispatch Run Cut.
apply(synchronized_driver_return s t rv lower(fun u=>G u /\Q u)Live Result
(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo)
(beacon_returned_frame bs pl rows n bo arr tx log buf address msg fence first lo)
(fun _ L=>or_introl L) M(conj(conj(conj Start QS)Stack)LS));[| | | | | |exact Run|exact Cut].
- intros x y Frame(Gx & Qx);split;[exact(beacon_runtime_frame x y bs pl rows n bo arr tx log buf cell directory msg fence first floor owns Frame Gx)|].
apply(QM x y);[change(memory(state_frame y)=memory(state_frame x));now rewrite Frame|exact Qx].
- intros x(((hp & os & fs & ws & H & A & Max & _) & _) & _);exists hp;auto.
- intros x y hp At E H Keys Words((Tables & Catalog) & Qx).
split;[|exact(QH x y hp At E H Words(conj Tables Catalog)Qx)].
pose proof Tables as(h & os & fs & ws & Ptr & A & Max & _).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Catalog as(C & St).
destruct(catalog_from_older_heap x y hp bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns Mx Dom Byte Keys H Words Cover Tables C)as(T' & C').
split;[exact T'|split;[exact C'|]].
apply(beacon_storage_keep x y bs tx buf arr msg fence first owns Tables St Dom Byte).
+ intros p P;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact P.
+ exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(frame_dispatch_call,x)(proj1 Mx)dispatch_keeps_storage_name _ _ E).
+ intros p P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as <-;exact(Words a L).
- intros x y At Done E Time Origin (((Gx & Qx) & Sx) & Lx).
destruct(classic(simple_root_finish x))as[(Kind & Epi)|Other].
+ assert(Frame:forall ep,evaluate(Qz46d.epilogue_call,x)=(None,ep) ->state_frame ep=state_frame x).
{ intros ep;destruct Epi as[Clean|(w & Snap & Count)];[exact(clean_epilogue_state x ep(path_code _ _ (proj1 M) _ _ At) Clean)|
exact(matched_epilogue_state x ep w(path_code _ _ (proj1 M) _ _ At) Snap Count)]. }
destruct(framed_root_finish_evaluation x y Done Frame Kind E)as(ep & Same & Exit).
split;[|left;exact(root_finish_clears_go ep y Exit)].
assert(Ry:Result y).
{ right;exists ep,y;split;[change(mapped(state_frame ep));rewrite Same;exact(path_mapped _ _ _ _ M At)|].
exact(conj(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo x ep Same Lx)(conj Exit eq_refl)). }
split;[|exact Ry]. destruct Gx as(T & C & St).
destruct(reusable_root_finish x y bs pl rows n bo arr tx log buf cell directory floor(w2n fence)msg fence first owns
(path_mapped _ _ _ _ M At) T C Done Frame Kind E)as(T' & C' & Mem).
split;[|exact(QM x y Mem Qx)].
split;[exact T'|split;[exact C'|]].
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
assert(Me:mapped ep)by(change(mapped(state_frame ep));rewrite Same;exact(path_mapped _ _ _ _ M At)).
assert(K:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Key;rewrite <-(f_equal(fun st=>FLOOKUP(globals st)k) Same:FLOOKUP(globals ep)k=FLOOKUP(globals x)k).
refine(run_keeps_key k(fun _=>false)_ (root_finish,ep)(proj1 Me) Key _ _ Exit).
apply forallb_forall;intros item _;reflexivity. }
apply(beacon_storage_keep x y bs tx buf arr msg fence first owns T St Dom Byte).
* intros h H;unfold heap_ptr_at;rewrite K by reflexivity;exact H.
* apply K;reflexivity.
* intros h H a _ _;now rewrite Mem.
+ destruct(Finish x y At Done E Time Origin Other Gx Sx Qx Lx)as((Gy & Ry) & Next).
split;[exact(conj Gy Ry)|destruct Next as[Stop|(Sy & Ly)];[now left|right;exact(conj(conj Gy Sy)Ly)]].
- intros x y op At Fetch Open E Time(((Gx & Qx) & Sx) & Lx).
destruct(Dispatch x y op At Fetch Open E Time Gx Sx Qx Lx)as(GQ & Sy & Next).
split;[exact(conj GQ Sy)|].
exact(beacon_live_dispatch bs pl rows n bo arr tx log buf address msg fence first lo Before After x y (path_mapped _ _ _ _ M At) E Lx Next).
- intros x y op At Fetch Priced E Time(((Gx & Qx) & Sx) & Lx).
exact(beacon_reject_live x y bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After (path_mapped _ _ _ _ M At) Fetch E (proj1 Gx) Sx Lx
(fun _ No=>False_rect _ (No Priced))).
Qed.
Definition head_orders {F} msg tx (s:state 64 F):Prop:=
message_warm_order s msg /\transaction_fields_after_record s tx.

Lemma orders_memory {F} msg tx(x y:state 64 F):memory y=memory x ->head_orders msg tx x ->head_orders msg tx y.
Proof.
unfold head_orders,message_warm_order,transaction_fields_after_record,gas_cell;intros E;now rewrite E.
Qed.

Lemma orders_below {F}(x y:state 64 F)bs tx msg fence first owns hp:
heap_ptr_at x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
runtime_tables_owning x bs tx msg fence first owns ->head_orders msg tx x ->head_orders msg tx y.
Proof.
intros Hp Keep(h & _ & _ & _ & H & _ & _ & _ & Tx & Fence & Msg & Bound & _)(Warm & Fields).
pose proof(eq_trans(eq_sym Hp)H)as Eq;injection Eq as <-.
pose proof(w2n_lt hp).
split.
- apply(message_warm_order_frame x y msg ltac:(lia));[intros a [_ End];apply Keep;lia|exact Warm].
- apply(transaction_field_floor_frame x y tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz181e.

Module Qz181f.
Import Qzf0d.
Import Qz4f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qzd66 Qz8b7 Qz8b1 Qz5d5 Qze3 Qz54 Qz1da Qz5 Qz3 Qze1 Qz81 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzcb8 Qz8b1.
Import Qz1393 Qz1c3 Qzd65 Qz159 Qz142d.
Local Abbreviation builder:=Qz8b7.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz142f Qz140e Qzd62 Qz181e Qzd5d.
Definition early_kept {F} pl bo (x y:state 64 F):Prop:=
forall a,system_early_catalog_cells pl bo a ->memory y a=memory x a.
Definition prepared_early {F}(sys:state 64 F)lower pl bo:Prop:=
forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
early_kept pl bo s t.

Lemma early_below_heap {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
runtime_tables_owning s bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->
heap_ptr_at s hp ->forall a,system_early_catalog_cells pl bo a ->w2n a+8<=w2n hp.
Proof.
intros(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit) Hp a Early.
pose proof(eq_trans(eq_sym Hp)Ptr)as Eq;injection Eq as <-.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (builder buf) tx b len ->w2n b+len<=w2n hp).
{ intros b len H;apply(proj2(proj2(Limit b len (or_introl(or_introl(or_introl H)))))). }
pose proof(C pl 64 ltac:(right;left;auto))as P.
pose proof(C bo 72 ltac:(right;right;right;left;left;right;left;auto))as B.
pose proof(w2n_lt hp).
destruct(early_catalog_field_owned bs pl rows n log bo arr (builder buf) tx a ltac:(lia) ltac:(lia) Early)
as(b & len & R & (_ & End)).
pose proof(C b len R);lia.
Qed.

Theorem beacon_driver_early input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv head last ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
reached Qz1e.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->
early_kept pl bo head last ->prepared_early sys lower pl bo.
Proof.
intros D start Beacon Enter Frame Out Sys U P Time Run Prior Cell Scope Drive Kept ready t child At Ev Call Cut.
destruct(actual_beacon_prepared_driver_words input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv ready t child
D Beacon Enter Frame Out Sys U P Time Run Prior Cell At Ev Call Cut)
as(x & y & r & Site & E & Back & (tx & log & buf & dir & floor & msg & fence & first & packet & stop & Tables & Cat) & Words).
assert(x=head)by(exact(unique_system_driver sys x head
(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Out Sys))
(reached_trans _ _ _ _ _ _ At Site) Scope));subst x.
rewrite Drive in E;injection E as _ <-.
pose proof Tables as(hp & _ & _ & _ & Ptr & _ & Top & _).
change(w2n heap_limit)with scratchStart in Top.
intros a H;pose proof(early_below_heap head bs pl rows n bo arr tx log buf msg fence first packet stop hp (seed_owned_runtime_tables head bs tx msg fence first _ Tables) Ptr a H).
change(memory(state_frame t)a=memory ready a);rewrite Back.
exact(eq_trans(Kept a H)(Words a ltac:(lia))).
Qed.
End Qz181f.

Module Qz1820.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz77f.
Import Qz138d Qz54.
Import Qz138e Qz4.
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
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz4 Qzf0 Qz5bc Qz5bd Qz3ab Qz335 ProtectedGlobal Qz334 Qz50c.
Import Qz2ac Qze3 Qz8ba Qz603 Qz609 Qz3ad Qz454 Qz41a Qz8bb Qz450 Qz332 Qz320.
Import Qz8bc Qz13a4 Qz13a5 Qz8e9 Qz44f Qz2b5.
Import alignment.
Import Qzab6 Qz8e8.
Import Qz138f Qz13a4.
Example target_startup_checks:
forallb(excluded_entry fork_target_mark key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry fork_target_mark writer_family)(functions guestAst)=true /\
forallb(entry_ok evm_key_name key_after_init_calls)(functions guestAst)=true /\keeps_key evm_key_name key_after_init_calls after_key_startup=true /\
excludes_site calls_mem_init no_main_calls after_key_startup=true /\check_marks [] after_key_startup=true /\writes_other_heap after_key_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem target_after_evm_startup {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->fork_target_mark p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_start_global s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct target_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+128)Ct _ fork_target_mark Obs Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.
Local Lemma target_mark_tail (p q:prog 64):fork_target_mark (Seq p q)=fork_target_mark (Seq p Skip).
Proof. destruct p;reflexivity. Qed.
Lemma target_action_before {F} p q(e u:state 64 F)target:
code e=guest_table ->fork_target_mark (Seq p Skip)=false ->excludes_site fork_target_mark key_startup_callees p=true ->fork_target_mark target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Off Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[rewrite target_mark_tail,Off in Mark;discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 target_startup_checks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma target_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>negb(fork_target_mark(Seq a Skip)) && excludes_site fork_target_mark key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->fork_target_mark p=true ->reached(key_spine xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(key_startup_state e(List.app xs [evm_start])))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(target_action_before evm_start after_key_startup e u p(proj1 M)eq_refl eq_refl Mark Path)as(t & Run & R).
destruct(target_after_evm_startup e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct target_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Run M)) Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[H0 Good];apply andb_true_iff in H0 as[Off No];apply Bool.negb_true_iff in Off.
destruct(target_action_before a(key_spine rest)e u p(proj1 M)Off No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem target_key_buffer {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->fork_target_mark p=true ->reached Qz1e.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(target_action_before first_initializer _ en u p(proj1 M)eq_refl eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(target_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
Theorem returned_target_key_order {F}(start s t:state 64 F) key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
forall kb,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord kb) ->
exists ptr,FLOOKUP(globals t)key=Some(ValWord ptr) /\w2n kb+128<=w2n ptr.
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
assert(Chosen:fork_target_mark(Seq(allocate_global_bytes key 24)(target_suffix key))=true)by(unfold fork_target_mark;apply existsb_exists;exists key;auto).
intros kb InitKey.
destruct(target_key_buffer start u _ M B Chosen Reach)as(kb0 & _ & _ & K0 & _ & base & H0 & Below & _).
rewrite InitKey in K0;injection K0 as <-.
unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
assert(Floor:allocated_through(w2n hp+24)(globals v)).
{ exists(heap_next hp(n2w 24));split;[rewrite G,!FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|reflexivity]|lia]. }
pose proof(f_equal snd Frame)as Eq;change(globals t=globals last)in Eq.
exists hp;rewrite Eq;split;[rewrite(run_keeps_key _ _ Stable (_,v) (proj1 Mv) K _ _ Tail);exact Ptr|exact Below].
Qed.

Import Qzac8 Qz8db Qz8b9 Qz17c.
Theorem system_target_key_order {F}(start s:state 64 F) key cell:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)s ->
List.In key system_target_globals ->FLOOKUP(globals s)key=Some(ValWord cell) ->
forall kb,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n cell.
Proof.
intros M Base Site K Bind kb Init.
destruct(system_fork_frame start s (proj1 M) Site)as(u & v & ret & last & At & Run & Frame & From & Cl).
destruct(returned_target_key_order start u v key ret K M Base At Run kb Init)as(ptr & Ptr & L).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),
(f_equal (@globals 64 F)Frame:globals last=globals v),Ptr in Bind.
injection Bind as <-;exact L.
Qed.
End Qz1820.

Module Qz1821.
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
Import Qz76 Qz3ae Qz44c Qz3 Qz17c Qz450 Qz138d Qz318 Qz32a Qz23 Qz3ad Qz6ad Qz138f Qz876 Qz44a Qz7 Qz41a Qz453 Qz18 Qz2ac Qze1 Qz31e Qz81 Qz88f Qz3ab Qz330 Qz32b Qze3 Qz138e Qz8e8 Qz5 Qz1e Qz44d Qz8e6 Qz890 Qz159 Qz173 Qz8f Qz63 Qz11c6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition decoder_call_mark(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "decode_host_input")
|_=>false end.
Example input_key_marks:
forallb(excluded_entry decoder_call_mark key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry decoder_call_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem evm_key_before_input {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->decoder_call_mark p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_start_global s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+128)Ct _ decoder_call_mark (proj2 input_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma input_key_action_before {F} p q(e u:state 64 F)target:
code e=guest_table ->excludes_site decoder_call_mark key_startup_callees p=true ->decoder_call_mark target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 input_key_marks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma input_key_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site decoder_call_mark key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->decoder_call_mark p=true ->reached(key_spine xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(key_startup_state e(List.app xs [evm_start])))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(input_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(evm_key_before_input e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Run M)) Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(input_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem input_call_evm_key {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->decoder_call_mark p=true ->reached Qz1e.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(input_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(input_key_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qz1821.

Module Qz1822.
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
Import Qzc75 Qz1c6 Qz7cb Qz1821 Qz1750 Qzc62 Qzcb8 Qz1c5 Qz1c3 Qz1c2 Qzd4 Qz3 Qz17c Qz1 Qz881 Qzbbf Qzbc6 Qz4ff Qz450 Qz138d Qz44f Qz4a Qz23 Qz1628 Qz31b Qz6ad Qz1634 Qzbc5 Qzba2 Qz162d Qzc46 Qz138f Qz876 Qz44a Qz7e4 Qz7e7 Qzba7 Qz927 Qzbac Qz41a Qz3b8 Qz4f9 Qza Qzba4 Qzba3 Qz18 Qz2ac Qz5d5 Qz362 Qz174f Qz1c Qze1 Qzd3b Qz7e9 Qz81 Qz3ab Qzd29 Qz8e8 Qz5 Qzbf6 Qzbc7 Qzd2b Qzbf7 Qzbec Qzbed Qzbf8 Qzd2a Qz1e Qz159 Qz7fa Qzc63 Qz8f Qzc72 Qz63 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Definition installed_key_before {F}(start:state 64 F)(si:word 64):=
forall kb,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n si.
Local Lemma setup_key_workspace input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start input_call d ->evaluate(input_call,d)=(None,c) ->reached after_decode c p u ->tail_marker p=true ->
exists si pl fin key b,installed_key_before start si /\reached attempt_body b p u /\mapped b /\allocated_through(w2n fin)(globals b) /\
has_word b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n sponge_frontier<=w2n key /\w2n key+16<=w2n si /\allocated_withdrawal_slice(memory b)pl /\decoded_tx_descriptors b pl fin /\guest_arenas b /\keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,gas_cell b si 48=Word(n2w n) /\n<1073741824 /\gas_cell b si 64=Word(n2w m) /\m<1073741824).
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
assert(Base:base_addr start=n2w sourceBase) by exact(Qz450.declaration_base _ _ _ D).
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
exists si,pl,fin,key,b;split.
{ intros kb Kb;destruct(input_call_evm_key start d input_call M Base eq_refl At)as(k0 & _ & _ & K & _ & lim & Hlim & Fits).
rewrite Kb in K;injection K as <-;rewrite Hp in Hlim;injection Hlim as <-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(hash_keeps_allocated h t _ Mh);[exists(heap_next root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(installed_withdrawal_inputs input ctxt s0 k d c base D At Dec Hp)as Slice;apply(withdrawal_slice_transfer (memory c)(memory b)pl Slice).
intros off [->| ->];rewrite MemB;apply Saved;rewrite frame_slot_offset by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(transport_decoded_descriptors c b pl fin fin Desc (N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold guest_arenas,arena_pointers in *;rewrite Gb;exact AtArena|split;[unfold keccak_scratch_layout in *;rewrite Gb;exact Sponge|split]].
+ destruct(installed_mpt_scratch start d input_call M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(run_keeps_key _ _ (proj1 mpt_scratch_checks)(input_call,d)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Dec)as DcOut.
pose proof(proj2(reached_keeps_key _ _(proj1 mpt_scratch_checks) after_decode c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(run_keeps_key _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+ destruct(installed_witness_count input ctxt s0 k d c base (strlit "st0")40 (or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(installed_witness_count input ctxt s0 k d c base (strlit "cd")56 (or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold gas_cell in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite frame_slot_offset;pose proof(w2n_lt fin);lia);auto.

Qed.

Local Lemma initialized_setup_key_workspace input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start initialized_attempt_tail u ->
exists si pl (fin bs:word 64),installed_key_before start si /\has_word u(strlit "si")si /\has_word u(strlit "pl")pl /\memory u si=Word pl /\
w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\allocated_through(w2n fin)(globals u) /\allocated_withdrawal_slice(memory u)pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1e.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_key_workspace input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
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
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Base:sourceBase<=w2n si) by(assert(B0:sourceBase<=w2n sponge_frontier) by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(withdrawal_slice_transfer (memory b)(memory u)pl Slice);intros off [->| ->];apply Keep;rewrite frame_slot_offset by lia;lia.
Qed.

Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import SourceSemantics.
Local Lemma prior_input_slot {F} (start:state 64 F) ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=guest_table ->
reached Qz1e.entry_call start goal t ->has_word t(strlit "si")si ->
exists b,reached Qz1e.entry_call start base b /\has_word b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(recover_route _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold has_word in Si|-*;rewrite <- (lexical_slot _ _ _ _ _ _ _ U Frame (path_code _ _ C _ _ R) Steps);exact Si.
Qed.
Theorem validation_input_key_order input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start validation_site s ->has_word s(strlit "si")si ->installed_key_before start si.
Proof.
intros D start R S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1(proj2 count_validation_path)) eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1 allocated_hash_route) eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)as(_ & _ & _ & _ & _ & Loc).
destruct(initialized_setup_key_workspace input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold has_word in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
Local Lemma execute_si_key_order input ctxt s0 k t si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start execute_suffix t ->has_word t(strlit "si")si ->installed_key_before start si.
Proof.
intros D start Root S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U C Root)as(s & Site & Path).
assert(MsCode:code s=guest_table)by exact(path_code _ _ C _ _ Site).
assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)MsCode) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

unfold has_word in S;rewrite SiT in S.
destruct(recover_route _ _ _ _ _ _ (proj1 count_validation_path) C Site)as(v & At & q & endp & [= <-] & Edge & _ & <-).
assert(Normal:evaluate(validation_call,v)=(None,endp))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(_ & _ & _ & _ & _ & mid & _ & _ & _ & _ & ->).
exact(validation_input_key_order input ctxt s0 k v si D At S).
Qed.
Theorem output_payload_after_key input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->lower<=clock out ->has_word out(strlit "pl")pl ->w2n sponge_frontier<=w2n pl /\installed_key_before start pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) (proj1 M) Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & p & bs & _ & _ & Si & Sponge & Gap & Obj & _).
destruct(ProofBatch0071.Qz1634.timed_execute_caller start en M Entry)as(c & Call & Time & G & Mem & Slots & Same).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup)(proj1 M) Call)as(z & Z & q & endp & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
assert(SiC:has_word c(strlit "si")si)by(unfold has_word in Si|-*;rewrite <-Same;exact Si).
pose proof(execute_si_key_order input ctxt s0 k c si D Z SiC)as Digit.
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(ptr & B & W);unfold has_word in B;rewrite Si in B;injection B as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold has_word in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
split;[lia|].
intros ws H;specialize(Digit ws H);lia.
Qed.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_payload_key input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start beacon_call_site b ->lower<=clock b ->has_word b(strlit "pl")pl ->w2n sponge_frontier<=w2n pl /\installed_key_before start pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
apply(output_payload_after_key input ctxt s0 k lower out pl D U P Visit).
- pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia.
- unfold has_word in *;rewrite <-Keep;exact Pl.
Qed.
End Qz1822.

Module Qz1823.
Import Qz3 Qze3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz159 Qz81 Qz54 Qz5 Qz1e Qz18 Qz23 Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Import Qz8db Qzac8 Qz8bc Qz8c7 Qz138d Qz138f Qz138e Qz13f8 Qz624 Qz927 Qz625 Qz11c7 Qz1527 Qz1529 Qz1820 Qz1822 Qzd2a Qz450.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Definition driver_workspace_order {F}(head:state 64 F)(a:word 64):=
(forall ws,FLOOKUP(globals head)workspace_key=Some(ValWord ws) ->w2n ws+640<=w2n a) /\
(forall kb,FLOOKUP(globals head)evm_key_name=Some(ValWord kb) ->w2n kb+128<=w2n a).

Local Definition fresh_marker(p:prog 64):=match p with
| panLang.Call _ f _=>bool_decide(f=strlit "state_fresh_tx")
| _=>false end.
Local Example fresh_observed:digit_observer_checked fresh_marker=true.
Proof. vm_compute;reflexivity. Qed.

Theorem system_workspace_order input ctxt s0 k sys p head a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->reached body sys p head ->
(driver_workspace_order head a <->digit_workspace_before start a /\installed_key_before start a).
Proof.
intros D start Sys Path.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz8c7.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & _ & _ & Init & Ksys & _).
destruct(reached_digit_workspace start sys fresh_marker Qz8c7.fresh_tx_call M Base (declared_workspace_zero _ _ D) fresh_observed eq_refl Fresh)
as(ws & Hp & Wsys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as C.
assert(Key:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ C Keep Path));exact Ksys. }
assert(Work:FLOOKUP(globals head)workspace_key=Some(ValWord ws)).
{ rewrite(proj2(reached_keeps_key _ _ workspace_table_checked _ _ _ _ C
(eq_refl:keeps_key workspace_key post_workspace_function body=true)Path));exact Wsys. }
split;intros (W & K);split;intros x X.
- unfold heap_ptr_at in Hp,X;rewrite Hp in X;injection X as <-;exact(W _ Work).
- rewrite Init in X;injection X as <-;exact(K _ Key).
- rewrite Work in X;injection X as <-;exact(W _ Hp).
- rewrite Key in X;injection X as <-;exact(K _ Init).
Qed.

Theorem installed_target_workspaces input ctxt s0 k sys p head key cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->reached body sys p head ->
List.In key system_target_globals ->FLOOKUP(globals sys)key=Some(ValWord cell) ->
driver_workspace_order head cell.
Proof.
intros D start Site Path K Bind.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz450.declaration_base guestAst _ s0 D)as Base.
apply(proj2(system_workspace_order input ctxt s0 k sys p head cell D Site Path)).
split;[|exact(system_target_key_order start sys key cell M Base Site K Bind)].
destruct(system_fork_frame start sys (proj1 M) Site)as(u & v & ret & last & At & Run & Frame & From & Cl).
destruct(returned_fork_target_digit_order start u v key ret K M Base (declared_workspace_zero _ _ D) At Run)as(ptr & Ptr & L).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cl ((proj1(forallb_forall _ _))Keys key K) From)),
(f_equal (@globals 64 _)Frame:globals last=globals v),Ptr in Bind.
injection Bind as <-;exact L.
Qed.
End Qz1823.

Module Qz1824.
Import Qz1823.
Import Qz670.
Import Qzf0d.
Import Qz4f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qzd66 Qz8b7 Qz8b1 Qz5d5 Qze3 Qz54 Qz1da Qz5 Qz3 Qze1 Qz81 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzcb8 Qz8b1.
Import Qz1393 Qz1c3 Qzd65 Qz159 Qz142d.
Local Abbreviation builder:=Qz8b7.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz142f Qz140e Qzd62 Qz181e Qzd5d.
Import Qz8e9 Qz44f Qz181f.

(* A later system call can read a different operand from the one at
   the current driver's entry. Its word is in the owned prefix of the
   block state, outside both scratch areas and below the payload. *)
Definition driver_input_word {F}(head:state 64 F) (bs pl bo a:word 64):Prop:=
system_early_catalog_cells pl bo a \/
(w2n a+16<=w2n pl /\w2n a+8<=w2n bs /\w2n sponge_frontier<=w2n a /\
driver_workspace_order head a /\
forall nib,FLOOKUP(globals head)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n a).

Lemma driver_input_owned {F}(head:state 64 F) bs pl rows n log bo arr region tx a:
w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->driver_input_word head bs pl bo a ->
exists b len,withdrawal_block_regions bs pl rows n log bo arr region tx b len /\contained_word b len a.
Proof.
intros P B [E|(_ & End & Low & _)].
- exact(early_catalog_field_owned bs pl rows n log bo arr region tx a P B E).
- exists (n2w 88:word 64),(w2n bs+80-88);split.
+ right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n sponge_frontier)by(vm_compute;discriminate);lia.
Qed.

Lemma driver_input_heap {F}(head s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
runtime_tables_owning s bs tx msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop) ->
heap_ptr_at s hp ->forall a,driver_input_word head bs pl bo a ->w2n a+8<=w2n hp.
Proof.
intros Group H a [E|[L _]].
- exact(early_below_heap s bs pl rows n bo arr tx log buf msg fence first packet stop hp Group H a E).
- destruct Group as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
pose proof(proj2(proj2(Limit pl 64 ltac:(left;left;left;right;left;auto))))as P;lia.
Qed.
End Qz1824.

Module Qz1825.
Import Qzf0d.
Import Qz4f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qzd66 Qz8b7 Qz8b1 Qz5d5 Qze3 Qz54 Qz1da Qz5 Qz3 Qze1 Qz81 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzcb8 Qz8b1.
Import Qz1393 Qz1c3 Qzd65 Qz159 Qz142d.
Local Abbreviation builder:=Qz8b7.BuilderKeyBuffer.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz142f Qz140e Qzd62 Qz181e Qzd5d.
Import Qz181f Qz1824.

Definition driver_orders {F} bs pl bo msg tx (head s:state 64 F):Prop:=
head_orders msg tx s /\
forall a,driver_input_word head bs pl bo a -> memory s a=memory head a.




Lemma driver_orders_memory {F} bs pl bo msg tx (head x y:state 64 F):
memory y=memory x ->driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros E (Q & K);split;[exact(orders_memory msg tx x y E Q)|].
intros a H;rewrite E;exact(K a H).
Qed.
Lemma driver_orders_low {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop hp:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(builder buf)fence first)packet stop in
heap_ptr_at x hp ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
runtime_tables_owning x bs tx msg fence first owns ->
driver_orders bs pl bo msg tx head x ->driver_orders bs pl bo msg tx head y.
Proof.
intros owns Hp Keep G (Q & K);split;[exact(orders_below x y bs tx msg fence first owns hp Hp Keep G Q)|].
intros a H;exact(eq_trans(Keep a (driver_input_heap head x bs pl rows n bo arr tx log buf msg fence first packet stop hp G Hp a H))(K a H)).
Qed.
End Qz1825.

Module Qz1826.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Import Qz662 Qz674 Qz549 Qz581 Qz535 Qz577.
Import alignment.
Import Qz572 Qzea9 Qzeab Qzeac Qzd9b Qze94 Qzd97 Qzd91 Qzd8a Qzd8d Qz582 Qze95 Qz16b Qz158.
Import Qzea8 Qzead Qzeaf.
Import Qz85d Qzeb0 Qzeb1 Qzeb2 Qze9d.
Import Qzeb3 Qze98 Qzebb Qz163 Qz161 Qz14b.
Import Qzebc Qz101f Qze9a Qze9b Qz365 Qz1000 Qz14a.

(* Truncating a tracked reusable row (the access rollback of AA/AK) writes only inside that row's own
   cells and keeps it ready and linked; the group, its peers and every owner region are framed. *)




Lemma truncate_ordinary:ordinary_or_raise truncate_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma truncate_loop_inv {F}(P:state 64 F->Prop):
(forall x u,P x ->evaluate(truncate_body,dec_clock x)=(None,u) ->P u) ->
forall s t,P s ->evaluate(truncate_loop,s)=(None,t) ->P t.
Proof.
intros Step s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t Ps E;change(evaluate(While truncate_guard truncate_body,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s truncate_guard) as [[[w]| |]|];try discriminate E.
destruct(negb _) in E;[|injection E as <-;exact Ps];destruct(clock s=?0) eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(truncate_body,dec_clock s)) as [[o|] u] eqn:B.
- pose proof(ordinary_or_raise_sound truncate_body truncate_ordinary _ _ _ B) as Flow;destruct o;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ B) as Used;cbn [dec_clock set_clock clock] in Used;exact(IH(clock u) ltac:(lia) u eq_refl t(Step s u Ps B)E).
Qed.

Theorem truncate_member_writes {F}(s t:state 64 F)hp r ret:
mapped s ->has_word s(strlit "t")(table_address r) ->truncate_row s hp r ->
evaluate(function_body guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r /\writes_within(instance_cell r)(memory s)(memory t) /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M T Row Run.
assert(Sh:exists sh e q,function_body guestFn_htab_truncate=Dec(strlit "stride")sh e(Seq truncate_loop(panLang.Return q)))by(do 3 eexists;reflexivity).
destruct Sh as(sh & e & q & Sh);rewrite Sh in Run.
destruct(dec_peel _ _ _ _ _ _ _ Run ltac:(discriminate))as(val & u & _ & _ & Body & ->).
set(s1:=set_var(strlit "stride")val s)in Body.
destruct(seq_some _ _ _ _ _ Body)as[Loop|(m & Loop & Ret)].
{ exfalso;change(evaluate(While truncate_guard truncate_body,s1)=(Some(panSem.Return ret),u))in Loop.
exact(ordinary_while _ _(ordinary_or_raise_sound truncate_body truncate_ordinary)_ _ _ Loop). }
pose(P:=fun y:state 64 F=>mapped y /\has_word y(strlit "t")(table_address r) /\truncate_row y hp r /\
writes_within(instance_cell r)(memory s)(memory y) /\memaddrs y=memaddrs s /\be y=be s).
assert(P1:P s1).
{ refine(conj M(conj _(conj(truncate_row_data s s1 hp r eq_refl eq_refl eq_refl Row)(conj(fun a _=>eq_refl)(conj eq_refl eq_refl))))).
unfold s1,has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;cbn;exact T. }
assert(Step:forall y z,P y ->evaluate(truncate_body,dec_clock y)=(None,z) ->P z).
{ intros y z(My & Ty & Ry & Wy & Dy & By) B.
assert(Rd:truncate_row(dec_clock y)hp r)by(apply(truncate_row_frame y _ hp r);[unfold state_frame,dec_clock;destruct y;reflexivity|exact Ry]).
destruct(truncate_body_row(dec_clock y)z hp r My Ty Rd B)as(Loc & Rz).
destruct(actual_truncate_deletion(dec_clock y)z(proj1 My)B)as(_ & ret' & (args & ls & sh' & en & last & Lookup & At & Vars & Del & End & Tab) & _).
destruct(truncate_row_frame _ en hp r At Rd)as(Ready & _).
assert(Code:code en=guest_table)by(rewrite(f_equal (@code 64 F)At:code en=code(dec_clock y));exact(proj1 My)).
pose proof(runtime_delete_writes en last r hp ret' Ready Code(Tab _ Ty)Del)as Wd.
destruct(evaluate_invariants _ _ _ _ B)as(Dz & _ & Bz & _).
split;[exact(mapped_preserved _ _ _ _ B My)|split;[unfold has_word;rewrite Loc;exact Ty|split;[exact Rz|split]]].
- intros a Na;rewrite(f_equal (@memory 64 F)End:memory z=memory last),(Wd a Na).
rewrite(f_equal (@memory 64 F)At:memory en=memory(dec_clock y));exact(Wy a Na).
- split;[rewrite Dz;exact Dy|rewrite Bz;exact By]. }
pose proof(truncate_loop_inv P Step s1 m P1 Loop)as(_ & _ & Rm & Wm & Dm & Bm).
destruct(return_mem _ _ _ _ Ret)as(Mu & _).
destruct(evaluate_invariants _ _ _ _ Ret)as(Du & _ & Bu & _).
split;[|split;[|split]].
- apply(truncate_row_data m _ hp r);[exact Mu|exact Du|exact Bu|exact Rm].
- intros a Na;change(memory u a=memory s a);rewrite Mu;exact(Wm a Na).
- change(memaddrs u=memaddrs s);rewrite Du;exact Dm.
- change(be u=be s);rewrite Bu;exact Bm.
Qed.

(* The reusable group survives truncating one of its members: owners (packet and builder regions
   included) and peers are untouched, and the truncated row stays ready and linked. *)
Theorem truncate_group_member {F}(s t:state 64 F)hp owns prefix r suffix ret:
let members:=prefix++r::suffix in
mapped s ->has_word s(strlit "t")(table_address r) ->truncate_row s hp r ->
reusable_instance_group s hp owns members ->List.NoDup(map table_address members) ->
evaluate(function_body guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
reusable_instance_group t hp owns members /\truncate_row t hp r /\memaddrs t=memaddrs s /\be t=be s /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros members M T Row Group Unique Run.
destruct(truncate_member_writes s t hp r ret M T Row Run)as(Rt & W & D & B).
pose proof Rt as((_ & _ & _ & Rep) & _).
destruct(runtime_mutated_member s t hp owns prefix r suffix Group Unique D B W Rep)as(G & Keep).
exact(conj G(conj Rt(conj D(conj B Keep)))).
Qed.
End Qz1826.

Module Qz1827.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Import Qz662 Qz674 Qz549 Qz581 Qz535 Qz577.
Import alignment.
Import Qz572 Qzea9 Qzeab Qzeac Qzd9b Qze94 Qzd97 Qzd91 Qzd8a Qzd8d Qz582 Qze95 Qz16b Qz158.
Import Qzea8 Qzead Qzeaf.
Import Qz85d Qzeb0 Qzeb1 Qzeb2 Qze9d.
Import Qzeb3 Qze98 Qzebb Qz163 Qz161 Qz14b.
Import Qz1826 Qzebc Qzeed Qz1720 Qz14a Qz8f Qz1431 Qz101f Qze9a Qzd4 Qzd2 Qz1 Qz17c Qz167d Qze48 Qz114d Qz10e1.

(* rollback_child_access on the shared warm rows: the two truncates (AA at child+168, AK at child+176)
   act on members of the reusable group; each row's ready/linked evidence is carried across the other
   row's truncate by row disjointness, and the group, owners and listed globals are framed. *)

Lemma trunc_call_run {F}(s u:state 64 F) child ti ni tab:
code s=guest_table ->has_word s(strlit "child")child ->gas_cell s child ti=panSem.Word tab ->
evaluate(trunc_call ti ni,s)=(None,u) ->
exists en z v,has_word en(strlit "t")tab /\state_frame en=state_frame s /\
evaluate(function_body guestFn_htab_truncate,en)=(Some(panSem.Return v),z) /\u=set_locals(locals s)z.
Proof.
intros C Child T E.
unfold trunc_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A in E;try discriminate E.
cbn [extra.OPT_MMAP] in A.
destruct (eval s (child_gas_load ti)) as [table_value|] eqn:Tv in A;try discriminate A.
destruct (eval s (child_gas_load ni)) as [saved_value|] eqn:Nv in A;try discriminate A;injection A as <-.
assert (Ev:table_value=ValWord tab).
{ change (eval s (panLang.Load One (Qz1.increment (strlit "child") (n2w ti)))=Some table_value) in Tv;cbn [eval] in Tv;rewrite (increment_eval s _ _ (n2w ti) Child) in Tv.
cbn [ValWord is_wf_shape mem_load mem_load_f] in Tv;destruct (classical_dec _) in Tv;try discriminate Tv.
unfold gas_cell in T;rewrite T in Tv;injection Tv as <-;reflexivity. }
subst table_value.
assert (Fn:FLOOKUP guest_table (strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(function_body guestFn_htab_truncate,One))) by (vm_compute;reflexivity).
destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in E;try discriminate E.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct (clock s=?0) eqn:Clock in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context [evaluate(_,?st)]=>set (entry:=st) in E end.
lazymatch type of E with context [evaluate(?p,entry)]=>destruct (evaluate(p,entry)) as [[r|] z] eqn:B in E end;try discriminate E.
destruct r;try discriminate E;destruct (negb _) in E;try discriminate E;injection E as <-.
exists entry,z,v;split;[reflexivity|split;[reflexivity|split;[exact B|reflexivity]]].
Qed.

Theorem rollback_access_runtime {F}(e t:state 64 F)child ret hp owns members rA rK:
mapped e ->has_word e(strlit "child")child ->
reusable_instance_group e hp owns members ->List.NoDup(map table_address members) ->
List.In rA members ->List.In rK members ->table_address rA<>table_address rK ->
truncate_row e hp rA ->truncate_row e hp rK ->
gas_cell e child 168=panSem.Word(table_address rA) ->gas_cell e child 176=panSem.Word(table_address rK) ->
~instance_cell rA(child+n2w 176)%w ->
evaluate(function_body guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->
reusable_instance_group t hp owns members /\truncate_row t hp rA /\truncate_row t hp rK /\
memaddrs t=memaddrs e /\be t=be e /\
(forall b n a,owns b n ->contained_word b n a ->memory t a=memory e a) /\
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
Proof.
intros M Ch G U IA IK Ne RA RK SA SK Keep176 Run.
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"] ->FLOOKUP(globals t)k=FLOOKUP(globals e)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))access_keys k In)as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qz17c.run_keeps_key k access_allow Closed(_,e)(proj1 M)Checked _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
pose proof(proj2 G rK rA IK IA(fun E=>Ne(eq_sym E)))as ApKA.
rewrite child_access_shape in Run.
destruct(seq_some _ _ _ _ _ Run)as[R1|(u & R1 & R2)].
{ destruct(ordinary_call_exit _ _ _ _ _ R1 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(trunc_call_run e u child 168 264 _(proj1 M)Ch SA R1)as(en1 & z1 & v1 & T1 & Fr1 & Run1 & ->).
assert(M1:mapped en1)by(change(mapped(state_frame en1));rewrite Fr1;exact M).
assert(RA1:truncate_row en1 hp rA)by exact(truncate_row_frame e en1 hp rA Fr1 RA).
assert(RK1:truncate_row en1 hp rK)by exact(truncate_row_frame e en1 hp rK Fr1 RK).
assert(G1:reusable_instance_group en1 hp owns members)by exact(reusable_rows_same_frame e en1 hp owns members Fr1 G).
destruct(truncate_member_writes en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_ & W1 & _ & _).
destruct(in_split _ _ IA)as(pa & sa & EA).
rewrite EA in G1,U.
destruct(truncate_group_member en1 z1 hp owns pa rA sa v1 M1 T1 RA1 G1 U Run1)as(Gz1 & RAz & Dz1 & Bz1 & Kz1).
rewrite <-EA in Gz1,U.
pose proof(truncate_row_apart en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in *.
assert(Cu:code u=guest_table)by(change(code z1=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(state_frame en1)=guest_table);rewrite Fr1;exact(proj1 M)).
assert(SKu:gas_cell u child 176=panSem.Word(table_address rK)).
{ unfold gas_cell in *;change(memory z1(child+n2w 176)%w=panSem.Word(table_address rK)).
rewrite(W1 _ Keep176);change(memory(state_frame en1)(child+n2w 176)%w=panSem.Word(table_address rK));rewrite Fr1;exact SK. }
destruct(seq_some _ _ _ _ _ R2)as[R3|(w & R3 & R4)].
{ destruct(ordinary_call_exit _ _ _ _ _ R3 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(trunc_call_run u w child 176 272 _ Cu Ch SKu R3)as(en2 & z2 & v2 & T2 & Fr2 & Run2 & ->).
assert(M2:mapped en2)by(change(mapped(state_frame en2));rewrite Fr2;exact(mapped_preserved _ _ _ _ Run1 M1)).
assert(Fu:state_frame u=state_frame z1)by reflexivity.
assert(RK2:truncate_row en2 hp rK)by exact(truncate_row_frame u en2 hp rK Fr2(truncate_row_frame z1 u hp rK Fu RKz)).
assert(RA2:truncate_row en2 hp rA)by exact(truncate_row_frame u en2 hp rA Fr2(truncate_row_frame z1 u hp rA Fu RAz)).
assert(G2:reusable_instance_group en2 hp owns members)by exact(reusable_rows_same_frame u en2 hp owns members Fr2(reusable_rows_same_frame z1 u hp owns members Fu Gz1)).
destruct(truncate_member_writes en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_ & W2 & _ & _).
destruct(in_split _ _ IK)as(pk & sk & EK).
rewrite EK in G2,U.
destruct(truncate_group_member en2 z2 hp owns pk rK sk v2 M2 T2 RK2 G2 U Run2)as(Gz2 & RKz2 & Dz2 & Bz2 & Kz2).
rewrite <-EK in Gz2,U.
pose proof(truncate_row_apart en2 z2 hp rK rA RA2 ApKA Dz2 Bz2 W2)as RAz2.
set(w:=set_locals(locals u)z2)in *.
assert(Ft:state_frame t=state_frame w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _ <-;reflexivity. }
assert(Fw:state_frame w=state_frame z2)by reflexivity.
rewrite Fw in Ft.
split;[exact(reusable_rows_same_frame z2 t hp owns members Ft Gz2)|].
split;[exact(truncate_row_frame z2 t hp rA Ft RAz2)|].
split;[exact(truncate_row_frame z2 t hp rK Ft RKz2)|].
split;[exact Dom|split;[exact Byt|split;[|exact Keys]]].
intros b n a O C.
rewrite(f_equal (@memory 64 F)Ft:memory t=memory z2),(Kz2 b n a O C).
change(memory(state_frame en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(Kz1 b n a O C).
change(memory(state_frame en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.

(* The same rollback threads the catalog pieces (directory, read bounds, builder index) through both
   truncates, with the same directory and index witnesses for AA and AK. *)



(* The returning rollback writes only inside the AA and AK cells. *)
Theorem rollback_access_writes {F}(e t:state 64 F)child ret hp owns members rA rK:
mapped e ->has_word e(strlit "child")child ->
reusable_instance_group e hp owns members ->
List.In rA members ->List.In rK members ->table_address rA<>table_address rK ->
truncate_row e hp rA ->truncate_row e hp rK ->
gas_cell e child 168=panSem.Word(table_address rA) ->gas_cell e child 176=panSem.Word(table_address rK) ->
~instance_cell rA(child+n2w 176)%w ->
evaluate(function_body guestFn_rollback_child_access,e)=(Some(panSem.Return ret),t) ->
writes_within(fun a=>instance_cell rA a \/instance_cell rK a)(memory e)(memory t).
Proof.
intros M Ch G IA IK Ne RA RK SA SK Keep176 Run.
pose proof(proj2 G rA rK IA IK Ne)as ApAK.
rewrite child_access_shape in Run.
destruct(seq_some _ _ _ _ _ Run)as[R1|(u & R1 & R2)].
{ destruct(ordinary_call_exit _ _ _ _ _ R1 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(trunc_call_run e u child 168 264 _(proj1 M)Ch SA R1)as(en1 & z1 & v1 & T1 & Fr1 & Run1 & ->).
assert(M1:mapped en1)by(change(mapped(state_frame en1));rewrite Fr1;exact M).
assert(RA1:truncate_row en1 hp rA)by exact(truncate_row_frame e en1 hp rA Fr1 RA).
assert(RK1:truncate_row en1 hp rK)by exact(truncate_row_frame e en1 hp rK Fr1 RK).
destruct(truncate_member_writes en1 z1 hp rA v1 M1 T1 RA1 Run1)as(_ & W1 & Dz1 & Bz1).
pose proof(truncate_row_apart en1 z1 hp rA rK RK1 ApAK Dz1 Bz1 W1)as RKz.
set(u:=set_locals(locals e)z1)in *.
assert(Fu:state_frame u=state_frame z1)by reflexivity.
assert(Cu:code u=guest_table)by(change(code z1=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Run1);change(code(state_frame en1)=guest_table);rewrite Fr1;exact(proj1 M)).
assert(SKu:gas_cell u child 176=panSem.Word(table_address rK)).
{ unfold gas_cell in *;change(memory z1(child+n2w 176)%w=panSem.Word(table_address rK)).
rewrite(W1 _ Keep176);change(memory(state_frame en1)(child+n2w 176)%w=panSem.Word(table_address rK));rewrite Fr1;exact SK. }
destruct(seq_some _ _ _ _ _ R2)as[R3|(w & R3 & R4)].
{ destruct(ordinary_call_exit _ _ _ _ _ R3 Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q. }
destruct(trunc_call_run u w child 176 272 _ Cu Ch SKu R3)as(en2 & z2 & v2 & T2 & Fr2 & Run2 & ->).
assert(M2:mapped en2)by(change(mapped(state_frame en2));rewrite Fr2;exact(mapped_preserved _ _ _ _ Run1 M1)).
assert(RK2:truncate_row en2 hp rK)by exact(truncate_row_frame u en2 hp rK Fr2(truncate_row_frame z1 u hp rK Fu RKz)).
destruct(truncate_member_writes en2 z2 hp rK v2 M2 T2 RK2 Run2)as(_ & W2 & _ & _).
set(w:=set_locals(locals u)z2)in *.
assert(Ft:state_frame t=state_frame w).
{ revert R4;rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros R4;injection R4 as _ <-;reflexivity. }
intros a Na.
rewrite(f_equal (@memory 64 F)Ft:memory t=memory z2),(W2 a(fun X=>Na(or_intror X))).
change(memory(state_frame en2)a=memory e a);rewrite Fr2.
change(memory z1 a=memory e a);rewrite(W1 a(fun X=>Na(or_introl X))).
change(memory(state_frame en1)a=memory e a);rewrite Fr1;reflexivity.
Qed.
End Qz1827.

Module Qz1828.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0d Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz6aa Qz1270 Qz4a Qz184 Qzd4 Qze97 Qzc08 Qzc06 Qz6a5 Qz670 Qz159 Qz4f Qz675 Qz11ab.
Open Scope N_scope.
Local Opaque evaluate.

(* Runtime-table ownership depends only on heap memory (below the heap pointer, hence below scratchStart), memaddrs,
   byte order and the heap_ptr/bs/ts globals. So it is kept by every step that frames memory below scratchStart and those
   globals -- in particular by every opcode dispatch that passes the reflected stack-effect check
   (RegisteredOpcodeCall.checked_opcode_call_frame). *)
Lemma ready_segments_below {F}(s:state 64 F)hp r c k:reusable_instance_ready s hp r ->instance_segments r c k ->w2n c+k<=w2n hp.
Proof.
intros(_ & _ & Wide & (_ & _ & _ & _ & End & pos & next & live & slots & Lay & _)) Seg.
pose proof Lay as((TR & NR & OR) & KF & KN & _).
unfold instance_segments,array_segments,table_segment in Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
unfold Qzc08.table_stride in *;lia.
Qed.

Lemma group_heap_frame {F}(s t:state 64 F)hp owns rows:
reusable_instance_group s hp owns rows ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->reusable_instance_group t hp owns rows.
Proof.
intros[All Peers]Dom Be Keep;split;[|exact Peers].
intros r I;destruct(All r I)as(Ready & Apart);split;[|exact Apart].
pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Be).
intros b n a Seg(Lo & Hi);apply Keep;pose proof(ready_segments_below s hp r b n Ready Seg);lia.
Qed.

Lemma rows_heap_frame {F}(s t:state 64 F)(base:word 64) rows items(bound:N):
(forall row,List.In row rows ->record_offset row+8<=bound) ->w2n base+bound<=dimword 64 ->
memaddrs t=memaddrs s ->(forall a,w2n base<=w2n a ->w2n a+8<=w2n base+bound ->memory t a=memory s a) ->
List.Forall2(represents_block_row s base)rows items ->List.Forall2(represents_block_row t base)rows items.
Proof.
intros Off Room Dom Keep R;induction R as[|row item rs its((D & V) & Sz & St) Rest IH];constructor.
- split;[split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact V| |]]|exact(conj Sz St)].
+ rewrite frame_slot_offset by(pose proof(Off row(or_introl eq_refl));lia);lia.
+ rewrite frame_slot_offset by(pose proof(Off row(or_introl eq_refl));lia);pose proof(Off row(or_introl eq_refl));lia.
- apply IH;intros r In;exact(Off r(or_intror In)).
Qed.

Theorem runtime_tables_heap_frame {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(hp & old & fresh & warm & Hp & Al & Lim & O1 & O2 & O3 & O4 & O5 & Bs & Ts & Rb & Rt & Rm & G & Nd & Own) Dom Be Keys Keep.
assert(SS:w2n heap_limit=scratchStart)by(rewrite limit_val,scratch_val;reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp) as Hd.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(group_heap_frame s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(rows_heap_frame s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(rows_heap_frame s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(rows_heap_frame s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.




(* The weaker frame sufficient for runtime-table ownership: only the memory below the entry heap pointer must be kept
   (temporary allocations above it, released before the step ends, are allowed), together with the registered globals. *)
End Qz1828.

Module Qz1829.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz869.
Import Qzd82 Qz866.
Import Qz6f4.
Import Qz521 Qz159 Qzd83.
Import Qzd84 Qz527 Qz151 Qz4a.
Import Qzd85 Qzd86 Qz378.
Import Qzd87.
Import Qz864 Qz867 Qzd89 Qzd88.
Import Qzdaf Qze99 Qze97 Qze96 Qzc06 Qzc08 Qz670 Qz675 Qz63e Qz505 Qz189 Qzd4 Qz14b.
Import Qz662 Qz674 Qz549 Qz581 Qz535 Qz577.
Import alignment.
Import Qz572 Qzea9 Qzeab Qzeac Qzd9b Qze94 Qzd97 Qzd91 Qzd8a Qzd8d Qz582 Qze95 Qz16b Qz158.
Import Qzea8 Qzead Qzeaf.
Import Qz85d Qzeb0 Qzeb1 Qzeb2 Qze9d.
Import Qzeb3 Qze98 Qzebb Qz163 Qz161 Qz14b.
Import Qz1827 Qz1826 Qzebc Qzeed Qze9b Qze9a Qz1432 Qzd60 Qz6a8 Qzd62 Qz1394 Qz16ac Qz170b Qz16fc Qz1321 Qz1431 Qzf0d Qz10e1 Qz114d Qzc08 Qz670 Qzc0c Qzd65 Qz8b7 Qzd5e Qzd5d Qz6aa Qz8c5 Qz6f5 Qz378 Qz4a Qzc06 Qzd4 Qz184 Qz6a5 Qz1266 Qz1828 Qzde Qz4f.
Import Parameters.
Import Qzf0c Qzd7b.

(* Repacking the warm driver invariant across the returning access rollback. *)

Lemma group_owners_weaken {F}(s:state 64 F)hp(small big:word 64->N->Prop)rs:
(forall b n,small b n ->big b n) ->reusable_instance_group s hp big rs ->reusable_instance_group s hp small rs.
Proof.
intros Sub(Each & Pair);split;[|exact Pair].
intros r In;destruct(Each r In)as(Rd & Ap);split;[exact Rd|].
intros b n c k Sm Seg;exact(Ap b n c k(Sub b n Sm)Seg).
Qed.

Lemma writes_apart_cells (m m':word_heap) rA rK q:
writes_within(fun a=>instance_cell rA a \/instance_cell rK a)m m' ->
apart_from(instance_segments rA)q ->apart_from(instance_segments rK)q ->
forall b len cell,instance_segments q b len ->contained_word b len cell ->m' cell=m cell.
Proof.
intros W ApA ApK b len cell Sq Cq;apply W;intros[(c & k & Sa & Ca)|(c & k & Sk & Ck)].
- pose proof(ApA c k b len Sa Sq)as X;unfold segment_apart,contained_word in *;lia.
- pose proof(ApK c k b len Sk Sq)as X;unfold segment_apart,contained_word in *;lia.
Qed.

Lemma nodup_same_member (l:list table_instance) x y:
List.NoDup(map table_address l) ->List.In x l ->List.In y l ->table_address x=table_address y ->x=y.
Proof.
induction l as[|h tl IH];intros U Ix Iy E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct Ix as[<-|Ix],Iy as[<-|Iy];auto.
- exfalso;apply Nh;rewrite E;apply in_map;exact Iy.
- exfalso;apply Nh;rewrite <-E;apply in_map;exact Ix.
Qed.

Lemma nodup_pair_distinct (pre:list table_instance) a b:
List.NoDup(map table_address(pre++[a;b])) ->table_address a<>table_address b.
Proof.
intros U E;rewrite map_app in U;apply NoDup_app_remove_l in U;cbn in U.
inversion U as[|? ? Na _];subst;apply Na;rewrite E;left;reflexivity.
Qed.

Lemma nodup_app_distinct (l1 l2:list table_instance) x y:
List.NoDup(map table_address(l1++l2)) ->List.In x l1 ->List.In y l2 ->table_address x<>table_address y.
Proof.
induction l1 as[|h tl IH];intros U I1 I2 E;[contradiction|].
cbn in U;inversion U as[|? ? Nh Ut];subst.
destruct I1 as[<-|I1].
- apply Nh;rewrite E;rewrite map_app;apply in_or_app;right;apply in_map;exact I2.
- exact(IH Ut I1 I2 E).
Qed.




(* The child+176 exclusion from the child record's placement: the record lies in scratch at or above
   heap_limit, while every ready row (replacement arrays included) ends below hp <= heap_limit. *)
Lemma frame_record_excludes_row {F}(s:state 64 F)hp r child:
frame_record child ->reusable_instance_ready s hp r ->w2n hp<=w2n heap_limit ->~instance_cell r(child+n2w 176)%w.
Proof.
intros(Lo & Hi & _)Rd Lim(c & k & Sg & C1 & C2).
pose proof(ready_segments_below s hp r c k Rd Sg)as Below.
pose proof limit_scratch as LS.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Fit:w2n child+176<dimword 64)by(unfold scratchEnd in Hi;lia).
rewrite frame_slot_offset in C1,C2 by exact Fit.
unfold scratchStart in *;lia.
Qed.

(* Finish-site form: the slot identities from child_message_links (load_table) plus the words held by the
   two child slots, and the exclusion from the child record's placement. *)



(* Every memory cell holds a word (load_cell_word), so the slot words come for free. *)
End Qz1829.

Module Qz182a.
Import Qz1825 Qz1824 Qz1823 Qz44f.
Import Qzd7b Qzf0c.
Import Qz10e4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzde.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qzd4.
Import asm.
Import Qz18.
Import Qz6f5.
Import Qz159.
Import Qz4a.
Import Qze97 Qzc06 Qzc08 Qz670 Qzd4.
Import alignment.
Import Qz1827 Qz1432 Qzd60 Qz6a8 Qz16fc Qz1321 Qzf0d Qzc08 Qz670 Qzc0c Qzd65 Qz8b7 Qzd5e Qzd5d Qz6aa Qz8c5 Qz6f5 Qz4a Qzc06 Qzd4 Qz6a5 Qzde.
Import Parameters.
Import Qzf0c Qzd7b.
(* Repacking the warm driver invariant across the returning access rollback. *)

Import Qz181c Qz181a Qz1829 Qz170a Qz1765 Qz114b Qz118d Qz114a Qz107e Qzed2 Qz2b5.
(* Truncating either warm table is above the catalog read frontier. This
   argument needs no warm row coverage in the directory's segment list. *)
Theorem beacon_access_rollback {F}(s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
mapped s ->has_word s(strlit "child")child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
message_warm_order s msg ->linked_slot s msg 152 ->linked_slot s msg 160 ->
child_message_links s child msg ->
frame_record child ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
message_warm_order t msg /\linked_slot t msg 152 /\linked_slot t msg 160 /\
(forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros M Ch Cover(RT & WC & Prot & h & st & H & Nx & Rst & Upper)HO L152 L160 (A168 & A176) Fr Run.
assert(C168:gas_cell s child 168=gas_cell s msg 152)by(rewrite !load_cell_word,A168;reflexivity).
assert(C176:gas_cell s child 176=gas_cell s msg 160)by(rewrite !load_cell_word,A176;reflexivity).
pose proof RT as(hp & old & fresh & warm & Hp & Al & Lim & BsTx & TxF & FM & MF & FH & Bs & Ts & Bo & Bf & Bw & G & U & OB).
unfold message_access_rows in Bw.
inversion Bw as[|xA wA lA wl RepA Bw2];subst.
inversion Bw2 as[|xK wK lK wl2 RepK Bw3];subst.
inversion Bw3;subst.
set(members:=(old++fresh)++[wA;wK])in *.
assert(Layout:runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh[wA;wK]).
{ refine(conj Hp(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bo(conj Bf(conj Bw(conj(group_owners_weaken s hp _ _ _ Cover G)(conj U(fun b len X=>OB b len(Cover b len X))))))))))))))))). }
assert(IA:List.In wA members)by(apply in_or_app;right;left;reflexivity).
assert(IK:List.In wK members)by(apply in_or_app;right;right;left;reflexivity).
assert(Ne:table_address wA<>table_address wK)by exact(nodup_pair_distinct _ _ _ U).
pose proof RepA as((_ & SA0) & _ & _);pose proof RepK as((_ & SK0) & _ & _);cbn[record_offset]in SA0,SK0.

destruct(L152 hp Hp)as(r1 & S1 & T1).
assert(E1:r1=wA).
{ apply(nodup_same_member members);[exact U| |exact IA|].
- exact(linked_slot_in_items s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 152 176 r1 Layout ltac:(cbn;tauto)S1(proj1 T1)).
- rewrite S1 in SA0;injection SA0 as E;exact E. }
subst r1.
destruct(L160 hp Hp)as(r2 & S2 & T2).
assert(E2:r2=wK).
{ apply(nodup_same_member members);[exact U| |exact IK|].
- exact(linked_slot_in_items s bs pl rows n bo arr tx log _ msg fence first hp old fresh[wA;wK]msg 160 176 r2 Layout ltac:(cbn;tauto)S2(proj1 T2)).
- rewrite S2 in SK0;injection SK0 as E;exact E. }
subst r2.
assert(SA:gas_cell s child 168=Word(table_address wA))by(rewrite C168;exact S1).
assert(SK:gas_cell s child 176=Word(table_address wK))by(rewrite C176;exact S2).
pose proof(frame_record_excludes_row s hp wA child Fr (proj1 T1) Lim)as K176.
destruct(rollback_access_runtime s t child ret hp owns members wA wK M Ch G U IA IK Ne T1 T2 SA SK K176 Run)as(Gt & TAt & TKt & Dt & Bt & Keep & Keys).
pose proof(rollback_access_writes s t child ret hp owns members wA wK M Ch G IA IK Ne T1 T2 SA SK K176 Run)as W.
assert(Hpt:heap_ptr_at t hp)by(unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact Hp).
assert(Bst:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Keys by(cbn;tauto);exact Bs).
assert(Tst:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
assert(Ht0:forall hp0,heap_ptr_at t hp0 ->hp0=hp)by(intros hp0 H0;unfold heap_ptr_at in *;rewrite Hpt in H0;inversion H0;reflexivity).
assert(Fit80:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Fit72:w2n tx+72<=dimword 64)by(pose proof(w2n_lt fence);lia).
assert(Fit176:w2n msg+176<=dimword 64)by(pose proof(w2n_lt first);lia).
assert(OwnBs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(OwnTx:owns tx 72)by(apply Cover;left;right;auto).
assert(OwnMsg:owns fence(w2n first-w2n fence))by(apply Cover;right;split;reflexivity).
assert(MsgMem:forall off,off+8<=176 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Le;apply(Keep fence(w2n first-w2n fence));[exact OwnMsg|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
assert(Slot:forall base off len v,owns base len ->w2n base+len<=dimword 64 ->off+8<=len ->gas_cell s base off=v ->gas_cell t base off=v).
{ intros base off len v O Fit Le S;unfold gas_cell in *;rewrite(Keep base len _ O);[exact S|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
assert(Fbs:table_bindings_frame s t bs 80)by(split;[exact Dt|intros a C;exact(Keep bs 80 a OwnBs C)]).
assert(Ftx:table_bindings_frame s t tx 72)by(split;[exact Dt|intros a C;exact(Keep tx 72 a OwnTx C)]).
assert(Fmsg:table_bindings_frame s t msg 176).
{ split;[exact Dt|intros a C;apply(Keep fence(w2n first-w2n fence)a OwnMsg);unfold contained_word in *;lia]. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 Fit80);[|exact Fbs|exact Bo].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 Fit72);[|exact Ftx|exact Bf].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Bwt:List.Forall2(represents_block_row t msg)message_access_rows[wA;wK]).
{ apply(transfer_table_bindings s t msg _ _ 176 Fit176);[|exact Fmsg|exact Bw].
intros row Irow;cbn[message_access_rows List.In]in Irow;destruct Irow as[<-|[<-|[]]];cbn;lia. }
assert(RTt:runtime_tables_owning t bs tx msg fence first owns).
{ exists hp,old,fresh,[wA;wK].
exact(conj Hpt(conj Al(conj Lim(conj BsTx(conj TxF(conj FM(conj MF(conj FH(conj Bst(conj Tst(conj Bot(conj Bft(conj Bwt(conj Gt(conj U OB))))))))))))))). }
assert(Other:forall q,List.In q members ->table_address q<>table_address wA ->table_address q<>table_address wK ->
forall b len cell,instance_segments q b len ->contained_word b len cell ->memory t cell=memory s cell).
{ intros q I NA NK;exact(writes_apart_cells _ _ wA wK q W(proj2 G q wA I IA NA)(proj2 G q wK I IK NK)). }
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ pose proof HO as(A & K);unfold load_table in A,K;unfold gas_cell in S1,S2;rewrite S1 in A,K;rewrite S2 in K.
change(w2n msg+176<=w2n(table_address wA))in A.
change(w2n(table_address wA)+88<=w2n(table_address wK))in K.
intros a End;apply W;intros[(b & len & Seg & C)|(b & len & Seg & C)];unfold contained_word in C.
- pose proof(reusable_table_start s hp wA b len (proj1 T1)Seg);lia.
- pose proof(reusable_table_start s hp wK b len (proj1 T2)Seg);lia. }
assert(Names:forall k,List.In k[strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_rollback_child_access)
ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
assert(Preserve:forall ix,instance_ready s hp ix ->
(forall b len,instance_segments ix b len ->w2n b+len<=w2n fence) ->instance_ready t hp ix).
{ intros ix (Base & Wd & Wide & Live) Ceiling.
split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes ix)_ Live(N.le_refl _) Wd eq_refl Dt Bt).
intros b len a Seg C;specialize(Ceiling b len Seg);unfold contained_word in C;apply Early;lia. }
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof(Preserve st Rst Upper)as RstV.
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)))by(rewrite Names by(cbn;tauto);exact Nx).
assert(Storage:storage_index_protected t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' hp ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t hp r)by(intros r I;exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))).

assert(Eo:old'=old).
{ refine(eq_sym(reusable_rows_unique t hp hp' bs _ old old' Bot B' _ _));[intros r I;apply Rv;apply in_or_app;now left|intros r I;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(reusable_rows_unique t hp hp' tx _ fresh fresh' Bft T' _ _));[intros r I;apply Rv;apply in_or_app;now right|intros r I;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp Bo Bf(fun r I=>proj1(proj1 G r(in_or_app _ _ _(or_introl I))))Nx Rst). }
assert(MsgW:forall off v,off+8<=176 ->gas_cell s msg off=v ->gas_cell t msg off=v).
{ intros off v Le S;unfold gas_cell in *;rewrite(MsgMem off Le);exact S. }
split.
2:{ split;[unfold message_warm_order,load_table in *;rewrite(MsgMem 152 ltac:(lia)),(MsgMem 160 ltac:(lia));exact HO|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wA;split;[exact(MsgW 152 _ ltac:(lia)S1)|exact TAt]|].
split;[intros hp0 H0;rewrite(Ht0 hp0 H0);exists wK;split;[exact(MsgW 160 _ ltac:(lia)S2)|exact TKt]|exact(conj Early Keep)]. }
split;[exact RTt|split;[|split;[exact Storage|exists hp,st;exact(conj Hpt(conj Nt(conj RstV Upper)))]]].
destruct WC as(hc & segments & records & zones & oldc & freshc & index & Hc & Dir & Boc & Bfc & Grc & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
assert(Eh:hc=hp)by(unfold heap_ptr_at in *;rewrite Hp in Hc;inversion Hc;reflexivity).
subst hc.
assert(Eo:oldc=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ oldc old Boc Bo);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_introl I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Ef:freshc=fresh).
{ apply(bound_reusable_rows_unique s hp hp tx _ freshc fresh Bfc Bf);intros q I.
- exact(proj1(proj1 Grc q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
subst oldc freshc.
assert(Parts:forall b len,directory_read_piece s hp dir segments records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L High];pose proof(proj1 Reads b len Piece);apply Early;lia. }
pose proof(catalog_directory_piece_frame s t hp hp dir segments segments records zones Dir M Dt Bt Hpt
(N.le_refl _)(or_introl eq_refl)(Names _ (or_introl eq_refl)) Parts)as Dirt.
pose proof(Preserve index Ready(proj2 Reads index Name Ready))as Readyt.
pose proof(Names _ (or_intror(or_introl eq_refl)))as Idx.
pose proof(eq_trans Idx Name)as Namet.
pose proof(catalog_reads_before_frame s t hp hp dir segments segments records zones(w2n fence)index Dir Reads Parts Name Idx Ready Readyt)as Readst.
assert(Grt:reusable_instance_group t hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh)).
{ split;[|exact(proj2 Grc)].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))|exact(proj2(proj1 Grc r I))]. }
assert(Strongt:forall r,List.In r(old++fresh) ->
(List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell t tx i=Word(table_address r)) ->instance_ready t hp r).
{ intros r I C.
assert(Cs:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct C as[O|(i & Ii & Gi)];[left;exact O|right;exists i;split;[exact Ii|]].
assert(Li:i+8<=72)by(cbn in Ii;repeat destruct Ii as[<-|Ii];try contradiction;lia).
unfold gas_cell in *;rewrite<-(Keep tx 72(tx+n2w i)%w OwnTx);[exact Gi|unfold contained_word;rewrite frame_slot_offset by lia;lia]. }
pose proof(Strong r I Cs)as(Base & Width0 & Wide & Contents).
assert(Ir:List.In r members)by(apply in_or_app;left;exact I).
assert(NA:table_address r<>table_address wA)by exact(nodup_app_distinct _ _ r wA U I(or_introl eq_refl)).
assert(NK:table_address r<>table_address wK)by exact(nodup_app_distinct _ _ r wK U I(or_intror(or_introl eq_refl))).
split;[exact Base|split;[exact Width0|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _(table_lanes r)_ Contents(N.le_refl _)Width0 eq_refl Dt Bt _).
exact(Other r Ir NA NK). }
exists hp,segments,records,zones,old,fresh,index.
exact(conj Hpt(conj Dirt(conj Bot(conj Bft(conj Grt(conj Strongt(conj Sep(conj Namet(conj Width(conj Start(conj Readyt(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions Readst))))))))))))))))).
Qed.

Import Qz181f Qz129f Qz177b Qz140e.
Corollary beacon_rollback_orders {F}(head s t:state 64 F)child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns:
mapped s ->has_word s(strlit "child")child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->linked_slot s msg 152 ->linked_slot s msg 160 ->
child_message_links s child msg ->frame_record child ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
driver_orders bs pl bo msg tx head t /\linked_slot t msg 152 /\linked_slot t msg 160.
Proof.
intros M Ch Cover Inv ((Warm & Fields) & Old) AA AK Links Fr Run.
destruct(beacon_access_rollback s t child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns
M Ch Cover Inv Warm AA AK Links Fr Run)as(Post & WarmT & At & Kt & Early & Keep).
split;[exact Post|split;[|exact(conj At Kt)]].
pose proof(proj1 Inv)as(h & _ & _ & _ & _ & _ & _ & _ & Tx & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit).
pose proof(w2n_lt h);pose proof(w2n_lt fence).
split.
- split;[exact WarmT|apply(transaction_field_floor_frame s t tx Fields)].
intros spec I;pose proof(tx_record_offsets spec I);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
- intros a E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Limit pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Limit bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as B.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx a ltac:(lia) ltac:(lia) E)as(b & len & R & Within).
exact(eq_trans(Keep b len a(C b len R)Within)(Old a E)).
Qed.
End Qz182a.

Module Qz182b.
Import Qz1825 Qz1824 Qz1823 Qz44f.
Import Qzd7b Qzf0c.
Import Qz10e4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzde.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz181c Qz182a Qz181f Qz181e Qzde Qzef6 Qzf0c Qz1343 Qzd7b Qz48b Qz48c Qz18 Qz16fc Qzd65 Qz8b7 Qzf0d Qze1 Qz159 Qzd4 Qz54 Qz6f5.

Import Qzebc.
Lemma beacon_link_frame {F}(s t:state 64 F)msg off:
state_frame t=state_frame s ->linked_slot s msg off ->linked_slot t msg off.
Proof.
intros E Link hp H;change(heap_ptr_at(state_frame t)hp)in H;rewrite E in H.
destruct(Link hp H)as(r & Slot & Row);exists r;split;[|exact(truncate_row_frame s t hp r E Row)].
unfold gas_cell;rewrite(f_equal (@memory 64 F)E:memory t=memory s);exact Slot.
Qed.

Theorem beacon_rollback_call {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage:
mapped s ->has_word s(strlit "child")child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
driver_orders bs pl bo msg tx head s ->child_access_rows s bound child account storage ->
child_message_links s child msg ->frame_record child ->
evaluate(rollback_child_call,s)=(None,t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t /\
driver_orders bs pl bo msg tx head t /\linked_slot t msg 152 /\linked_slot t msg 160.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call.
pose proof(proj1 Inv)as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Gr & _).
destruct(rollback_warm_members s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_ & A & K).
pose proof Access as(AT & KT & _);pose proof Links as(LA & LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(function_body guestFn_rollback_child_access,One)))
by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(unary_return s t _ _ _ child _ Fn Arg Call)as(ret & last & Body & ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:has_word en(strlit "child")child)by(unfold has_word,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:linked_slot s msg 152).
{ intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists account;split;[rewrite AT,LA;apply load_cell_word|exact A]. }
assert(AK:linked_slot s msg 160).
{ intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exists storage;split;[rewrite KT,LK;apply load_cell_word|exact K]. }
destruct(beacon_rollback_orders head en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover
(beacon_runtime_frame s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv)
(driver_orders_memory bs pl bo msg tx head s en eq_refl Orders)
(beacon_link_frame s en msg 152 eq_refl AA)(beacon_link_frame s en msg 160 eq_refl AK) Links Fr Body)as(Post & Q & AA' & AK').
set(u:=set_locals(locals s)last).
split;[exact(beacon_runtime_frame last u bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Post)|].
split;[exact(driver_orders_memory bs pl bo msg tx head last u eq_refl Q)|exact(conj(beacon_link_frame last u msg 152 eq_refl AA')(beacon_link_frame last u msg 160 eq_refl AK'))].
Qed.
End Qz182b.

Module Qz182c.
Import Qz1825 Qz1824 Qz1823 Qz44f.
Import Qz492 Qz2b5.
Import Qzd7b Qzf0c.
Import Qz10e4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzde.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz181c Qz182a Qz181f Qz181e Qzde Qzef6 Qzf0c Qz1343 Qzd7b Qz48b Qz48c Qz18 Qz16fc Qzd65 Qz8b7 Qzf0d Qze1 Qz159 Qzd4 Qz54 Qz6f5.


Import Qz182b Qz181d Qz1576 Qz107e Qz4f Qz4a Qz131b Qz8b1 Qzd62.
Import Parameters.
Open Scope N_scope.
Section Accounting.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Definition beacon_state (s:state 64 F):=
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s /\
driver_orders bs pl bo msg tx head s.

Lemma beacon_heap_transfer(s t:state 64 F):
mapped s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
beacon_state s ->beacon_state t.
Proof.
intros M D B Keys St Words ((Tables & Catalog & Storage) & Orders).
pose proof Tables as(hp & os & fs & ws & H & A & Max & _).
change(w2n hp<=scratchStart)in Max.
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Words;lia).
destruct(catalog_from_older_heap s t hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns
M D B Keys H Low (fun _ _ W=>or_introl W) Tables Catalog)as(T' & C').
split;[|exact(driver_orders_low head s t bs pl rows n bo arr tx log buf msg fence first packet stop hp H Low Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(beacon_storage_keep s t bs tx buf arr msg fence first owns Tables Storage D B).
- intros h P;unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact P.
- exact St.
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as E;injection E as <-;exact(Low a L).
Qed.

Lemma beacon_failed_accounting(s t:state 64 F)parent r:
mapped s ->active_child s parent ->frame_record parent ->
evaluate(failed_accounting,s)=(r,t) ->beacon_state s ->beacon_state t.
Proof.
intros M Act (Low & High & _) Run Inv.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(beacon_heap_transfer s t M D B (fun k _=>failed_accounting_key s t r k(proj1 M)Run)
(failed_accounting_key s t r _ (proj1 M)Run));[|exact Inv].
intros a Bound;apply(failed_accounting_frame s t parent r(proj1 M)Act Run a).
intros i I E;subst a;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in High;change(dimword 64)with 18446744073709551616 in *.
rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.







End Accounting.
End Qz182c.

Module Qz182d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz137a Qz1572 Qz6aa Qz1787 Qz6a8 Qzd4 Qz3 Qz1 Qz18 Qz143c Qzc0c Qzed2 Qz1395 Qze97 Qzf0d Qz670 Qzc08 Qzd5f Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc Qz4f.
Import Qz1575.
Import Qz1574.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem mark_tables {F}(s t:state 64 F)bs tx msg fence first dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
mark_slot s bs tx dst ->supported_mark s owns dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Supported ArgD Key Val Run.
destruct(split_mark s bs tx dst old fresh Block Tx Slot)as(front & target & post & Rows & Di & _ & Replace).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence) Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->table_address target<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (target::front++tail)
(fun r=>proj2(middle_members front tail target r)) Gr)as Group.
destruct(mark_group_insert s t hp owns target (front++tail) key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence) Key Val Run)
as(top & arrays & P & Al & Span & Origin & Members & Keep).
pose proof(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members front tail (replace_arrays target arrays)r)) Members)as Final.
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
destruct(Replace arrays)as(os & fs & New & Bind & _).
exists top,os,fs,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
assert(B:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(TxB:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t B TxB)as[OldB FstB];split;[exact OldB|split;[exact FstB|]]. split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(os++fs)++warm=front++replace_arrays target arrays::tail)by(unfold tail;rewrite New,<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qz182d.

Module Qz182e.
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

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06.
Import Qzed2 Qz6a5 Qze96.

Import Qz15c5 Qzf0d Qze97 Qzc08 Qz159.

(* Extend the regions owned by the runtime tables with extra regions that every group table avoids and that lie in the heap. *)
Theorem runtime_tables_extend {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
(forall hp old fresh warm,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall r,List.In r((old++fresh)++warm) ->apart_from X r) ->
(forall b len,X b len ->88<=w2n b /\24<=len /\forall hp,heap_ptr_at s hp ->w2n b+len<=w2n hp) ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds) Apart Inside.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|split;[exact ND|]].
- intros r I;destruct(proj1 G r I)as(R & A);split;[exact R|].
intros b n c k[O|Xx]Seg;[exact(A b n c k O Seg)|exact(Apart h os fs ws H Bl Tr Wa G r I b n c k Xx Seg)].
- intros b n[O|Xx];[exact(Bounds b n O)|destruct(Inside b n Xx)as(L & S & E);exact(conj L(conj S(E h H)))].
Qed.
End Qz182e.

Module Qz182f.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1321 Qz54 Qz159 Qz4f.
Open Scope N_scope.


Import Qzf0d Qz159.
Import Qz182e Qz1395 Qz1828.
Definition preserves_reservations {F}(x y:state 64 F)bs tx msg fence first:=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->runtime_tables_owning y bs tx msg fence first owns.

Lemma preserve_reservations_frame {F}(x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->preserves_reservations x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(runtime_tables_heap_frame x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- intros k _;now rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
- intros a _;now rewrite(f_equal(@memory 64 F)Same:memory y=memory x).
Qed.

Lemma join_reservations {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & Bs & Ts & Bl & Tr & Wa & G & ND & Bounds).
apply(runtime_tables_extend s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I.
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s hp h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s hp h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s hp h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)).
- intros b len O;destruct(Bounds b len O)as(L & K & E);split;[exact L|split;[exact K|]].
intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact E.
Qed.

Import Qz1784 Qz1ba.
Lemma preserve_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first:
preserves_reservations x y bs tx msg fence first ->preserves_reservations y z bs tx msg fence first ->
preserves_reservations x z bs tx msg fence first.
Proof. intros A B owns R;exact(B owns(A owns R)). Qed.

Lemma preserve_reservations_count {F}(x y:state 64 F)bs tx msg fence first(count:word 64):
state_frame y=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock x)) ->
preserves_reservations x y bs tx msg fence first.
Proof.
intros Same owns R.
refine(runtime_tables_heap_frame x y bs tx msg fence first owns R(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)_ _).
- assert(Gl:globals y=globals x |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Same).
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)(f_equal(@memory 64 F)Same)).
Qed.

Lemma layout_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h stop os fs ws:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->heap_ptr_at t stop ->
aligned 3 stop ->w2n h<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lookup_layout_cell bs tx msg ((os++fs)++ws) a ->memory t a=memory s a) ->
preserves_reservations s t bs tx msg fence first.
Proof.
intros (H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G & _) P Al Span BG TG D B LK owns R.
refine(reserved_tables_across_layout_frame s t bs tx msg fence first h stop owns R H P Al Span BG TG D B _).
intros old fresh warm L1 L2 L3 Gr.
assert(E1:old=os).
{ apply(reusable_bound_rows_agree s h h bs _ _ _ L1 Bl);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(reusable_bound_rows_agree s h h tx _ _ _ L2 Tr);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(reusable_bound_rows_agree s h h msg _ _ _ L3 Wa);intros q J;
[refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact LK.
Qed.
End Qz182f.

Module Qz1830.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc08 Qze97 Qze98 Qzc06 Qz10ed Qzc07 Qz10e4 Qze99 Qz662 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Open Scope N_scope.
Import Qz1378 Qzebc Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79 Qz66e.
Theorem insert_linked_row_with_reusable_peers {F}(s t:state 64 F)hp owns r rows key value ret:
truncate_row s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\truncate_row t stop(replace_arrays r new) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros Row(Items & Pairs) Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(reusable_table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base & Width & Wide & Rep) & Shape).
pose proof Rep as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
set(a0:=table_arrays_at r).
assert(Q:resident_table_query(table_address r)hp(array_keys a0)(array_nodes a0)(array_order a0)
(array_capacity a0)(table_stride r)key(table_bytes r)).
{ apply resident_from_separation;[unfold table_key_width in Width;lia|exact(proj1(proj2(proj2(proj2(proj2 Lay)))))|exact Fit| |].
- intros x W;destruct(Query x W)as(b & n & O & [_ End]);pose proof(Safe b n O);lia.
- intros x W;destruct(Query x W)as(b & n & O & Own).
destruct(proj1(apart_as_segments _ _)Full b n O)as(A & B & C & D).
unfold table_regions;pose proof(contained_outside _ _ _ _ _ Own A);
pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);
pose proof(contained_outside _ _ _ _ _ Own D);tauto. }
assert(Frame:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L & Sz & End).
exact(reusable_set_segment s t hp r key value ret(proj1 Row) H Hi M T K V Run b n x L Sz End
(proj1(apart_as_segments _ _)Full b n O) C). }
destruct(setter_layout_globals s t hp ret M H Ah Hi Run)as(_ & stop & P & Al & Span).
assert(Result:exists a, (replace_arrays r a=r \/w2n hp<=w2n(array_keys a)) /\
truncate_row t stop(replace_arrays r a) /\apart_from(other_segments owns rows)(replace_arrays r a)).
{ destruct(resident_query_truncate_result s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns & ord & top & Ptr & _ & Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(raise_row_bound _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(apart_relocated t _ r hp stop ns ord Full (fun b n O=>proj2(proj2(Safe b n O))) Grown). }
destruct Result as(a & Origin & Strong & Apart).
set(fresh:=replace_arrays r a)in *.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q [<-|In].
+ split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.
End Qz1830.

Module Qz1831.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1436 Qzd5f Qzc08 Qzc06 Qz670 Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz4f Qz2ac Qze3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Import Qz1438 Qz143b Qze97.
Import Qz1439 Qz662 Qz1101.
Import Qz1571 Qz1830 Qzebc.
Theorem linked_insert_preserves_directory {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(forall x,query_words key(table_bytes dst)x ->exists b n,other_segments owns rows b n /\contained_word b n x) ->
w2n key+table_bytes dst<=dimword 64 ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
truncate_row s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
truncate_row t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:reusable_instance_group s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,query_words key(table_bytes dst)x ->exists b n,other_segments protected rows b n /\contained_word b n x).
{ intros x X;destruct(Query x X)as(b & n & [O|Peer] & W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(insert_linked_row_with_reusable_peers s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width (proj1 Dir) Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(body,s)(proj1 Ms) eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r [<-|In].
* exact(catalog_relocated_reusable s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))(proj1 NewStrong) eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz1831.

Module Qz1832.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qzc08 Qze97 Qze98 Qzc06 Qz10ed Qzc07 Qz10e4 Qze99 Qz662 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Open Scope N_scope.
Import Qz1378 Qzebc Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79 Qz66e.
Import Qz1830.
Import finite_map.
Import panLang.
Import Qz1436 Qzd5f Qzc08 Qzc06 Qz670 Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz4f Qz2ac Qze3.
Import Qz1438 Qz143b Qze97.
Import Qz1439 Qz662 Qz1101.
Import Qz1571 Qz1830 Qzebc.
Import Qz1831.

(* insert_linked_row_with_reusable_peers taking the resident query directly (no owned-query/fit premises). *)
Theorem insert_linked_row_resident {F}(s t:state 64 F)hp owns r rows key value ret:
truncate_row s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\truncate_row t stop(replace_arrays r new) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros Row(Items & Pairs) Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(reusable_table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base & Width & Wide & Rep) & Shape).
pose proof Rep as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L & Sz & End).
exact(reusable_set_segment s t hp r key value ret(proj1 Row) H Hi M T K V Run b n x L Sz End
(proj1(apart_as_segments _ _)Full b n O) C). }
destruct(setter_layout_globals s t hp ret M H Ah Hi Run)as(_ & stop & P & Al & Span).
assert(Result:exists a, (replace_arrays r a=r \/w2n hp<=w2n(array_keys a)) /\
truncate_row t stop(replace_arrays r a) /\apart_from(other_segments owns rows)(replace_arrays r a)).
{ destruct(resident_query_truncate_result s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns & ord & top & Ptr & _ & Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(raise_row_bound _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(apart_relocated t _ r hp stop ns ord Full (fun b n O=>proj2(proj2(Safe b n O))) Grown). }
destruct Result as(a & Origin & Strong & Apart).
set(fresh:=replace_arrays r a)in *.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q [<-|In].
+ split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.

Local Abbreviation body:=(function_body guestFn_htab_set).
(* linked_insert_preserves_directory with the resident query premise; also exports the relocation origin. *)
Theorem linked_insert_preserves_directory_resident {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
resident_table_query(table_address dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(array_capacity(table_arrays_at dst))(table_stride dst)key(table_bytes dst) ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
truncate_row s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
truncate_row t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:reusable_instance_group s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
destruct(insert_linked_row_resident s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(body,s)(proj1 Ms) eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r [<-|In].
* exact(catalog_relocated_reusable s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))(proj1 NewStrong) eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz1832.

Module Qz1833.
Import Qz2b5 Qz4f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd5f Qzc08 Qz670 Qz159 Qzd4 Qz18 Qz1 Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qze97 Qzed2.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qzebc.
Import Qz153e Qz1832.
Import Qz1ba Qzd52 Qzdcb Qze9b Qzeb3 Qze9a Qze9f Qz54 Qze98.
(* Carry additional rows by address. Their arrays may move during replay. *)
Definition tracked_group {F}(x:state 64 F)log b len (extra:word 64->Prop):=
exists hp items count,heap_ptr_at x hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals x)journal_key=Some(ValWord count) /\
reusable_instance_group x hp (fun c k=>(c=b /\k=len) \/ (c=log /\k=journal_bytes)) items /\
List.NoDup(map table_address items) /\
(forall i tab,w2n i<w2n count ->gas_cell x(journal_slot log i)0=Word tab ->List.In tab(map table_address items)) /\
(forall t,extra t ->List.In t(map table_address items)).
Definition journal_group {F}(x:state 64 F)log b len:=tracked_group x log b len (fun _=>False).

Lemma group_data {F}(x y:state 64 F) hp owns items:
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
reusable_instance_group x hp owns items ->reusable_instance_group y hp owns items.
Proof.
intros Mem Dom Byte (Rows & Pairs);split;[|exact Pairs].
intros r I;destruct(Rows r I)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame x y hp hp _ _ _ (table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.

Lemma group_frame {F}(x y:state 64 F) log b len extra:
state_frame y=state_frame x ->tracked_group x log b len extra ->tracked_group y log b len extra.
Proof.
intros Same(h & items & count & P & A & L & N & Gr & ND & C & Covered).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Same).
exists h,items,count;unfold heap_ptr_at;rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
refine(conj P(conj A(conj L(conj N(conj _ (conj ND _)))))).
- exact(group_data x y h _ items Mem(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)Gr).
- split;[unfold gas_cell;rewrite Mem;exact C|exact Covered].
Qed.

Lemma group_write {F}(s t:state 64 F) hp owns items tab key rv r:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
reusable_instance_group s hp owns items ->List.NoDup(map table_address items) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
List.In tab(map table_address items) ->table_address r=tab ->truncate_row s hp r ->journal_key_region hp r key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/
(exists value,has_word s(strlit "value")value /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->
exists stop items',heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
reusable_instance_group t stop owns items' /\map table_address items'=map table_address items /\
(forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a) /\
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M H Al Lim Gr ND Bounds I Addr Row J T K Run.
apply in_map_iff in I as(q & Eq & I).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr q I))(proj1 Row));congruence).
subst q;apply in_split in I as(pre & post & ->);rewrite <-Addr in T.
destruct Run as[Del|(v & V & SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
pose proof(runtime_delete_writes s t r hp rv(proj1 Row)(proj1 M)T Del)as Writes.
destruct(runtime_mutated_member s t hp owns pre r post Gr ND D B Writes
(proj1(linked_member_delete s t hp r rv(proj1 Row)(proj2 Row)(proj1 M)T Del)))as(G & W).
exists hp,(pre++r::post).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 M)Del);exact H).
refine(conj Ptr(conj Al(conj Lim(conj G(conj eq_refl(conj W _)))))).
exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_del)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Del).
- assert(Ne:forall q,List.In q(pre++post) ->table_address r<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address r) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (r::pre++post)
(fun a=>proj2(middle_members pre post r a)) Gr)as Group.
destruct(insert_linked_row_resident s t hp owns r (pre++post) key v rv Row Group Ne Bounds (journal_region_query hp r key J) H Al Lim M T K V SetRun)
as(top & arrays & P & At & Span & Origin & Ready & Members & Keep).
exists top,(pre++replace_arrays r arrays::post).
refine(conj P(conj At(conj (proj2 Span)(conj _ (conj _ (conj _ _)))))).
+ exact(reusable_rows_by_membership t top owns _ _ (fun a=>proj1(middle_members pre post (replace_arrays r arrays)a)) Members).
+ rewrite !map_app;reflexivity.
+ intros b n a O A;exact(Keep b n a(or_introl O)A).
+ exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_set)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) SetRun).
Qed.

Import Qz4a.
Lemma journal_group_step {F}(w en fin:state 64 F)log b len extra tab count hp r key rv:
tracked_group w log b len extra ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
88<=w2n log ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n count<=journal_capacity ->
w2n(count-n2w 1)%w<w2n count ->gas_cell w(journal_slot log(count-n2w 1)%w)0=Word tab ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->heap_ptr_at en hp ->table_address r=tab ->truncate_row en hp r ->journal_key_region hp r key ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
tracked_group fin log b len extra /\forall a,contained_word b len a ->memory fin a=memory w a.
Proof.
intros(h & items & c & P & Al & Lim & N & Gr & ND & C & Covered) Lo Size Fit Lg End Count Cap Lt Tab Frame M H Addr Row J T K Run.
rewrite Count in N;injection N as <-.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(E:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact P).
unfold heap_ptr_at in E,H;rewrite H in E;injection E as <-.
assert(Ge:=group_data w en hp _ items Mem(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)Gr).
destruct(group_write en fin hp _ items tab key rv r M H Al Lim Ge ND
ltac:(intros base bytes [[-> ->]|[-> ->]];[auto|split;[exact Lg|split;[vm_compute;discriminate|exact End]]])
(C _ _ Lt Tab)Addr Row J T K Run)as(top & items' & Ptr & A & Max & G & Eq & W & Name).
split.
- exists top,items',(count-n2w 1)%w.
refine(conj Ptr(conj A(conj Max(conj _ (conj G(conj _ _)))))).
+ rewrite Name,Gl,FLOOKUP_UPDATE;reflexivity.
+ now rewrite Eq.
+ split;[|now rewrite Eq].
intros i dst I Slot;rewrite Eq;apply(C i dst ltac:(lia)).
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(B & U).
unfold gas_cell in *;rewrite(W log journal_bytes _ (or_intror(conj eq_refl eq_refl)))in Slot.
* now rewrite Mem in Slot.
* unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros a Q;rewrite(W b len a(or_introl(conj eq_refl eq_refl))Q);now rewrite Mem.
Qed.

Definition group_pass {F}(x y:state 64 F)log:=
forall b len extra,88<=w2n b ->24<=len ->(forall hp,heap_ptr_at x hp ->w2n b+len<=w2n hp) ->
tracked_group x log b len extra ->tracked_group y log b len extra /\forall a,contained_word b len a ->memory y a=memory x a.

Lemma pass_frame {F}(x y:state 64 F)log:state_frame y=state_frame x ->group_pass x y log.
Proof.
intros E b len extra _ _ _ G;split;[exact(group_frame x y log b len extra E G)|].
intros a _;exact(f_equal(fun z:state 64 F=>memory z a)E).
Qed.

Lemma pass_end {F}(x y z:state 64 F)log:state_frame z=state_frame y ->group_pass x y log ->group_pass x z log.
Proof.
intros E P b len extra L N Fit G;destruct(P b len extra L N Fit G)as(Gr & W).
split;[exact(group_frame y z log b len extra E Gr)|].
intros a A;rewrite(f_equal(@memory 64 F)E:memory z=memory y);exact(W a A).
Qed.
End Qz1833.

Module Qz1834.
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
Import Qzd70.
Import Qzd65 Qzd62.
Import Qzd66.
Import Qz14b Qze98 Qze9b Qze9a Qze97 Qze99 Qze96 Qz2c8 Qzdf2 Qz5bc ProtectedGlobal Qz17c.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz17c.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qze9f Qzf0d Qzeb3.
Theorem reserved_message_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret (owns:word 64->N->Prop):
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s(owner_record o bs tx msg)row r ->reusable_instance_ready s hp r ->
reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Cover (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & r & post & ListEq & Bind);pose proof Bind as((_ & Field) & Size & Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:has_word s(strlit "t")(table_address r))by(congruence).
pose proof(runtime_delete_writes s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M) Run Miss)as Eq.
destruct Ready as(Base & Width & Wide & Rep);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Rep (N.le_refl _) Width eq_refl Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal (@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(runtime_mutated_member s t hp owns pre r post Group Unique Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Writes Contents)as(Kept & W).
split;[|split;[exact W|intros a High;apply Writes;intros(b & len & Seg & Lo & Hi);destruct Ready as(Base & Width & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & End);lia]];rewrite <-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxR:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr") ret ltac:(cbn;auto)(proj1 M) Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t (strlit "bs") ret ltac:(cbn;auto)(proj1 M) Run);exact Bs|split;[rewrite(delete_global_read s t (strlit "ts") ret ltac:(cbn;auto)(proj1 M) Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* exact(conj Kept(conj Unique Bounds)).
Qed.

Theorem reserved_linked_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret (owns:word 64->N->Prop):
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s(owner_record o bs tx msg)row r ->reusable_instance_ready s hp r ->
linked_or_empty s r) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros Cover Group Member Slot M T Run Links.
apply(reserved_message_delete s t bs pl rows n bo arr tx log builder msg fence first o row tab ret owns Cover Group Member Slot M T Run).
intros Ok hp r Ptr Binding Ready.
pose proof Binding as((_ & Field) & _);rewrite Slot in Field;injection Field as Addr.
assert(Arg:has_word s(strlit "t")(table_address r))by(congruence).
exact(proj1(linked_member_delete s t hp r ret Ready(Links Ok hp r Ptr Binding Ready)(proj1 M)Arg Run)).
Qed.
End Qz1834.

Module Qz1835.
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
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1180 Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qz111f Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qzd60 Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Local Opaque evaluate guest_table.
Theorem mutable_delete_keeps_fresh {F}(s t:state 64 F)hp tx old fresh owns r spec ret:
reusable_instance_group s hp owns(old++fresh) ->List.NoDup(map table_address(old++fresh)) ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.In r fresh ->List.In spec tx_rows ->
represents_block_row s tx spec r ->~List.In(record_offset spec)[8;24;40;56] ->
(forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address q)) ->instance_ready s hp q) ->
owns tx 72 ->w2n tx+72<=dimword 64 ->code s=guest_table ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
forall q,List.In q(old++fresh) ->(List.In q old \/exists i,List.In i [8;24;40;56] /\gas_cell t tx i=Word(table_address q)) ->instance_ready t hp q.
Proof.
intros Group ND Bind In Spec Binding Mutable Strong Own Fit C Arg Run q Q Case.
assert(R:List.In r(old++fresh))by(apply in_or_app;now right).
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(runtime_delete_writes s t r hp ret Ready C Arg Run)as Writes.
assert(Keep:forall i,List.In i [8;24;40;56] ->gas_cell t tx i=gas_cell s tx i).
{ intros i I;unfold gas_cell;apply Writes;apply(apart_cell r tx 72).
- intros b len d size [-> ->] Reg;exact(Apart tx 72 d size Own Reg).
- destruct I as[<-|[<-|[<-|[<-|[]]]]];unfold contained_word;rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
assert(Pre:List.In q old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address q)).
{ destruct Case as[I|(i & I & Slot)];[now left|right;exists i;rewrite <-Keep by exact I;auto]. }
rewrite map_app in ND.
assert(Ne:table_address r<>table_address q).
{ intros Eq;destruct Pre as[I|(i & I & Slot)].
- apply(NoDup_app_disj (map table_address old)(map table_address fresh)ND(table_address q));[now apply in_map|rewrite <-Eq;now apply in_map].
- pose proof(NoDup_app_remove_l _ _ ND)as Fnd.
rewrite <-(bound_row_addresses s tx tx_rows fresh Bind)in Fnd.
pose proof Binding as((_ & At) & _).
assert(L:List.In i(map record_offset tx_rows))by(destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;tauto).
assert(E:record_offset spec=i).
{ apply(distinct_mapped_members (record_pointer s tx)(map record_offset tx_rows)_ _ Fnd (in_map _ _ _ Spec)L).
unfold record_pointer;now rewrite At,Slot. }
apply Mutable;now rewrite E. }
destruct(Strong q Q Pre)as(Base & Width & Wide & Live).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(table_contents_frame s t hp hp _ _ _ (table_lanes q)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Reg Cell;apply Writes;apply(apart_cell r b n a);[|exact Cell].
intros d sz p m [-> ->] Seg;exact(proj2 Group r q R Q Ne b n p m Reg Seg).
Qed.
End Qz1835.

Module Qz1836.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1 Qz114b Qz114a Qze9f Qze9a Qze97 Qz107e Qz114d Qz111f Qz118d Qz10e1 Qzc06 Qz159 Qz670 Qzc08 Qzc09 Qz18 Qz5 Qz3 Qze1 Qz81 ProtectedGlobal Qz17c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Example delete_catalog_keys_checked:
forallb delete_keeps [strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem deleted_member_keeps_directory {F}(s t:state 64 F)hp dir segments records zones r index bs tx members ceiling ret:
mapped s ->catalog_directory s hp dir segments records zones ->
catalog_reads_before s hp dir segments records zones ceiling ->
catalog_separates_table segments records zones r ->List.In r members ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
instance_ready s hp index ->apart_from(builder_protected_segments bs tx members)index ->
reusable_instance_ready s hp r ->has_word s(strlit "t")(table_address r) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
catalog_directory t hp dir segments records zones /\instance_ready t hp index /\
FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address index)) /\
catalog_reads_before t hp dir segments records zones ceiling.
Proof.
intros M Dir Reads Sep Member Name Ready Protect Live Arg Run.
pose proof(runtime_delete_writes s t r hp ret Live(proj1 M)Arg Run)as Writes.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,List.In k [strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof delete_catalog_keys_checked as K;rewrite forallb_forall in K;specialize(K k I).
apply Bool.andb_true_iff in K as(Closed & Body);exact(run_keeps_key _ _ Closed (_,s)(proj1 M)Body _ _ Run). }
pose proof Dir as(P & N & Floor & Bounds & Table & Cat).
assert(Ptr:heap_ptr_at t hp).
{ unfold heap_ptr_at;rewrite(delete_global_read s t (strlit "heap_ptr") ret ltac:(cbn;auto)(proj1 M)Run);exact P. }
assert(Keep:forall p n,directory_read_piece s hp dir segments records zones p n ->forall a,contained_word p n a ->memory t a=memory s a).
{ intros p n Piece a [Lo Hi];apply Writes;intros(b & len & Seg & L & U).
destruct(Sep b len Seg)as(Cov & Ra & Za).
pose proof(catalog_pieces_apart s hp dir segments records zones b len Cat Cov Ra Za p n Piece);unfold segment_apart in *;lia. }
assert(Ix:instance_ready t hp index).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes index)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros p n a Piece [Lo Hi];apply Writes;intros(b & len & Seg & Lw & Up).
assert(B:builder_protected_segments bs tx members b len)by(right;right;exists r;auto).
pose proof(Protect b len p n B Piece);unfold segment_apart in *;lia. }
assert(K:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))by(apply Keys;right;now left).
split.
- exact(catalog_directory_piece_frame s t hp hp dir segments segments records zones Dir M Dom Byte Ptr(N.le_refl _)(or_introl eq_refl)(Keys _(or_introl eq_refl))Keep).
- split;[exact Ix|split;[now rewrite K|]].
exact(catalog_reads_before_frame s t hp hp dir segments segments records zones ceiling index Dir Reads Keep Name K Ready Ix).
Qed.
End Qz1836.

Module Qz1837.
Import Qz1825 Qz1824 Qz1823 Qz44f.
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
Import Qz4a Qz5 Qz3 Qz1 Qz18 Qz159 Qz6aa Qz6a5 Qzd4 Qzc0c Qzc08 Qz8c5 Qzc06 Qz670 Qzd5e Qzd5d Qzd60 Qzd65 Qzd62 Qz14b Qze98 Qze9b Qze9a Qze97 Qze96 Qzdf2 Qz8b7 Qz1432 Qz1834 Qz1835 Qz1836 Qzeb3 Qz107e Qz10e4 Qz181a Qz1765 Qzed2 Qz2b5 Qzebc Qz182c Qz129f Qz140e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_tx_delete {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
(exists h row,heap_ptr_at s h /\table_address row=tab /\truncate_row s h row) ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M ((Tables & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) & (Warm0 & Fields) & Old) Spec Mut Slot (hq & row & Hq & Erow & Trunc) Arg Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r).
{ intros _ hp r _ ((_ & At) & _) Ready;rewrite Slot in At.
assert(r=row)by(apply(reusable_address_unique s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).

destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(OS:os=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(bound_reusable_rows_unique s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(row_binding_member s tx _ _ spec T Spec)as(pre & r & post & Eq & Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_ & At) & _);rewrite Slot in At;injection At as Addr.
assert(ArgR:has_word s(strlit "t")(table_address r))by(congruence).
destruct(deleted_member_keeps_directory s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence) ret M Dir Reads (Sep r I) I Name Ready Apart Live ArgR Run)
as(DirT & IxT & NameT & ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(linked_member_delete s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M)Run Miss)as E.
destruct Live as(L & W & Wide & Content);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal (@memory 64 F)E:memory t=memory s). }
assert(GroupT:reusable_instance_group t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(runtime_mutated_member s t hp reg (old++pre) r post Group Unique Dom Byte (runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run)New)). }

pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(represents_list_kept s t bs _ old 80 Dom ltac:(lia) block_offsets);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(represents_list_kept s t tx _ fresh 72 Dom ltac:(lia) tx_offsets);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold heap_ptr_at in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_ & Protect & _).
assert(RstV:instance_ready t hp st).
{ destruct Rst as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run).
intros(c & k & Hit & Cont).
pose proof(Protect c k b len (or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold segment_apart,contained_word in *;lia. }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_del)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Storage:storage_index_protected t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' hp ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).

assert(Eo:old'=old).
{ refine(eq_sym(reusable_rows_unique t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(reusable_rows_unique t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }

split.
- split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+ exact(mutable_delete_keeps_fresh s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong (or_intror(conj eq_refl eq_refl)) Fit (proj1 M)ArgR Run).
+ exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
- split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Lemma journal_mutable_spec off:List.In off [16;32;48;64] ->
exists spec,List.In spec tx_rows /\~List.In(record_offset spec)[8;24;40;56] /\record_offset spec=off.
Proof.
intros [<-|[<-|[<-|[<-|[]]]]].
- exists(Build_record_table 16 20 24 32).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 32 20 24 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 48 32 32 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
- exists(Build_record_table 64 52 56 8).
split;[unfold tx_rows;cbn;auto 10|split;[cbn;intuition discriminate|reflexivity]].
Qed.
End Qz1837.

Module Qz1838.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzc08 Qz670 Qz159 Qzd4 Qz18 Qz1 Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz10bf Qz1ba Qze9a.
Import SourceSemantics.
Import Qz5 Qz18 Qzd4 Qz159.
Local Opaque evaluate guest_table.

Import Qzf0d Qzed2 Qzd60 Qzebc Qz1837 Qz11fb Qz54.
(* The packet's runtime reservation already separates the transaction targets.
   Only storage rows selected by an actual undo may need a separate frame. *)
Lemma undo_region {F}(en fin:state 64 F)bs tx msg fence first owns b len tab key rv hp r:
runtime_tables_owning en bs tx msg fence first owns ->owns b len ->
mapped en ->heap_ptr_at en hp ->table_address r=tab ->truncate_row en hp r ->
((exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) \/
(forall c k,instance_segments r c k ->segment_apart b len c k)) ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
forall a,contained_word b len a ->memory fin a=memory en a.
Proof.
intros(h & old & fresh & warm & H & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _ & Bounds)
O M P Addr (Ready & _) Hit T K Run a A.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
assert(Clear:forall c k,instance_segments r c k ->segment_apart b len c k).
{ destruct Hit as[(off & Ioff & Slot)|Cl];[|exact Cl].
destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq);subst off.
destruct(row_binding_member en tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Gr item I)as(R & Apart).
assert(item=r)by(apply(reusable_address_unique en hp hp item r R Ready);congruence).
subst item;intros c k Seg;exact(Apart b len c k O Seg). }
rewrite <-Addr in T.
destruct Run as[Del|(v & V & SetRun)].
- apply(runtime_delete_writes en fin r hp rv Ready(proj1 M)T Del).
intros(c & k & HitSeg & W);pose proof(Clear c k HitSeg);unfold contained_word,segment_apart in *;lia.
- apply(separated_row_set_word en fin hp r key v rv a Ready P Lim M T K V SetRun).
destruct(Bounds b len O)as(L & N & E).
exists b,len;split;[exact L|split;[exact N|split;[exact E|split;[|exact A]]]].
apply(proj1(apart_as_segments (fun b' len'=>b'=b /\len'=len) r));[|auto].
intros b' len' c k [-> ->];exact(Clear c k).
Qed.

Import Qzdcb Qz167c.
Definition undo_clear {F}(x:state 64 F)tx log b len:=
forall e w en snap count hp r v,
state_frame e=state_frame x ->has_word e(strlit "snap")snap ->
eval(set_locals(locals e)x)restore_arg=Some(ValWord snap) ->
witer Qz1ba.journal_guard journal_body e w ->eval w Qz1ba.journal_guard=Some(ValWord v) ->v<>n2w 0 ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
gas_cell w(journal_slot log(count-n2w 1)%w)0=Word(table_address r) ->
heap_ptr_at en hp ->truncate_row en hp r ->table_bytes r=32 ->
~(exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word(table_address r)) ->
forall c k,instance_segments r c k ->segment_apart b len c k.

Definition reserved_undo_words {F}(x y:state 64 F)bs tx msg fence first log:=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
forall b len,owns b len ->undo_clear x tx log b len ->
forall a,contained_word b len a ->memory y a=memory x a.

Lemma undo_words_frame {F}(x y z:state 64 F)bs tx msg fence first log:
state_frame z=state_frame y ->reserved_undo_words x y bs tx msg fence first log ->
reserved_undo_words x z bs tx msg fence first log.
Proof.
intros Same Keep owns Rx b len O Clear a A.
rewrite(f_equal(@memory 64 F)Same:memory z=memory y);exact(Keep owns Rx b len O Clear a A).
Qed.

Lemma undo_words_same {F}(x y:state 64 F)bs tx msg fence first log:
state_frame y=state_frame x ->reserved_undo_words x y bs tx msg fence first log.
Proof. intros Same owns Rx b len O Clear a A;exact(f_equal(fun z:state 64 F=>memory z a)Same). Qed.
End Qz1838.

Module Qz1839.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd5f Qzc08 Qz670 Qz159 Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd4 Qz18 Qz1 Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qzf0d Qze97 Qzd65 Qzed2.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1787 Qz1395.
Import Qzebc.
Import Qz153e Qz1832.
Definition undo_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\journal_key_region hp r key.
Lemma undo_key_at {F}(s:state 64 F)dst key hp r:
undo_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\journal_key_region hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.
Import Qz1379.
Definition resident_tx_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\resident_read_key hp r key.
Lemma resident_tx_key_at {F}(s:state 64 F)dst key hp r:
resident_tx_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\resident_read_key hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.

Lemma resident_from_undo {F}(s:state 64 F)dst key:undo_key s dst key ->resident_tx_key s dst key.
Proof.
intros(hp & r & H & A & R & Q);exists hp,r;exact(conj H(conj A(conj R(journal_region_query hp r key Q)))).
Qed.
Theorem resident_tx_tables {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
List.In spec tx_rows ->resident_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Tin Supported D ArgD Key Val Run.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
destruct(resident_tx_key_at s dst key hp target Supported Ptr ltac:(congruence) Rt)as(Rq & J).
assert(Ne:forall q,List.In q(front++tail) ->table_address target<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address front)(map table_address tail)(table_address target) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (target::front++tail)
(fun r=>proj2(middle_members front tail target r)) Gr)as Group.
destruct(insert_linked_row_resident s t hp owns target (front++tail) key value ret Rq Group Ne Bounds J Ptr A Max M ltac:(congruence) Key Val Run)
as(top & arrays & P & Al & Span & Origin & Ready & Members & Keep).
pose proof(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members front tail (replace_arrays target arrays)r)) Members)as Final.
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,(pre++replace_arrays target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++replace_arrays target arrays::post))++warm=front++replace_arrays target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem undo_tables {F}(s t:state 64 F)bs tx msg fence first spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
List.In spec tx_rows ->undo_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M R Spec K.
exact(resident_tx_tables s t bs tx msg fence first spec dst key value ret owns Bs Tx Fence M R Spec (resident_from_undo s dst key K)).
Qed.
End Qz1839.

Module Qz183a.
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
Import Qz5 Qz3 Qz1 Qz18 Qz159 Qz6a5 Qzd4 Qzc0c Qzc08 Qz8c5 Qzd65 Qze97 Qzdf2 Qz1834 Qzeb3 Qzed2 Qzebc.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz182f Qz1839 Qz1659.
Lemma delete_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
(exists h row,heap_ptr_at s h /\table_address row=tab /\truncate_row s h row) ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->preserves_reservations s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot (hq & row & Hq & Erow & Trunc) Arg Run X Rx.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(join_reservations s bs tx msg fence first base X Rt Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r).
{ intros _ hp r _ ((_ & At) & _) Ready;rewrite Slot in At.
assert(r=row)by(apply(reusable_address_unique s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).
exact After.
Qed.

Lemma set_reservations {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->gas_cell s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->preserves_reservations s t bs tx msg fence first.
Proof.
intros M Rt Spec Slot Target T K V Run X Rx.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/X b len).
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
pose proof(join_reservations s bs tx msg fence first base X Rt Rx)as Tables.
apply(runtime_table_restriction t bs tx msg fence first owns X(fun b len P=>or_intror P)).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
exact(proj1(undo_tables s t bs tx msg fence first spec tab key value ret owns BsO TxO FenceO M Tables Spec Target Slot T K V Run)).
Qed.
End Qz183a.

Module Qz183b.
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
Import Qz181a.
Theorem lookup_keeps_runtime_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top os fs:
mapped s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n tx ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=ceiling ->memory t a=memory s a) ->
w2n tx+72<=ceiling ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
(forall r,List.In r(os++fs) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_catalog_before t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M (h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before Accounts K Dom Byte Write TxLow Bl Tr Ready0 RowWords.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(old=os).
{ apply(reusable_rows_unique s hp hp bs _ old os B Bl);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Ready0;apply in_or_app;now left]. }
assert(fresh=fs).
{ apply(reusable_rows_unique s hp hp tx _ fresh fs T Tr);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Ready0;apply in_or_app;now right]. }
subst os fs.
assert(Parts:forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Piece a [L U];pose proof(proj1 Reads b len Piece);apply Write;lia. }
assert(Ix:instance_ready t top index).
{ pose proof(proj2 Reads index Name Ready)as Cap.
destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg [L U];pose proof(Cap b len Seg);apply Write;lia. }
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
End Qz183b.

Module Qz183c.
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
Open Scope N_scope.
Import Qz4f.
Import Qz10e4.
Import Qz11bd.
Import Qz670.
Import Qz6a5.
Import Qz54.
Import Qz107e.
Import Qze97.
Import Qz159.
Import Qz1819 Qz15c5 Qz17e4 Qzed2 Qze98 Qz171c Qz17e7 Qz17e2 Qz1801 Qz1783 Qz15bc Qz10e1 Qzc0c Qz8c5 Qz6aa Qzc08 Qzd4 Qz184.

Import Qze99 Qz181a Qzf0d Qz1394 Qz181b Qz173d Qz1691 Qz8b7 Qz6f5 Qzc06 Qz4a.

Import Qz181c Qz183b Qz1784 Qz1321 Qze3 Qz18.
(* A return buffer may overlap untracked heap words. Keep just the two
   index frontiers and the locations used to interpret the table rows. *)
Theorem beacon_lookup_transfer {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top old fresh warm:
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
(forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M (Rt & Cat & P & h & st & H & Nx & Rst & Upper) Lay Hst Al Span BG TG Ac Names Dom Be Early LK.
pose proof Lay as(Hs & AlL & LimL & BsTx & TxEnd & FM & MF & FH & _ & _ & L1 & L2 & L3 & GrL & _).
assert(RL:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 GrL r I))).
split.
- apply(reserved_tables_across_layout_frame s t bs tx msg fence first hp top owns Rt Hs Hst Al Span BG TG Dom Be).
intros o f w O1 F1 W1 G1 a A.
assert(RC:forall r,List.In r((o++f)++w) ->reusable_instance_ready s hp r)by(intros r I;exact(proj1(proj1 G1 r I))).
assert(E1:old=o)by(apply(reusable_rows_unique s hp hp bs _ old o L1 O1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;left;exact I).
assert(E2:fresh=f)by(apply(reusable_rows_unique s hp hp tx _ fresh f L2 F1);intros r I;[apply RL|apply RC];apply in_or_app;left;apply in_or_app;right;exact I).
assert(E3:warm=w)by(apply(reusable_rows_unique s hp hp msg _ warm w L3 W1);intros r I;[apply RL|apply RC];apply in_or_app;right;exact I).
subst o f w;exact(LK a A).
- assert(Ready:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r)
by(intros r I;apply RL;apply in_or_app;now left).
split.
+ apply(lookup_keeps_runtime_catalog s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst
(proj1 Span) ltac:(lia) BsTx Ac (Names false) Dom Be Early TxEnd L1 L2 Ready).
intros r I b len a Seg C;apply LK;right;right;right;exists r,b,len;split;[apply in_or_app;now left|exact(conj Seg C)].
+ assert(h=hp)by(unfold heap_ptr_at in H,Hs;rewrite Hs in H;now injection H);subst h.
assert(RstV:instance_ready t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live(proj1 Span) W eq_refl Dom Be).
intros b len a Seg C;specialize(Upper b len Seg);unfold contained_word in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
destruct(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log _ msg fence first hp top old fresh warm Lay Hst Al Span BG TG Dom Be LK)
as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bv & Tv & _ & Gr & _).
assert(Rv:forall r,List.In r(old++fresh) ->reusable_instance_ready t top r)
by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))).
assert(old'=old)by(apply(reusable_rows_unique t hp' top bs _ old' old B' Bv);intros r I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(reusable_rows_unique t hp' top tx _ fresh' fresh T' Tv);intros r I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End Qz183c.

Module Qz183d.
Import Qz1825 Qz1824 Qz1823 Qz44f.
Import Qz182f.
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
Import Qz4a Qz5 Qz3 Qz1 Qz18 Qz159 Qzd4 Qzc08 Qz670 Qzd65 Qzd62 Qze98 Qze9a Qze97 Qz8b7 Qz107e Qz181a Qz1765 Qz2b5 Qz182c Qz129f Qz140e.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz156b Qz1569 Qz183c Qz1684 Qz1ba Qz1466 Qz54 Qze9f Qz170a Qz1321.
Theorem beacon_inner_delete {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame s=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->w2n msg+176<=w2n tab ->
has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t /\preserves_reservations s t bs tx msg fence first.
Proof.
intros builder G M (Inv & (Warm0 & Fields) & Old)
(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame Registered Above T Run.
destruct(Cv tab Registered)as(r & Ir & Addr).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at s hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:reusable_instance_ready s hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w s hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T,Above.
pose proof(runtime_delete_writes s t r hp ret Rs(proj1 M)T Run)as Writes.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;tauto)(proj1 M)Run);exact Hen).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;apply Writes;intros(c & k & Seg & Cin).
pose proof(reusable_table_start s hp r c k Rs Seg);unfold contained_word in Cin;lia. }
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply Writes;intros(c & k & Seg & Cin).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & _ & _ & _ & Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold segment_apart,contained_word in *;lia. }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
2:{ refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layen Ht Al (conj(N.le_refl _)Lim) _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp hp old fresh warm
M Inv Layen Ht Al (conj(N.le_refl _)Lim) _ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Early;unfold contained_word in C;lia|exact Warm0].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply Writes;intros(c & k & Seg & Cin).
pose proof(Apart b len c k (or_introl(or_introl(or_introl Rg)))Seg)as Sp;unfold segment_apart,contained_word in *;lia.
Qed.
End Qz183d.

Module Qz183e.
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
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz66f Qz5ad.
Import Qze1 Qze3 Qz158 Qz676 Qza9d Qz8cc Qz3b7.
Import Qza9e.
Import Qza9f Qzaa0 Qz8d7.
Import Qz3ba Qz3b8 Qz8d8 Qz17c Qz8d6.
Import Qz776 Qz330 Qz5d5 Qz31b Qzcd8 Qz8de Qzcd9 Qzcda Qzcdb Qzcdc Qz3ab Qzcdd Qz8dd Qz895 Qz8e9 Qz44f.
Import Qzccc Qzcdf Qzaa1 Qz6ac.
Import Qzacb Qz8ce.
Import Qzccb.
Import Qz8f3 Qzbfd.
Import Qz23 Qz450 Qzce5 Qzc03 Qzcc0 Qzce8 Qzce9.
Import SourceSemantics.
Local Opaque guestAst.
Import Qzce1 Qzce0.
Import Qzcea Qz4ff Qzc01 Qzceb Qzc05 Qzce5 Qzcec Qzcdf.
Import Qzd16 Qzce4 Qzd18 Qz8bd Qzcd0 Qzcd1 Qzce2.
Import Qz676 Qz672 Qz670 Qz189 Qz5ae Qz5a4.
Definition before_block(bs b:word 64)(n:N):=w2n b+n<=w2n bs.
Lemma before_block_segments {F}(s:state 64 F)bs tab keys nodes ord pos size stride cap:
w2n bs<=w2n tab ->insertion_table_layout s tab keys nodes ord pos size stride cap ->
separated_segments (before_block bs) tab stride keys nodes ord cap.
Proof.
intros Low ((N0 & O & H) & K & N1 & Rest) b n Bound.
unfold before_block in Bound;unfold table_outside_segment,segment_apart;repeat split;left;lia.
Qed.
End Qz183e.

Module Qz183f.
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
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Import Qzcd5 Qze99 Qze9c.
Import Qzef9.
Import Qzefd Qzefa.
Import Qzefe Qz183e.
Theorem reusable_set_earlier_segment {F}(s t:state 64 F)hp r key value ret base bytes cell:
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(table_address r) ->contained_word base bytes cell ->
memory t cell=memory s cell.
Proof.
intros Ready Heap Limit M T K V Run Low Len Below Own.
pose proof Ready as(B & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Rest).
pose proof Lay as((NF & NO & Bound) & KL & KN & _).
apply(reusable_set_segment s t hp r key value ret Ready Heap Limit M T K V Run base bytes cell Low Len ltac:(lia));[|exact Own].
exact(before_block_segments s (table_address r) (table_address r) _ _ _ pos _ _ _ (N.le_refl _) Lay base bytes Below).
Qed.
End Qz183f.

Module Qz1840.
Import Base Classical.
Import words alignment.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz81 Qz17a Qze1 Qz16f.
Open Scope N_scope.

Import combin.
Import Qz17b Qz1c7.
Local Opaque evaluate guest_table.
Lemma mem_stores_unmapped (addr:word 64) dm (Outside:~dm addr) ws:
forall dst m m',mem_stores dst ws dm m=Some m' ->m' addr=m addr.
Proof.
induction ws as[|w ws IH];intros dst m m' E;cbn[mem_stores]in E;[injection E as <-;reflexivity|].
unfold mem_store in E;destruct(classical_dec _)as[Ok|Bad]in E;[|discriminate].
rewrite(IH _ _ _ E),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[contradiction|reflexivity].
Qed.
Lemma unmapped_store_word {F}(s t:state 64 F) e e0 r addr:
~memaddrs s addr ->evaluate(Store e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[val|];try solve[injection E as <- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[exact(mem_stores_unmapped _ _ Out _ _ _ _ Put)|reflexivity].
Qed.
Lemma unmapped_store_byte {F}(s t:state 64 F) e e0 r addr:
~memaddrs s addr ->evaluate(StoreByte e e0,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros Out E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[dst]| |]|],(eval s e0)as[[[w]| |]|];try solve[injection E as <- <-;reflexivity].
unfold mem_store_byte in E;destruct(memory s(byte_align dst));destruct(classical_dec _)as[InD|]in E;injection E as <- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[subst addr;contradiction|reflexivity].
Qed.
Section Footprint.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Layout:~memaddrs start addr.
Lemma run_unmapped_cell (x:prog 64*state 64 F):
reached root start (fst x)(snd x) ->checked_writes (fst x)=true ->
forall r t,evaluate x=(r,t) ->memory t addr=memory(snd x) addr.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Reach Q r t E.
pose proof(path_code _ _ Code _ _ Reach) as Cs.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->memory v addr=memory u addr).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
assert(Outside:~memaddrs st addr)by(rewrite(reached_domain _ _ _ _ Reach);exact Layout).
clear IH.
destruct p;try solve [exact(f_equal (fun m=>m addr) (shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal (fun m=>m addr) (shared_read_memory _ _ _ _ _ _ _ E))|
exact(unmapped_store_word _ _ _ _ _ _ Outside E)|exact(unmapped_store_byte _ _ _ _ _ _ Outside E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal (fun m=>m addr) (zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact D|rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E);exact D].
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E) D);auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact D].
+ destruct(negb _) in E;[injection E as <- <-;exact D|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact D].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;destruct k;exact D.
+ destruct o as [[dst [[label [key body]]|]]|];try solve[injection E as <- <-;exact D].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact D].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E) D).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail) D).
Qed.
End Footprint.
Theorem guest_unmapped_cell {F}(s t:state 64 F)p r a:
code s=guest_table ->~memaddrs s a ->checked_writes p=true ->
evaluate(p,s)=(r,t) ->memory t a=memory s a.
Proof. intros C Out Q E;exact(run_unmapped_cell p s a C Out (p,s)(reached_root _ _) Q r t E). Qed.
End Qz1840.

Module Qz1841.
Import Qz1825 Qz1824 Qz1823 Qz44f.
Import Qz182f.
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
Import Qz4a Qz5 Qz3 Qz1 Qz18 Qz159 Qzd4 Qzc08 Qz670 Qzd65 Qzd62 Qze98 Qze97 Qz8b7 Qz107e Qz181a Qz1765 Qz2b5 Qz182c Qz129f Qz140e.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz156b Qz1569 Qz183c Qz1684 Qz1ba Qz1466 Qz54 Qz1321.
Import Qz10bf Qzf79 Qz183f Qz1840 Qz17b Qz649 Qz16.
Theorem beacon_inner_set {F}(head w s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address prior count tab key value ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame s=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
registered_storage_table prior tab ->w2n msg+176<=w2n tab ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t /\preserves_reservations s t bs tx msg fence first.
Proof.
intros builder G M (Inv & (Warm0 & Fields) & Old)
(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame Registered Above T K V Run.
destruct(Cv tab Registered)as(r & Ir & Addr).
destruct(inner_extended_sep w bs pl rows n bo arr tx log builder msg fence first L r Ext Ir hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Mem:memory s=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs s=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be s=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals s=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at s hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(runtime_lookup_layout_frame w s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Rs:reusable_instance_ready s hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w s hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T,Above.
destruct(setter_layout_globals s t hp ret M Hen Al Lim Run)as(Names & top & Ht & Alt & Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(reusable_set_earlier_segment s t hp r key value ret (n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(ordinary_cell a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(guest_unmapped_cell s t _ _ a (proj1 M) Bad (checked_fun_lookup _ _ _ _ setter_decl) Run). }
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(separated_row_set_word s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
2:{ refine(layout_reservations s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layen Ht Alt Span _ _ D B LK);apply Keys;cbn;tauto. }
split.
- refine(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Early;unfold contained_word in C;lia|exact Warm0].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply(separated_row_set_word s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb & Ln & Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len (or_introl O))Within)))).
Qed.
End Qz1841.

Module Qz1842.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz102b Qzc08 Qzd5f Qz673 Qz65a Qz653 Qzc06 Qz670 Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz4f Qz159 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1439 Qz143a Qze97 Qz1431.
Import Qz143b.
Import Qz143c Qz662.
Import Qz1830 Qzebc.
Theorem linked_ordered_insertion {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
List.NoDup(map table_address(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall x,query_words key(table_bytes dst)x ->exists b len,other_segments owns(pre++post)b len /\contained_word b len x) ->
w2n key+table_bytes dst<=dimword 64 ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row s hp dst ->
reusable_instance_group s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
truncate_row t top(replace_arrays dst arrays) /\reusable_instance_group t top owns(pre++replace_arrays dst arrays::post) /\
forall b len x,other_segments owns(pre++post)b len ->contained_word b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query Fit H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->table_address dst<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address dst) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (dst::pre++post)
(fun r=>proj2(middle_members pre post dst r)) G)as Group.
destruct(insert_linked_row_with_reusable_peers s t hp owns dst (pre++post) key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(reusable_rows_by_membership t top owns _ _ (fun r=>proj1(middle_members pre post (replace_arrays dst arrays)r)) Rows).
Qed.
End Qz1842.

Module Qz1843.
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

Import Qz143c Qzf0d Qze97 Qzd65 Qz1396 Qz1433 Qzed2 Qz10e4 Qzd62.
Import Qz1458 Qz145d Qz662 Qz673.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1787 Qz1395.
Import Qz1842 Qzeb3 Qzebc.
Definition linked_transaction_target {F}(s:state 64 F)(dst:word 64):=
forall hp row,heap_ptr_at s hp ->table_address row=dst ->
reusable_instance_ready s hp row ->linked_or_empty s row.

Theorem bound_transaction_linked_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) spec dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In spec tx_rows ->linked_transaction_target s dst ->
gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(represents_block_row s msg)message_access_rows ws ->(forall r,List.In r ws ->reusable_instance_ready s h r) ->
forall r,List.In r ws ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & _ & CatalogT & _ & Strong & _) Tin Supported D Fit Query ArgD Key Val Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(Rq:truncate_row s hp target)by(exact(conj Rt(Supported hp target Ptr ltac:(congruence) Rt))).
assert(Q:forall x,query_words key(table_bytes target)x ->exists b len,other_segments owns(front++tail)b len /\contained_word b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(linked_ordered_insertion s t hp owns front target tail key value ret M ltac:(congruence) Key Val ND Bounds Q ltac:(congruence) Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(reusable_bound_rows_agree s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q (proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a (or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,(pre++replace_arrays target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++replace_arrays target arrays::post))++warm=front++replace_arrays target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qz1843.

Module Qz1844.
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
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c Qz6ad.
Import Qz1532 Qz1190 Qzdd7 Qz8f.
Import Qzf0d Qz151f Qzd64 Qzd60 Qz6aa.

Import Qz1540 Qz6a5 Qze40 Qzd65 Qzd52 Qz184 Qz8c5.
Import pan_commonProps.
Import Qz1542.
Lemma bound_row_nth {A B:Type}(P:A->B->Prop)xs ys i x:List.Forall2 P xs ys ->List.nth_error xs i=Some x ->
exists y,List.nth_error ys i=Some y /\P x y.
Proof.
intros R;revert i;induction R as[|a b xs ys H More IH];intros [|i] At;cbn in At;try discriminate;[injection At as <-;exists b;auto|exact(IH i At)].
Qed.
End Qz1844.

Module Qz1845.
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
Import Qz662 Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz177f Qz15bc.
Import Qz1843 Qz1831 Qzebc Qz1844.
Lemma mutable_field_apart {F}(s:state 64 F)tx fs spec dst i:
List.Forall2(represents_block_row s tx)tx_rows fs ->List.NoDup(map table_address fs) ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->List.In i [8;24;40;56] ->gas_cell s tx i<>Word dst.
Proof.
intros Bind ND Member Mut Slot Off Same.
assert(Peer:exists peer,List.In peer tx_rows /\ record_offset peer=i).
{ destruct Off as[<-|[<-|[<-|[<-|[]]]]];
first [exists(Build_record_table 8 20 24 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 24 52 56 32);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 40 52 56 8);split;[cbn;tauto|reflexivity]
|exists(Build_record_table 56 20 24 8);split;[cbn;tauto|reflexivity]]. }
destruct Peer as(peer & InP & Eq).
destruct(List.In_nth_error _ _ Member)as(j & J);destruct(List.In_nth_error _ _ InP)as(k & K).
destruct(bound_row_nth _ _ _ j spec Bind J)as(u & U & (_ & Su) & _).
destruct(bound_row_nth _ _ _ k peer Bind K)as(v & V & (_ & Sv) & _).
rewrite Eq in Sv;rewrite Same in Sv;rewrite Slot in Su.
assert(j=k).
{ apply(proj1(List.NoDup_nth_error _)ND);[apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate|].
rewrite !List.nth_error_map,U,V;cbn;congruence. }
subst k;rewrite J in K;injection K as <-;apply Mut;now rewrite Eq.
Qed.
Theorem registered_transaction_linked_set (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->linked_transaction_target s dst ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\truncate_row t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply registered_runtime_catalog_apart;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(bound_transaction_linked_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M (proj1 Init) Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
assert(Rdy:truncate_row s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence) RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,query_words key(table_bytes item)x ->exists b len,other_segments extended peers b len /\contained_word b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C). }
assert(Fit:w2n key+table_bytes item<=dimword 64)by congruence.
destruct(linked_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(table_address item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(mutable_field_apart s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold gas_cell in Same|-*;rewrite (proj2 Tframe) in Same.
+ change(memory s(tx+n2w i)%w=Word(table_address item))in Same;congruence.
+ unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.
End Qz1845.

Module Qz1846.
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
Import Qzd5f Qzc08 Qzc06 Qz670 Qz159 Qz4a Qzd5e Qzd5d Qz8c5 Qzc0c Qz6a8 Qzd60 Qz6a5 Qz6aa Qzd4 Qz18 Qz1 Qz3.
Open Scope N_scope.
Import Qz114d Qz114f Qz107e Qz10e4.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz143c Qze97 Qzd65 Qzed2 Qz10e4 Qzd62 Qz1395 Qz116d.
Import Qz1787.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz2b5.
Import Qz1839 Qz1845 Qz181c Qz118d Qz153e Qz1832.
Theorem resident_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->resident_tx_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) Tin Mut Supported D Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(resident_tx_tables s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold heap_ptr_at in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len \/instance_segments st b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|[Ix|Ix]] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(resident_tx_key_at s dst key hp item Supported H ltac:(congruence) RR)as(Rdy & JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(linked_insert_preserves_directory_resident s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & Origin & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:instance_ready t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows freshNew).
{ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=old)by(apply(reusable_bound_rows_agree t hp' top bs _ _ _ B' Bot);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(reusable_bound_rows_agree t hp' top tx _ _ _ T' Bft);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
- exact(SApart b len p bytes (or_introl Prefix)Part).
- exact(SApart b len p bytes (or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold segment_apart in *;tauto. }
exists top,more,records,zones,old,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact Bot|split;[exact Bft|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i & Off & Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(mutable_field_apart s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold gas_cell in Same|-*;rewrite (proj2 Tframe) in Same.
+ change(memory s(tx+n2w i)%w=Word(table_address item))in Same;congruence.
+ unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(catalog_reads_before_frame s t hp top directory parts more records zones (w2n fence) index Dir Reads _ IndexName (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.

Theorem undo_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->undo_key s dst key ->gas_cell s tx(record_offset spec)=Word dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M R Spec Mut K.
exact(resident_runtime_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M R Spec Mut (resident_from_undo s dst key K)).
Qed.
End Qz1846.

Module Qz1847.
Import Qz1825 Qz1824 Qz1823 Qz44f.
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
Import Qz4a Qz5 Qz3 Qz1 Qz18 Qz6a5 Qzd4 Qz8c5 Qz670 Qzd5e Qzd5d Qzd65 Qzd62 Qz8b7 Qz181a Qz1765 Qz182c Qz129f Qz140e.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz1839 Qz1846.
Theorem beacon_resident_tx_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
resident_tx_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) Spec Mut Slot Target T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(resident_runtime_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key value ret owns
(fun b len O=>O) M Pair Spec Mut Target Slot T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.

Theorem beacon_tx_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
undo_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M R Spec Mut Slot K.
exact(beacon_resident_tx_set head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key value ret M R Spec Mut Slot (resident_from_undo s tab key K)).
Qed.
End Qz1847.

Module Qz1848.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz6a5 Qz159 Qz184 Qz670 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz670.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qz8f2.
Import Qzc08 Qzd60.
Import Qzebc Qzd65.

Import Qz127e.
Import Qzef0 Qzed2 Qzeed.
Import Qz6aa.
Import Qzc0c.
Import Qz129a.
Import Qz1321 Qz670.
Import Qz16fc.
Definition beacon_reads {F}(s:state 64 F)bs tx msg:=
linked_code_cache s tx(block_key_address bs) /\read_indexes s bs tx /\linked_slot s msg 152 /\linked_slot s msg 160.
Definition undo_peer {F}(s:state 64 F)tx (old warm:list table_instance) r:=
List.In r old \/List.In r warm \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r).
Definition undo_read_cell {F}(s:state 64 F)bs tx msg old fresh warm a:=
contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/
exists r b len,List.In r((old++fresh)++warm) /\undo_peer s tx old warm r /\instance_segments r b len /\contained_word b len a.

Lemma undo_index_field {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm (blk:bool) spec item:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In spec(if blk then block_rows++[account_index_table] else tx_rows) ->
(blk=false ->List.In(record_offset spec)[8;24;40;56]) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->leaf_table_slot s base(record_offset spec)(table_address item) ->
truncate_row s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
leaf_table_slot t base(record_offset spec)(table_address item) /\truncate_row t stop item.
Proof.
intros(H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) Member Safe base Off Slot R Grow Dom Byte Keep.
pose proof Group as Gr.
assert(Rep:List.Forall2(represents_block_row s base)(if blk then block_rows++[account_index_table] else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(row_binding_member s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(Icold:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;auto).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(reusable_address_unique s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold gas_cell in *;rewrite Keep;[exact Cell|]].
unfold base;destruct blk;[left|right;left];unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp stop q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len a Seg Word;apply Keep;right;right;right;exists q,b,len.
split;[exact I|split;[|auto]].
destruct blk.
+ left;rewrite ListEq;apply in_elt.
+ right;right;exists(record_offset spec);exact(conj(Safe eq_refl)(proj2 Slot)).
Qed.
Theorem undo_message_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
linked_code_cache s tx(block_key_address bs) ->read_indexes s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->
linked_code_cache t tx(block_key_address bs) /\read_indexes t bs tx.
Proof.
intros G H P Grow (hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Dom Byte Keep.
unfold heap_ptr_at in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false _ c G Cin ltac:(intros;cbn;tauto) ltac:(change(40+8<=72);lia) Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm false (Build_record_table 8 20 24 32) a G (or_introl eq_refl) ltac:(intros;cbn;tauto) ltac:(change(8+8<=72);lia) Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm true _ b G Bin ltac:(discriminate) ltac:(change(72+8<=80);lia) Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.


Lemma undo_message_slot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm off:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->List.In off [152;160] ->linked_slot s msg off ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->linked_slot t msg off.
Proof.
intros Lay Pt Grow D B Off L Keep.
pose proof Lay as(H & _ & _ & _ & _ & _ & MF & FH & _ & _ & _ & _ & W & Gr & _).
apply(linked_slot_keep s t msg off 176 hp stop L H Pt Grow D B);[destruct Off as[<-|[<-|[]]];lia|pose proof(w2n_lt hp);lia|intros a C;apply Keep;right;right;now left|].
intros r b len a S Tr Seg C.
assert(I:List.In r warm).
{ assert(Find:exists spec,List.In spec message_access_rows /\record_offset spec=off).
{ destruct Off as[<-|[<-|[]]];[exists(List.hd account_index_table message_access_rows)|exists(List.hd account_index_table(List.tl message_access_rows))];split;[left| |right;left|];reflexivity. }
destruct Find as(spec & In & E).
destruct(row_binding_member s msg _ _ spec W In)as(pre & q & post & Eq & (_ & Sq) & _).
assert(Iq:List.In q warm)by(rewrite Eq;apply in_elt).
rewrite E in Sq.
assert(r=q)by(apply(reusable_address_unique s hp hp r q(proj1 Tr)(proj1(proj1 Gr q(in_or_app _ _ _(or_intror Iq)))));congruence).
now subst r. }
apply Keep;right;right;right;exists r,b,len;split;[apply in_or_app;now right|split;[right;now left|auto]].
Qed.

Theorem beacon_reads_keep {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->beacon_reads s bs tx msg ->
(forall a,undo_read_cell s bs tx msg old fresh warm a ->memory t a=memory s a) ->beacon_reads t bs tx msg.
Proof.
intros Lay P Grow D B (Cache & Idx & Aa & Ak) K.
destruct(undo_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay(proj1 Lay)P Grow Cache Idx D B K)as(C & I).
split;[exact C|split;[exact I|split]].
- exact(undo_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 152 Lay P Grow D B (or_introl eq_refl) Aa K).
- exact(undo_message_slot s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm 160 Lay P Grow D B (or_intror(or_introl eq_refl)) Ak K).
Qed.
End Qz1848.

Module Qz1849.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzc08 Qz670 Qzd60 Qzd4 Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qze97 Qzd65.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1845.
Import Qz1848 Qz1837 Qz156b Qz1321 Qz1466 Qze99.
Import SourceSemantics.
Import Qz5 Qzd4.
Local Opaque evaluate guest_table.
Definition replay_segments {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first old fresh warm b len:=
message_table_regions bs pl rows n bo arr tx log builder fence first b len \/
exists q,List.In q((old++fresh)++warm) /\undo_peer s tx old warm q /\instance_segments q b len.

Lemma replay_target_separation {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior inners tab:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first inners ->
(forall p,registered_storage_table prior p ->exists q,List.In q inners /\table_address q=p) ->
((exists off,List.In off [16;32;48;64] /\gas_cell s tx off=Word tab) \/registered_storage_table prior tab) ->
exists r,table_address r=tab /\reusable_instance_ready s hp r /\
apart_from(replay_segments s bs pl rows n bo arr tx log builder fence first old fresh warm)r.
Proof.
intros Lay Ext Cv [(off & Ioff & Slot)|Rg].
- destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq);subst off.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & ND & _).
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & Fresh & ((_ & Sl) & _)).
rewrite Slot in Sl;injection Sl as ->.
assert(I:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
exists item;split;[reflexivity|split;[exact(proj1(proj1 Gr item I))|]].
intros b len c k[Own|(q & J & Peer & Seg)] Hit;[exact(proj2(proj1 Gr item I)b len c k Own Hit)|].
refine(proj2 Gr item q I J _ b len c k Seg Hit).
pose proof ND as Nd;rewrite map_app in Nd;apply NoDup_app_remove_r in Nd;rewrite map_app in Nd;apply NoDup_app_remove_l in Nd.
assert(Ne:List.In q(old++pre++post++warm) ->table_address item<>table_address q).
{ assert(L:(old++fresh)++warm=(old++pre)++item::(post++warm))by(rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite L,map_app in ND;cbn[map]in ND.
intros In E;apply(List.NoDup_remove_2 (map table_address (old++pre))(map table_address(post++warm))(table_address item) ND).
rewrite <-map_app,E;apply in_map;rewrite <-app_assoc;exact In. }
destruct Peer as[O|[W|(i & Off & Same)]].
+ apply Ne;apply in_or_app;now left.
+ apply Ne;repeat (apply in_or_app;right);exact W.
+ intros SameAddr;apply(mutable_field_apart s tx fresh spec(table_address item)i Tx Nd Tin Mut Slot Off);now rewrite SameAddr.
- destruct(Cv tab Rg)as(r & I & Addr).
destruct(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inners r Ext I hp old fresh warm Lay)as(R & A).
exists r;split;[exact Addr|split;[exact R|]].
intros b len c k[Own|(q & J & _ & Seg)] Hit;apply(A b len c k);[left;exact Own|exact Hit|right;exists q;auto|exact Hit].
Qed.

Lemma replay_region {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
undo_read_cell s bs tx msg old fresh warm a ->
exists b len,replay_segments s bs pl rows n bo arr tx log builder fence first old fresh warm b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a.
Proof.
intros Lay D;pose proof Lay as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
destruct D as[B|[T|[M|(q & b & len & J & Peer & Seg & C)]]].
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
exists bs,80;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U B)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
exists tx,72;destruct(Bounds _ _ O)as(L & K & U);exact(conj(or_introl O)(conj L(conj K(conj U T)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
exists fence,(w2n first-w2n fence);destruct(Bounds _ _ O)as(L & K & U).
refine(conj(or_introl O)(conj L(conj K(conj U _))));unfold contained_word in *;lia.
- pose proof(proj1(proj1 Gr q J))as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exists b,len;split;[right;exists q;auto|exact(conj Lb(conj Ln(conj Eb C)))].
Qed.
End Qz1849.

Module Qz184a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzc08 Qz670 Qz159 Qz4a Qzd4 Qz18 Qz1 Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qze97.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1848 Qz1684 Qz1466 Qz10bf Qze98 Qz1ba Qze9f Qze9a Qzf79.
Import SourceSemantics.
Import Qz5 Qz18 Qzd4 Qz4a Qz159.
Local Opaque evaluate guest_table.
Import Qz54 Qz1849.
Import Qz127e Qz129a Qz182b.
Lemma beacon_reads_frame {F}(s t:state 64 F)bs tx msg:
state_frame t=state_frame s ->beacon_reads s bs tx msg ->beacon_reads t bs tx msg.
Proof.
intros Fr(C & I & A & K).
split;[exact(linked_cache_frame s t _ _ C (f_equal(@globals 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)(f_equal(@memory 64 F)Fr))|].
exact(conj(read_indexes_state_frame s t bs tx Fr I)(conj(beacon_link_frame s t msg 152 Fr A)(beacon_link_frame s t msg 160 Fr K))).
Qed.

Theorem beacon_replay_reads {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->beacon_reads w bs tx msg ->
((exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) \/registered_storage_table prior tab) ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
beacon_reads fin bs tx msg /\(forall i,i=152 \/i=160 ->gas_cell fin msg i=gas_cell w msg i).
Proof.
intros(_ & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & Cv) Frame M Reads Tr T K Run.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:heap_ptr_at en hp)by(unfold heap_ptr_at in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold gas_cell in Tr;rewrite Mem in Tr.
destruct(replay_target_separation w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv Tr)as(r & Addr & Ready & Apart).
assert(Rs:reusable_instance_ready en hp r).
{ destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame w en hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _) Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite <-Addr in T.
assert(Keep:forall a,undo_read_cell w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite <-Mem.
destruct(replay_region w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)
as(b & len & R & Low & Sz & End & C).
destruct Run as[Del|(value & V & SetRun)].
- apply(runtime_delete_writes en fin r hp rv Rs(proj1 M)T Del).
intros(c & k & Hit & Cont);pose proof(Apart b len c k R Hit);unfold segment_apart,contained_word in *;lia.
- apply(separated_row_set_word en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(apart_as_segments _ r)Apart b len R)C)))). }
split.
- destruct Run as[Del|(value & V & SetRun)].
+ destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
assert(P:heap_ptr_at fin hp)by(unfold heap_ptr_at;rewrite(Qze9f.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(beacon_reads_keep w fin bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay P (N.le_refl _) (eq_trans D Dom)(eq_trans B Byt) Reads Keep).
+ destruct(evaluate_invariants _ _ _ _ SetRun)as(D & _ & B & _).
destruct(setter_layout_globals en fin hp rv M Hen Al Lim SetRun)as(_ & top & P & _ & Span).
exact(beacon_reads_keep w fin bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P (proj1 Span) (eq_trans D Dom)(eq_trans B Byt) Reads Keep).
- intros i J;unfold gas_cell;apply Keep;right;right;left;unfold contained_word;pose proof(w2n_lt hp);destruct J as[->| ->];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz184a.

Module Qz184b.
Import Qz1825 Qz1824 Qz1823 Qz44f.
Import Qz1833.
Import Qz1838.
Import Qz3ab Qz64c Qze9f.
Import Qz182f Qz183a Qzf0d.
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
Import Qz5 Qz18 Qz182c Qz8b7 Qz3 Qz181c Qz181f Qz1576 Qzdde.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Import Qzd4 Qz1 Qz54 Qz1684 Qz1729 Qz167f Qzdcb Qzd52 Qz1556 Qz1683 Qzd65 Qz1736 Qz1550 Qz5f3 Qz11fb Qz81 Qz1ba Qz46d.
Import Qzebc Qz153e Qz154a Qzc08 Qz159 Qz1466.
Import Qz1837 Qz183d Qz1841 Qz1847.
Import Qz4f Qzeff Qz11ab Qze9a Qze9f Qz670 Qzf0d Qz2b5.
Definition epilogue_protected {F}(x y:state 64 F):=
(forall a,w2n heap_limit<=w2n a ->memory y a=memory x a) /\
(forall k,List.In k [strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\memaddrs y=memaddrs x /\
(forall low,allocated_through low(globals x) ->allocated_through low(globals y)).

Lemma epilogue_frame {F}(s t:state 64 F):state_frame t=state_frame s ->epilogue_protected s t.
Proof.
intros Same;split.
- intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Same).
- split;[intros k _;exact(f_equal(fun z:state 64 F=>FLOOKUP(globals z)k)Same)|].
split;[exact(f_equal(@memaddrs 64 F)Same)|].
now rewrite(f_equal(@globals 64 F)Same:globals t=globals s).
Qed.
Lemma epilogue_trans {F}(s t u:state 64 F):epilogue_protected s t ->epilogue_protected t u ->epilogue_protected s u.
Proof.
intros(A & B & Dom & Mono)(C & D & Dom2 & Mono2);split;[intros a L;rewrite(C a L);exact(A a L)|].
split;[intros k K;rewrite(D k K);exact(B k K)|].
split;[now rewrite Dom2|intros low P;exact(Mono2 low(Mono low P))].
Qed.
Import Qz1848 Qz184a.
Definition replay_extension {F}(x y:state 64 F)bs tx msg:=
beacon_reads x bs tx msg ->beacon_reads y bs tx msg /\
(forall i,i=152 \/i=160 ->gas_cell y msg i=gas_cell x msg i).
Lemma replay_frame {F}(x y:state 64 F)bs tx msg:
state_frame y=state_frame x ->replay_extension x y bs tx msg.
Proof.
intros Same R;split;[exact(beacon_reads_frame x y bs tx msg Same R)|].
intros i _;unfold gas_cell;now rewrite(f_equal (@memory _ _)Same:memory y=memory x).
Qed.
Lemma replay_trans {F}(x y z:state 64 F)bs tx msg:
replay_extension x y bs tx msg ->replay_extension y z bs tx msg ->replay_extension x z bs tx msg.
Proof.
intros A B R;destruct(A R)as(Ry & K);destruct(B Ry)as(Rz & L).
split;[exact Rz|intros i I;now rewrite(L i I),(K i I)].
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@beacon_live F bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96).
Lemma beacon_state_frame (s t:state 64 F):state_frame t=state_frame s ->G s ->G t.
Proof.
intros Same (Pair & Order);split.
- eapply beacon_runtime_frame;[exact Same|exact Pair].
- exact(driver_orders_memory bs pl bo msg tx head s t (f_equal (@memory _ _) Same)Order).
Qed.


Definition undo_target (en:state 64 F) prior (tab key:word 64):Prop:=
exists hp r,heap_ptr_at en hp /\table_address r=tab /\truncate_row en hp r /\journal_key_region hp r key /\
((exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab) \/
(registered_storage_table prior tab /\table_bytes r=32 /\w2n packet+96<=w2n tab)).

Lemma selected_undo_target(w en:state 64 F) count prior tab key:
rollback_live_p w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->
pointer_floor(w2n packet+96)prior ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->
w2n(count-n2w 1)%w<w2n count ->
gas_cell w(journal_slot log(count-n2w 1)%w)0=Word tab ->
gas_cell w(journal_slot log(count-n2w 1)%w)8=Word key ->
known_journal_table w tx address prior tab key ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
undo_target en prior tab key.
Proof.
intros (n0 & L & N & _ & (hp & outer & members & Reg & _ & Id & Dir & _ & Keys & Inner) & _ & _ & OH & _)
Floor Count Lt Tab Key Known Frame.
rewrite Count in N;injection N as <-.
destruct Dir as(_ & Slot & _ & _ & H & _ & _ & _ & (Ro & _ & Rows & _) & _).
assert(Mem:memory en=memory w)by exact(f_equal (@memory _ _) Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal (@memaddrs _ _) Frame).
assert(Be:be en=be w)by exact(f_equal (@be _ _) Frame).
assert(Hp:heap_ptr_at en hp).
{ unfold heap_ptr_at;rewrite(f_equal (@globals _ _) Frame:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact H. }
assert(Region:forall r,retained_journal_keys w log(w2n count)hp r ->table_address r=tab ->journal_key_region hp r key).
{ intros r R Eq;destruct(R _ Lt ltac:(now rewrite Eq))as(k & K & Gk);rewrite Key in K;injection K as <-;exact Gk. }
destruct Known as[(off & I & _ & Sl)|[Eq|Rg]].
- destruct(OH hp count H Count off I)as(r & Sr & Tr & _ & Hist).
assert(Er:table_address r=tab)by(rewrite Sl in Sr;now injection Sr).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(truncate_row_data w en hp r Mem Dom Be Tr)|split;[exact(Region r Hist Er)|]]]].
left;exists off;split;[cbn in I|-*;tauto|unfold gas_cell;rewrite Mem;exact Sl].
- assert(Er:table_address outer=tab)by congruence.
exists hp,outer;split;[exact Hp|split;[exact Er|split;[exact(truncate_row_data w en hp outer Mem Dom Be Ro)|split;[exact(Region outer Keys Er)|]]]].
left;exists 32;split;[cbn;auto|unfold gas_cell;rewrite Mem,<-Er;exact(proj2 Slot)].
- destruct(proj2(Reg tab)Rg)as(r & Ir & Er & Width).
exists hp,r;split;[exact Hp|split;[exact Er|split;[exact(truncate_row_data w en hp r Mem Dom Be(proj1(Rows r Ir)))|split;[exact(Region r(proj2(Inner r Ir))Er)|]]]].
right;exact(conj Rg(conj Width(Floor tab Rg))).
Qed.

(* Each successful undo iteration makes exactly one table call. Its target
   is read from the last live journal slot before the counter decrement. *)
Theorem beacon_restore_step(x ep:state 64 F):
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
evaluate(Qz46d.epilogue_call,x)=(None,ep) ->(G ep /\preserves_reservations x ep bs tx msg fence first) /\epilogue_protected x ep /\replay_extension x ep bs tx msg /\reserved_undo_words x ep bs tx msg fence first log /\group_pass x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Run.
destruct(epilogue_exit x ep (proj1 M)Run)as[Fr|(e & last & sw & Fe & Snap & ArgSnap & W & Stop & Fl)].
- exact(conj(conj(beacon_state_frame x ep Fr Gx)(preserve_reservations_frame x ep bs tx msg fence first Fr))(conj(epilogue_frame x ep Fr)(conj(replay_frame x ep bs tx msg Fr)(conj(undo_words_same x ep bs tx msg fence first log Fr)(pass_frame x ep log Fr))))).
- enough(End:(G last /\preserves_reservations x last bs tx msg fence first) /\epilogue_protected x last /\replay_extension x last bs tx msg /\reserved_undo_words x last bs tx msg fence first log /\group_pass x last log).
{ destruct End as((Gt & Pres) & Prot & R & Words & Pass).
exact(conj(conj(beacon_state_frame last ep Fl Gt)(preserve_reservations_trans x last ep bs tx msg fence first Pres(preserve_reservations_frame last ep bs tx msg fence first Fl)))(conj(epilogue_trans x last ep Prot(epilogue_frame last ep Fl))
(conj(replay_trans x last ep bs tx msg R(replay_frame last ep bs tx msg Fl))(conj(undo_words_frame x last ep bs tx msg fence first log Fl Words)(pass_end x last ep log Fl Pass))))). }
pose proof(beacon_state_frame x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(state_frame e));rewrite Fe;exact M).
destruct(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x e Fe Lx)
as(prior & (rn & L & N & Cap & Dir & Hist & Rt & O & Ext & Cv) & Floor).
assert(Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last /\(G last /\preserves_reservations x last bs tx msg fence first) /\epilogue_protected x last /\replay_extension x last bs tx msg /\reserved_undo_words x last bs tx msg fence first log /\group_pass x last log)by exact(proj2 Post).
pose proof(epilogue_frame x e Fe)as Pe.
pose proof(replay_frame x e bs tx msg Fe)as Re.
pose proof(preserve_reservations_frame x e bs tx msg fence first Fe)as PeR.
pose proof(undo_words_same x e bs tx msg fence first log Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Stop Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw & (Gw & Pres) & Pw & Rw & KeepW & PassW).
pose proof(restore_head_live_p e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia) Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count & Lw & Count & CapW & (hp & outer & members & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Jl & _) & _) & Targets & _).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(byte_flow_sound journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(mapped_preserved _ _ _ _ B Mw)|].
destruct(journal_guard_live w wv Guard Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as <-.
destruct(restore_physical_table_update(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab & key & old & Tab & Key & Val0 & Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell w(journal_slot log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply beacon_state_frame;[exact FrEn|].
eapply beacon_heap_transfer;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold catalog_opcode_keys,table_global_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(selected_undo_target w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(pass_end x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW & Keep).
destruct Target as(h & rr & Hh & Addr & Row & Zone & _).
pose proof(proj1(proj1 Gx))as(h0 & os & fs & ws & P0 & _ & Lim0 & _).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw & Hw & Lhw & _).
assert(Hen:heap_ptr_at en hw).
{ unfold heap_ptr_at;rewrite(f_equal (@globals _ _) FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold heap_ptr_at in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1 & os1 & fs1 & ws1 & P1 & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(h1=h)by(unfold heap_ptr_at in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(journal_group_step w en fin log b len extra tab count h rr key rv GrW Lo Sz
ltac:(pose proof(FitB h0 P0);lia) Low ltac:(lia) Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K
ltac:(destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right];
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]))
as(GrF & Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
apply(undo_words_frame x fin u bs tx msg fence first log FrU).
intros owns Rx b len Ob Clear a A.
pose proof(preserve_reservations_count w en bs tx msg fence first count FrEn owns(Pres owns Rx))as Ren.
rewrite <-(KeepW owns Rx b len Ob Clear a A).
rewrite <-(f_equal(@memory 64 F)FrEn:memory en=memory w).
destruct Target as(h & rr & Hh & Addr & Row & Zone & Which).
refine(undo_region en fin bs tx msg fence first owns b len tab key rv h rr Ren Ob Men Hh Addr Row _ T K _ a A).
- destruct Which as[Slot|(Registered & Width & High)];[now left|].
destruct(classic(exists off,List.In off [16;32;48;64] /\gas_cell en tx off=Word tab))as[Yes|No];[now left|right].
exact(Clear e w en sw count h rr wv Fe Snap ArgSnap Wi Guard Nz Count FrEn ltac:(now rewrite Addr) Hh Row Width ltac:(now rewrite Addr)).
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
refine(replay_trans x fin u bs tx msg _ (replay_frame fin u bs tx msg FrU)).
apply(replay_trans x w fin bs tx msg Rw);intro R.
refine(beacon_replay_reads w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- destruct Target as(h & rr & Hh & Addr & Row & Zone & [Slot|(Registered & _)]).
+ now left.
+ now right.
- destruct Branch as[(At & Eval)|(At & Eval & Value)];[now left|right].
exists old;split;[unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0|exact Eval]. }
refine(epilogue_trans x fin u _ (epilogue_frame fin u FrU)).
apply(epilogue_trans x en fin).
- apply(epilogue_trans x w en Pw).
refine(epilogue_trans w (set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) en _ (epilogue_frame _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low (p & P & Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h & rr & Hh & Addr & Row & _).
pose proof(proj1(proj1 Gen))as(h0 & os & fs & ws & P0 & _ & Lim & _).
assert(h=h0)by(unfold heap_ptr_at in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite <-Addr in T.
split;[|split].
3:{ destruct Branch as[(At & Eval)|(At & Eval & Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low (p & P & Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;auto)(proj1 Men) Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(setter_keeps_frontier low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ intros a A;apply(runtime_delete_writes en fin rr h rv (proj1 Row)(proj1 Men)T Eval).
intros(c & len & Seg & C);pose proof(row_segments_below en h rr c len Row Seg);unfold contained_word in C;lia.
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
exact(reusable_set_high en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_del)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval).
+ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) en fin _ (proj1 Men) Eval). }
enough(End:G fin /\preserves_reservations en fin bs tx msg fence first).
{ split;[exact(beacon_state_frame fin u FrU(proj1 End))|].
apply(preserve_reservations_trans x w u bs tx msg fence first Pres).
apply(preserve_reservations_trans w en u bs tx msg fence first(preserve_reservations_count w en bs tx msg fence first count FrEn)).
exact(preserve_reservations_trans en fin u bs tx msg fence first(proj2 End)(preserve_reservations_frame fin u bs tx msg fence first FrU)). }
pose proof(runtime_tables_with_packet en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At & Eval)|(At & Eval & Value)].
+ destruct Target as(h & r0 & Hp & Addr & Row & _ & [(off & Ioff & Slot)|(Reg & Width & High)]).
* destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(beacon_tx_delete head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row)))) T Eval).
exact(delete_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row)))) T Eval).
* exact(beacon_inner_delete head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia) T Eval).
+ assert(V:has_word en(strlit "value")old).
{ unfold has_word;rewrite Value;change(gas_cell(dec_clock w))with(gas_cell w);now rewrite Val0. }
pose proof Target as(h & r0 & Hp & Addr & Row & Zone & [TxSlot|(Reg & Width & High)]).
* destruct TxSlot as(off & Ioff & Slot).
destruct(journal_mutable_spec off Ioff)as(spec & Tin & Mut & Eq).
split.
exact(beacon_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone))))) T K V Eval).
exact(set_reservations en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone))))) T K V Eval).
* exact(beacon_inner_set head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia) T K V Eval).
Qed.
End Restore.
End Qz184b.

Module Qz184c.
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
Import Qzd65 Qz156b Qz156a Qz1569 Qz156e Qz1386 Qze99 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz159.
Open Scope N_scope.
Local Opaque guest_table evaluate.


(* Give the updater ownership obligations for all segments of the inner
   storage tables, including their arrays after relocation. *)
Lemma own_inner_rows {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_tables_owning s bs tx msg fence first
(layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
Proof.
intros(hp & old & fresh & warm & Lay) Ext.
destruct(Ext hp old fresh warm Lay)as(G & Ne).
destruct Lay as(H & A & Hi & B & T & Fm & M & End & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
exists hp,old,fresh,warm.
refine(conj H(conj A(conj Hi(conj B(conj T(conj Fm(conj M(conj End(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
- split;[|exact(proj2 Gr)].
intros r I;split;[exact(proj1(proj1 Gr r I))|].
intros b len c k[Own|(q & Q & Seg)] Sr;[exact(proj2(proj1 Gr r I) _ _ _ _ Own Sr)|].
exact(proj2 G r q(in_or_app _ _ _(or_intror I))(in_or_app _ _ _(or_introl Q))
(fun E=>Ne q r Q I(eq_sym E)) _ _ _ _ Seg Sr).
- intros b len[Own|(r & I & Seg)];[exact(Bounds b len Own)|].
destruct(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))as(Base & _ & Str & Rep).
exact(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg).
Qed.

(* The updater may change any of its own arrays. Match by row bindings
   in the new state, without requiring the lookup layout to be unchanged. *)
Lemma restore_inner_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b len a,List.In r L ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first
(layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(h & prev & fresh0 & warm0 & Init) Ext H Pt Grow Dom Byte Keep
(hq & o2 & f2 & w2 & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _)
ht old fresh warm Lay.
pose proof(heap_fold s hp h H(proj1 Init))as Eq;subst h.
pose proof(heap_fold t stop hq Pt Hq)as Eq;subst hq.
pose proof(heap_fold t stop ht Pt(proj1 Lay))as Eq;subst ht.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
assert(RdL:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr x I))).
assert(RdO:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:old=o2)by(apply(rows_unique t bs _ stop stop old o2 Bl Bo);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:fresh=f2)by(apply(rows_unique t tx _ stop stop fresh f2 Tl To);intros x I;[apply RdL|apply RdO];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:warm=w2)by(apply(rows_unique t msg _ stop stop warm w2 Wl Wo);intros x I;[apply RdL|apply RdO];apply in_or_app;right;exact I).
subst o2 f2 w2.
pose proof(proj1(Ext hp prev fresh0 warm0 Init))as G0.
pose proof(group_sub s hp _ _ L (fun x I=>in_or_app _ _ _(or_introl I)) G0)as Sub.
pose proof(runtime_group_data_frame s t hp stop _ L Sub Grow Dom Byte Keep)as G.
assert(Cross:forall r q,List.In r L ->List.In q((old++fresh)++warm) ->apart_from(instance_segments r)q).
{ intros r q I J b len c k Sr Sq.
apply(proj2(proj1 Gr2 q J) b len c k);[right;exists r;auto|exact Sq]. }
split.
- split.
+ intros r I;apply in_app_or in I as[I|I];[exact(proj1 G r I)|exact(proj1 Gr r I)].
+ intros r q I J Ne;apply in_app_or in I as[I|I];apply in_app_or in J as[J|J].
* exact(proj2 G r q I J Ne).
* intros b len c k Sq Sr;pose proof(Cross r q I J c k b len Sr Sq);unfold segment_apart in *;lia.
* exact(Cross q r J I).
* exact(proj2 Gr r q I J Ne).
- intros r q I J E.
pose proof(Cross r q I J (table_address r) 88 (table_address q) 88
(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold segment_apart in Dis;rewrite E in Dis;lia.
Qed.
End Qz184c.

Module Qz184d.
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
Import Qz4f.
Import Qzd4 Qz5 Qzdcb Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qzebc Qz159.
Import Qz1532 Qz670 Qz1524.
Import Qz154a.
Import Qz1566.
(* A directory may carry rows not used as storage pointers. Keeping only
   32-byte rows exposes exactly the registered tables, so the frame need
   not protect unrelated entries when the warm tables are truncated. *)
Lemma storage_only {F}(s:state 64 F) tx hp log buf outer rows:
let xs:=List.filter(fun r=>bool_decide(table_bytes r=32))rows in
transaction_storage_directory s tx hp log buf outer rows ->
transaction_storage_directory s tx hp log buf outer xs /\
(forall ptr,registered_storage_table xs ptr <->registered_storage_table rows ptr).
Proof.
intros xs (Ts & Slot & Base & Al & H & Max & J & Cap & (Ro & Lo & Items & Ne) & ns & next & N1 & N2 & Own).
assert(Sub:forall r,List.In r xs ->List.In r rows)by(intros r I;exact(proj1(proj1(filter_In _ _ _)I))).
assert(Eq:forall ptr,registered_storage_table xs ptr <->registered_storage_table rows ptr).
{ intro ptr;split;intros(r & I & E & Size);exists r;split;auto.
apply filter_In;split;[exact I|apply bool_decide_spec;exact Size]. }
split;[|exact Eq].
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj Cap _)))))))).
split.
- split;[exact Ro|split;[exact Lo|split]].
+ intros r I;exact(Items r(Sub r I)).
+ intros r q I K;exact(Ne r q(Sub r I)(Sub q K)).
- exists ns,next;split;[exact N1|split;[exact N2|]].
intros i v A B C;exact(proj2(Eq v)(Own i v A B C)).
Qed.

Theorem cold_journal_frame {F}(s t:state 64 F)tx floor log buf address prior count hp stop:
full_journal_directory s tx floor log buf address prior count ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall i off,w2n i<count ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off) ->
(forall r,truncate_row s hp r ->
(gas_cell s tx 32=Word(table_address r) \/ registered_storage_table prior(table_address r)) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
full_journal_directory t tx floor log buf address prior count.
Proof.
intros(h & outer & rows & Reg & Grow & Id & Dir & Ptr & Keys & Inner) H Pt At Span Tx Dom Byte Names TxK Jc Rows.
pose proof Dir as(_ & (_ & Slot) & _ & Al & P & Lim & _ & _ & (R & _ & Items & _) & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(storage_only s tx hp log buf outer rows Dir)as(D & Eq).
set(xs:=List.filter(fun r=>bool_decide(table_bytes r=32))rows)in *.
assert(Key:forall r,retained_journal_keys s log count hp r ->retained_journal_keys t log count stop r).
{ intros r;apply(retained_keys_transport s t log count count hp stop r r(N.le_refl _)eq_refl).
- intros i o Lt [->| ->];apply Jc;lia.
- intros k (endp & A & B & C & Dk & E);exists endp;refine(conj A(conj B(conj C(conj _ E))));lia. }
exists stop,outer,xs;split;[intro p;rewrite Eq;apply Reg|split;[lia|split;[exact Id|split;[|split]]]].
- refine(transaction_storage_directory_frame s t tx hp stop log buf outer xs D Tx Pt At Span Names Dom Byte _).
intros b len a [(-> & ->)|[Seg|(r & I & Seg)]] A.
+ exact(TxK a A).
+ exact(Rows outer R(or_introl Slot)b len a Seg A).
+ apply filter_In in I as(I & Size);apply bool_decide_spec in Size.
refine(Rows r(proj1(Items r I))_ b len a Seg A).
right;apply(proj1(Reg _));exists r;auto.
- intros i Lt S Nonzero;rewrite(Jc i 0 Lt ltac:(lia))in S;rewrite(Jc i 16 Lt ltac:(lia))in Nonzero.
destruct(Ptr i Lt S Nonzero)as(p & P & RegP);exists p;split;[now rewrite(Jc i 24 Lt ltac:(lia))|exact(proj2(Eq p)RegP)].
- split;[exact(Key outer Keys)|intros r I].
apply filter_In in I as(I & _);destruct(Inner r I)as(L & K);exact(conj L(Key r K)).
Qed.
End Qz184d.

Module Qz184e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzc08 Qz670 Qzd4 Qz3.
Open Scope N_scope.
Import Qz1664.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qzed2.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz1ba Qzd52 Qzdcb.
Import Qz1684 Qzd60 Qz1837.
Import Qz184d Qz1674 Qz156b Qz1321 Qzebc Qz4a.
Import Qz1683 Qz1466 Qz1566 Qz1551 Qz1556 Qze97.
Definition floored_rows {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:=
exists prior,(
exists rn,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory x tx floor log kbuf address prior(w2n rn) /\
journal_targets x log(w2n rn)(known_journal_table x tx address prior) /\
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\owner_hist x tx log /\
inner_extended x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p)) /\pointer_floor lo prior.

(* Keep the same rows so clients can retain separation predicates
   proved for each row, even when the storage registry is existential. *)
Theorem cold_rows_preserved {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word log journal_bytes a ->memory t a=memory s a) ->
(inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
forall r,List.In r(L++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior & (rn & N & Cap & Dir & Hist & _ & OH & Ext & Cv) & Floor)
Lay New Grow After Dom Byte Keys TxK Keep Frame.
pose proof Lay as(H & _ & _ & _ & TX & FM & MF & FH & _ & _ & _ & Tx & _ & Gr & _).
pose proof New as(Pt & At & Max & _).
pose proof(w2n_lt hp)as Top.
destruct(Frame Ext)as(Et & Row).
assert(Txc:forall i,i+8<=72 ->gas_cell t tx i=gas_cell s tx i).
{ intros i I;unfold gas_cell;apply TxK;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt O;destruct(journal_slot_range log i ltac:(lia)ltac:(lia))as(P & Q).
unfold gas_cell;apply Keep.
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Member:forall off r,List.In off [16;32;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->List.In r fresh).
{ intros off r I Slot R.
destruct(journal_mutable_spec off I)as(spec & Tin & _ & Eq);subst off.
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & q & post & E & ((_ & Sl) & _)).
assert(Iq:List.In q fresh)by(rewrite E;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr q
(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))(proj1 R));congruence).
congruence. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj (ex_intro _ stop(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm New))))(conj _(conj Et Cv))))))).
- refine(cold_journal_frame s t tx floor log kbuf address prior (w2n rn) hp stop Dir H Pt At (conj Grow Max) ltac:(lia) Dom Byte _ TxK Jc _).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros r R Hit;apply(Row r);apply in_or_app.
destruct Hit as[Slot|Reg];[right;exact(Member 32 r ltac:(cbn;auto) Slot R)|left].
destruct(Cv _ Reg)as(q & I & E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(reusable_address_unique s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab & key & val & A & B & C & Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off & I & Addr & Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(owner_hist_keep_c s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+ intros off r I Slot R;apply(Row r);apply in_or_app;right;exact(Member off r ltac:(cbn in I|-*;tauto) Slot R).
+ exact Txc.
+ intros i off Lt [->| ->];apply Jc;lia.
Qed.

Theorem floored_cold_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word log journal_bytes a ->memory t a=memory s a) ->
(inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
forall r,List.In r(L++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Rows Lay New Grow After Dom Byte Keys TxK Keep Frame.
destruct(cold_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L
Rows Lay New Grow After Dom Byte Keys TxK Keep Frame)as(prior & (rn & State) & Floor).
exists prior;split;[exists rn,L;exact State|exact Floor].
Qed.
End Qz184e.

Module Qz184f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd4 Qz3 Qz1674 Qz156b Qz184e Qz184d Qz4a Qzd52 Qzdcb Qz1ba Qz1321 Qzed2 Qz670 Qzc08 Qzebc.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

(* A query can update the read indexes and the warm tables. Only the
   journal's mutable transaction tables and registered inner rows need
   their existing segments to remain byte-for-byte unchanged. *)
Definition mutable_cells {F}(s t:state 64 F)tx hp:=
forall off r,List.In off [16;32;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a.

Theorem query_rows_preserved {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L:
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old' fresh' warm' ->w2n hp<=w2n stop ->
w2n log+journal_bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,contained_word tx 72 a ->memory t a=memory s a) ->
(forall a,contained_word log journal_bytes a ->memory t a=memory s a) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L ->
mutable_cells s t tx hp ->
(forall r,List.In r L ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros(prior & (rn & N & Cap & Dir & Hist & _ & OH & Ext & Cv) & Floor)
Lay New Grow After Dom Byte Keys TxK Keep Et Mutable Row.
pose proof Lay as(H & _ & _ & _ & TX & FM & MF & FH & _ & _ & _ & Tx & _ & Gr & _).
pose proof New as(Pt & At & Max & _).
pose proof(w2n_lt hp)as Top.
assert(Txc:forall i,i+8<=72 ->gas_cell t tx i=gas_cell s tx i).
{ intros i I;unfold gas_cell;apply TxK;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Jc:forall i off,w2n i<w2n rn ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off Lt O;destruct(journal_slot_range log i ltac:(lia)ltac:(lia))as(P & Q).
unfold gas_cell;apply Keep.
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Nt:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Keys by(now left);exact N).
exists prior;split;[|exact Floor].
exists rn;refine(conj Nt(conj Cap(conj _(conj _(conj (ex_intro _ stop(ex_intro _ old'(ex_intro _ fresh'(ex_intro _ warm' New))))(conj _(conj Et Cv))))))).
- refine(cold_journal_frame s t tx floor log kbuf address prior (w2n rn) hp stop Dir H Pt At (conj Grow Max) ltac:(lia) Dom Byte _ TxK Jc _).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ intros r R [Slot|Reg];[exact(Mutable 32 r ltac:(cbn;auto) Slot R)|apply(Row r)].
destruct(Cv _ Reg)as(q & I & E).
pose proof(proj1(proj1(proj1(Ext hp old fresh warm Lay))q(in_or_app _ _ _(or_introl I))))as Ready.
assert(q=r)by exact(reusable_address_unique s hp hp q r Ready(proj1 R)E);congruence.
- intros i Lt;destruct(Hist i Lt)as(tab & key & val & A & B & C & Known).
exists tab,key,val;rewrite !Jc by lia;refine(conj A(conj B(conj C _))).
destruct Known as[(off & I & Addr & Slot)|K];[left|now right].
exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Txc by(destruct I as[<-|[<-|[<-|[]]]];lia);exact Slot.
- apply(owner_hist_keep_c s t tx log hp rn stop rn H N(N.le_refl _)OH Pt Grow Nt Dom Byte).
+ intros off r I Slot R;exact(Mutable off r ltac:(cbn in I|-*;tauto) Slot R).
+ exact Txc.
+ intros i off Lt [->| ->];apply Jc;lia.
Qed.
End Qz184f.

Module Qz1850.
Import Base.
Import words.
Import panSem.
Import Qz156b Qz1321 Qze97 Qzd65 Qzd5d Qze99 Qzc08 Qz670 Qzc06.
Open Scope N_scope.

Theorem runtime_group_row_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder fence first hp group r b len:
reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log builder fence first)group ->
List.In r group ->instance_segments r b len ->
w2n bs+80<=w2n b.
Proof.
intros Group Member Seg.
destruct(proj1 Group r Member)as((Base & _ & Stride & Ready) & Sep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Seg)as(Low & Width & End).
assert(Prefix:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(Sep (n2w 88) _ b len Prefix Seg)as Apart.
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.

Theorem extended_row_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
List.In r(L++(old++fresh)++warm) ->instance_segments r b len ->
w2n bs+80<=w2n b.
Proof.
intros Layout Ext Member Seg.
destruct(Ext hp old fresh warm Layout)as(Group & _).
eapply runtime_group_row_above_block;[exact Group|exact Member|exact Seg].
Qed.

Import Qz16b5 Qz1665 Qz159 Qz4f Qzebc Qz1522 Qz1524 Qzd4 Qz184 Qz189.

Theorem rollback_footprint_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs<=w2n log ->wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n bs<=w2n a.
Proof.
intros(hp & old & fresh & warm & Layout) Log Fp.
change(runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & Bs & Tx & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold contained_word in *;try lia.
assert(Bound:w2n bs<=w2n b);[|lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first h os fs ws L r b len Lay Ext I Seg);lia.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg);lia.
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(table_address r) /\truncate_row s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
End Qz1850.

Module Qz1851.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Import Qz4f5 Qz1777 Qz1778.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653.
Import Qz654 Qz659.
Import Qzd4 Qz184.

Import Qz679 Qz649 Qz1c.
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qz1779 Qzc09 Qzc06 Qzc08 Qz6aa Qz6a5 Qz3b8 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz177b.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

(* a union into a group member outside the block rows (an inner storage table) keeps top_state; the
   destination is replaced by its new arrays and every other member's segments are unchanged *)
Theorem inner_union_step {F}(initial s en fin t:state 64 F) hp owns bs ts arr old o1 dst o2 src rv:
mapped initial ->reached Qz1e.entry_call initial union_body en ->
state_frame en=state_frame s ->state_frame t=state_frame fin ->
has_word en(strlit "src")(table_address src) ->has_word en(strlit "dst")(table_address dst) ->
List.In src(old++o1++o2) ->table_bytes src=table_bytes dst ->instance_ready s hp dst ->
top_state s hp owns bs ts arr old(o1++dst::o2) ->
evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->
exists h a,w2n hp<=w2n h /\top_state t h owns bs ts arr old(o1++replace_arrays dst a::o2) /\
instance_ready t h(replace_arrays dst a) /\
forall b n x,other_segments owns(old++o1++o2)b n ->contained_word b n x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst)by(change(instance_ready(state_frame en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
destruct(union_keeps_gap initial en fin hp owns(merge_gap bs arr)dst rows src rv M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
assert(DomR:memaddrs t=memaddrs s).
{ change(memaddrs(state_frame t)=memaddrs(state_frame s));rewrite Ft,<-Fen;change(memaddrs fin=memaddrs en).
exact(proj1(evaluate_invariants _ _ _ _ Eu)). }
assert(ByteR:be t=be s).
{ change(be(state_frame t)=be(state_frame s));rewrite Ft,<-Fen;change(be fin=be en).
exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Eu)))). }
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(union_body,en)(eq_trans(path_code _ _ (proj1 M) _ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(union_body,en)(path_code _ _ (proj1 M) _ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(others':=o1++replace_arrays dst a::o2).
assert(InEq2:forall x,List.In x(replace_arrays dst a::rows) <->List.In x(old++others')).
{ intros x;unfold rows,others';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:heap_ptr_at t h)by(change(heap_ptr_at(state_frame t)h);rewrite Ft;exact Hf).
assert(ReadyT:instance_ready t h(replace_arrays dst a))
by(change(instance_ready(state_frame t)h(replace_arrays dst a));rewrite Ft;exact ReadyNew).
exists h,a;split;[exact(proj1 Range)|split;[|split;[exact ReadyT|exact Keep]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(shape_rows s t bs _ old old);[|exact Bind|apply same_shape_refl].
intros spec I;split;[rewrite DomR;reflexivity|].
unfold gas_cell;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(block_record_offsets spec I)]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
assert(Cell:gas_cell t ts(record_offset spec)=Word(table_address q)).
{ unfold gas_cell in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(tx_record_offsets spec I)]. }
apply List.in_app_or in Iq;destruct Iq as[Iq|[<-|Iq]].
- exists q;split;[unfold others';apply List.in_or_app;left;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]].
- exists(replace_arrays dst a);split;[unfold others';apply List.in_or_app;right;left;reflexivity|].
split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]].
- exists q;split;[unfold others';apply List.in_or_app;right;right;exact Iq|split;[split;[rewrite DomR;exact Dq|exact Cell]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;assert(Rr:instance_ready s hp r)by exact(ReadyOld r I).
destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same t h owns _ _ InEq2);exact(reusable_rows_same_frame fin t h owns _ Ft Grp2)|].
split.
{ unfold others';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.
End Qz1851.

Module Qz1852.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Import Qz4f5 Qz1777 Qz1778.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653.
Import Qz654 Qz659.
Import Qzd4.

Import Qz679 Qz649 Qz1c.
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qz1779 Qzc09 Qzc06 Qzc08 Qz6aa Qz6a5 Qz3b8 Qz81.
Import Qz177b Qz153 Qz14e Qz184 Qz658 Qz152 Qz14a Qz4d.
Open Scope N_scope.
Local Opaque guest_table guestAst.

(* what htab_item reads: below the count, the order slot names a node whose value field is P *)
Definition item_values {F}(s:state 64 F)(tab:word 64)(P:word 64->Prop):=
exists count order nodes,leaf_table_slot s tab 24 count /\leaf_table_slot s tab 48 order /\leaf_table_slot s tab 40 nodes /\
forall j,w2n j<w2n count ->exists i v,memory s(order_slot order j)=panSem.Word i /\
memory s(node_field_word nodes i(n2w 8))=panSem.Word v /\P v.

Local Abbreviation item_body := (function_body guestFn_htab_item).
Local Opaque evaluate.

Lemma loaded_word {F}(s:state 64 F) e p w v:eval s e=Some(ValWord p) ->memory s p=panSem.Word w ->
eval s(panLang.Load One e)=Some v ->v=ValWord w.
Proof.
intros A M L;cbn [eval] in L;rewrite A in L;cbn [ValWord mem_load mem_load_f is_wf_shape] in L.
destruct(classical_dec _) in L;[rewrite M in L;injection L as <-;reflexivity|discriminate L].
Qed.

Theorem item_tail_value {F} (s t:state 64 F) tab nodes ord index leaf w ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 48 ord ->
memory s(order_slot ord index)=Word leaf ->
memory s(node_field_word nodes leaf(n2w 8))=Word w ->
evaluate(item_leaf_tail,s)=(Some(panSem.Return ret),t) ->
exists key,ret=panSem.RStruct[ValWord(n2w 1);key;ValWord w].
Proof.
intros T I [ND NC] O Cell Val Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(vl & u & L & E & ->).
change(eval s(panLang.Load One item_leaf_address)=Some vl) in L.
pose proof(item_ordinal_read _ _ _ _ _ T I O Cell vl L) as ->.
destruct(returned_decl _ _ _ _ _ _ _ E) as(vs & u2 & S & E2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E2) as(vk & u3 & K & E3 & ->).
destruct(returned_decl _ _ _ _ _ _ _ E3) as(v & u4 & V & R & ->).
set(a:=set_var(strlit "keyp")vk(set_var(strlit "stride")vs(set_var(strlit "leaf")(ValWord leaf)s))) in *.
assert(Ta:has_word a(strlit "t")tab) by(do 3(apply bind_other;[discriminate|]);exact T).
assert(La:has_word a(strlit "leaf")leaf) by(do 2(apply bind_other;[discriminate|]);apply bind_same).
assert(A:eval a(Op Add[table_arg 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)])
=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ cbn [eval extra.OPT_MMAP];rewrite(header_read_at a tab 40 nodes Ta ND NC),La.
change(Some(ValWord(nodes+((leaf*n2w 32)+(n2w 8+n2w 0)))%w)=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
rewrite(proj1 WORD_ADD_0);reflexivity. }
change(eval a(panLang.Load One(Op Add[table_arg 40;Panop Mul[Var Local(strlit "leaf");Const(n2w 32)];Const(n2w 8)]))=Some v) in V.
pose proof(loaded_word a _ _ w v A Val V) as ->.
rewrite evaluate_eqn in R;cbn [evaluate_body eval extra.OPT_MMAP set_var set_locals locals] in R.
rewrite !FLOOKUP_UPDATE in R;cbn in R;destruct(_<=?_) in R;[injection R as <- _|discriminate R].
eexists;reflexivity.
Qed.

(* the item-to-member bridge: a nonzero flag from htab_item returns a value named below the count *)



Lemma item_values_frame {F}(s t:state 64 F) tab P:
memaddrs t=memaddrs s ->(forall a,memory t a=memory s a) ->item_values s tab P ->item_values t tab P.
Proof.
intros D Mem (count & order & nodes & (CD & CC) & (OD & OC) & (ND & NC) & Each).
exists count,order,nodes;unfold leaf_table_slot,gas_cell in *;rewrite D,!Mem.
split;[exact(conj CD CC)|split;[exact(conj OD OC)|split;[exact(conj ND NC)|]]].
intros j L;destruct(Each j L)as(i & v & A & B & Pv);exists i,v;rewrite !Mem;exact(conj A(conj B Pv)).
Qed.
End Qz1852.

Module Qz1853.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Import Qz4f5 Qz1777 Qz1778.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653.
Import Qz654 Qz659.
Import Qzd4.

Import Qz679 Qz649 Qz1c.
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qz1779 Qzc09 Qzc06 Qzc08 Qz6aa Qz6a5 Qz3b8 Qz81.
Import Qz177b Qz153 Qz14e Qz184 Qz658 Qz152 Qz14a Qz4d.
Open Scope N_scope.
Import Qz1852 Qz1031 Qz651 Qz318 Qz1463.
Import Qz64f Qz6e3 Qz682 Qz4ff.
Local Opaque guest_table guestAst.

(* the loop body is the htab_item declaration over the outer local; no merge helper contains it *)
Definition storage_site_mark(p:prog 64):=match p with
|DecCall k _ f(Var Local o::_)_=>bool_decide(k=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(o=strlit "outer")
|_=>false end.
Example storage_local_checks:
forallb(excluded_entry storage_site_mark merge_helper)(functions guestAst)=true /\
local_path_check(strlit "outer")merge_helper storage_loop=true /\local_path_check(strlit "bouter")merge_helper storage_loop=true /\
storage_site_mark storage_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example storage_body_iteration:storage_body=merge_iteration.
Proof. reflexivity. Qed.

Definition outer_arg:exp 64:=match after_direct_unions with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition bouter_arg:exp 64:=match dec_body after_direct_unions with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition cap_arg:exp 64:=match dec_body(dec_body after_direct_unions) with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition index_arg:exp 64:=match dec_body(dec_body(dec_body after_direct_unions)) with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Example storage_declarations:
after_direct_unions=Dec(strlit "outer")One outer_arg(Dec(strlit "bouter")One bouter_arg
(Dec(strlit "cap")One cap_arg(Dec(strlit "i")One index_arg storage_seq))) /\
outer_arg=panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]) /\
bouter_arg=panLang.Load One(Op asm.Add[Var Global(strlit "bs");panLang.Const(n2w 32)]).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma storage_body_locals {F}(s4 s:state 64 F) k:
code s4=guest_table ->reached storage_loop s4 storage_body s ->k=strlit "outer" \/k=strlit "bouter" ->
FLOOKUP(locals s)k=FLOOKUP(locals s4)k.
Proof.
intros C R K;destruct storage_local_checks as(Closed & Lo & Lb & Mark).
destruct K as[-> | ->].
- exact(checked_local_at_site storage_site_mark merge_helper _ storage_loop s4 Closed C Lo storage_body s R Mark).
- exact(checked_local_at_site storage_site_mark merge_helper _ storage_loop s4 Closed C Lb storage_body s R Mark).
Qed.

(* the loop theorem with the declared outer and bouter values: the body obligation may read both locals *)
Theorem storage_loop_located {F}(root:prog 64)(start y z:state 64 F)(P:panSem.v 64->panSem.v 64->state 64 F->Prop) ret:
code start=guest_table ->reached root start after_direct_unions y ->
(forall o b,eval y outer_arg=Some o ->eval y bouter_arg=Some b ->P o b(state_frame y) /\
forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->
FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->normal_control r ->
P o b(state_frame s) ->P o b(state_frame t)) ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->exists o b,P o b(state_frame z).
Proof.
intros C R Obl Run.
destruct storage_shapes as(_ & Sq & Sl & Se).
destruct storage_declarations as(S1 & _ & _).
rewrite S1 in R,Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R Run)as(v1 & l1 & O1 & _ & R1 & E1 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & l2 & O2 & _ & R2 & E2 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R2 E2)as(v3 & l3 & _ & _ & R3 & E3 & ->).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ R3 E3)as(v4 & l4 & _ & _ & R4 & E4 & ->).
assert(Ob:eval y bouter_arg=Some v2)by(rewrite <-O2;reflexivity).
destruct(Obl v1 v2 O1 Ob)as(Py & Body).
set(s4:=set_var(strlit "i")v4(set_var(strlit "cap")v3(set_var(strlit "bouter")v2(set_var(strlit "outer")v1 y)))) in *.
assert(C4:code s4=guest_table)by exact(path_code _ _ C _ _ R4).
assert(Lo:FLOOKUP(locals s4)(strlit "outer")=Some v1)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb:FLOOKUP(locals s4)(strlit "bouter")=Some v2)
by(cbn[s4 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Sq in R4,E4.
assert(RL:reached root start storage_loop s4)by(eapply reached_child;[exact R4|apply seq_left_run]).
assert(Inner:normal_frame storage_loop s4(P v1 v2)storage_body).
{ intros s t r Rs E N Ps.
apply(Body s t r(reached_trans _ _ _ _ _ _ RL Rs));[| |exact E|exact N|exact Ps].
- rewrite(storage_body_locals s4 s _ C4 Rs(or_introl eq_refl));exact Lo.
- rewrite(storage_body_locals s4 s _ C4 Rs(or_intror eq_refl));exact Lb. }
pose proof(normal_frame_loop storage_loop s4(P v1 v2)storage_guard storage_body Inner)as LoopFrame;rewrite <-Sl in LoopFrame.
exists v1,v2.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite fix_clock_evaluate in E4.
destruct(evaluate(storage_loop,s4))as[[out|]u]eqn:Loop.
- injection E4 as -> <-.
change(P v1 v2(state_frame u));exact(LoopFrame _ _ _ (reached_root _ _) Loop Logic.I Py).
- pose proof(LoopFrame _ _ _ (reached_root _ _) Loop Logic.I Py)as Pu.
rewrite Se in E4;rewrite evaluate_eqn in E4;cbn[evaluate_body eval]in E4;injection E4 as _ <-.
exact Pu.
Qed.

Lemma state_cell_value {F}(s:state 64 F) g base w:
FLOOKUP(globals s)g=Some(ValWord base) ->
eval s(panLang.Load One(Op asm.Add[Var Global g;panLang.Const(n2w 32)]))=Some(ValWord w) ->gas_cell s base 32=panSem.Word w.
Proof.
intros G Read;apply(read_cell_word s(Op asm.Add[Var Global g;panLang.Const(n2w 32)])(base+n2w 32)%w w);[|exact Read].
cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(base+(n2w 32+n2w 0))%w)=Some(ValWord(base+n2w 32)%w));
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

(* the storage-loop invariant for the declared locals: values stored in the bouter table and the
   values htab_item reads from the outer table are grouped tables *)
End Qz1853.

Module Qz1854.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Import Qz4f5 Qz1777 Qz1778.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653.
Import Qz654 Qz659.
Import Qzd4.

Import Qz679 Qz649 Qz1c.
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qz1779 Qzc09 Qzc06 Qzc08 Qz6aa Qz6a5 Qz3b8 Qz81.
Import Qz177b Qz153 Qz14e Qz184 Qz658 Qz152 Qz14a Qz4d.
Open Scope N_scope.
Import Qz1852 Qz1853 Qz1463 Qz1460 Qz64f Qz64e Qz81 Qz56 Qz54 Qz682 Qz658.
Local Opaque guest_table guestAst evaluate.

Example item_read_only:read_only no_reads(function_body guestFn_htab_item)=true.
Proof. vm_compute;reflexivity. Qed.

(* htab_item returns either the empty item or a hit whose value is named by item_values *)



(* the located invariant together with the grouped item value about to be merged *)



Lemma tail_cases {F}(u z:state 64 F) r:
evaluate(merge_item_tail,u)=(r,z) ->normal_control r ->
state_frame z=state_frame u \/
exists w r1 z1,eval u merge_item_guard=Some(ValWord w) /\w<>n2w 0 /\
evaluate(get_outer_entry,u)=(r1,z1) /\normal_control r1 /\state_frame z=state_frame z1.
Proof.
intros E N;unfold merge_item_tail in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(If merge_item_guard get_outer_entry Skip,u))as[r0 m]eqn:B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval u merge_item_guard)as[[[w]| | ]|]eqn:G;
try solve[injection B as <- <-;injection E as <- <-;exact(False_ind _ N)].
destruct(negb _)eqn:Z.
- apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
right;exists w.
destruct r0 as[r0|].
+ injection E as E1 E2;subst r z;exists(Some r0),m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact N|reflexivity]]]].
+ exists None,m;split;[reflexivity|split;[exact Nz|split;[exact B|split;[exact Logic.I|]]]].
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals m)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[reflexivity|exact(False_ind _ N)].
- left;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;injection B as <- <-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals u)(strlit "i"))as[[[iw]| | ]|];cbn in E;try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[reflexivity|exact(False_ind _ N)].
Qed.




Lemma one_nonzero:@n2w 64(1)<>n2w 0.
Proof. intro X;pose proof(f_equal w2n X)as Y;vm_compute in Y;discriminate Y. Qed.

(* one iteration of the merge storage loop keeps the located invariant once the lookup arm does:
   htab_item is read-only, a zero flag skips the arm, and a hit names a grouped value *)
End Qz1854.

Module Qz1855.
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
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189 Qzd4.
Import lemmas.
Import Qz1852 Qz1853 Qz1854.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* item_values of a ready table read only its header, its order slots below the count and the value
   fields of live nodes, so it survives writes that keep the table's segments *)
Lemma item_values_segment_frame {F}(s t:state 64 F)hp r P:
item_values s(table_address r)P ->reusable_instance_ready t hp r ->memaddrs t=memaddrs s ->
(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
item_values t(table_address r)P.
Proof.
intros(count & order & nodes & C & O & N & Each)(Base & W & Wide & Rep) Dom Keep.
set(a:=table_arrays_at r)in *;set(cap:=array_capacity a)in *.
pose proof(reusable_table_contents_segments t hp _ _ _ _ Rep Base Wide)as Bounds.
destruct Rep as(Min & _ & _ & _ & End & pos & next & live & slots & Lay & _ & _ & _ & Next & Live & Shape).
destruct Lay as((Head & NodeEnd & OrderEnd) & _ & _ & Pc & _ & _ & _ & _ & Nd & Count & Ord).
assert(Slot:forall off v,off<=48 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite <-V;apply(Keep(table_address r)88);[left;auto|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Slot 24 _ ltac:(lia) C)as Ct;pose proof(Slot 48 _ ltac:(lia) O)as Ot;pose proof(Slot 40 _ ltac:(lia) N)as Nt.
pose proof(proj2 Count)as Eq;rewrite(proj2 Ct)in Eq;injection Eq as ->.
pose proof(proj2 Ord)as Eq;rewrite(proj2 Ot)in Eq;injection Eq as ->.
pose proof(proj2 Nd)as Eq;rewrite(proj2 Nt)in Eq;injection Eq as ->.
exists pos,(array_order a),(array_nodes a);split;[exact Ct|split;[exact Ot|split;[exact Nt|]]].
intros j I.
destruct Shape as[(Empty & _)|(_ & root & tag & Index & _)];[rewrite Empty in I;change(w2n j<0)in I;lia|].
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & Rows);destruct(Rows j I)as(i & Select & L).
specialize(Live i L);fold a cap in End,NodeEnd,OrderEnd,Pc,Next.
destruct(Each j I)as(i0 & v & Get & Val & Pv).
assert(OrdKeep:memory t(order_slot(array_order a)j)=memory s(order_slot(array_order a)j)).
{ apply(Keep(array_order a)((cap+1)*8));[right;right;right;auto|].
unfold contained_word,order_slot;fold a;rewrite <-(n2w_w2n j)at 1 2;rewrite !word_mul_n2w,!frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite OrdKeep,Get in Select;injection Select as <-.
exists i0,v;split;[rewrite OrdKeep;exact Get|split;[|exact Pv]].
rewrite <-Val;apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold contained_word;fold a;rewrite(bounded_node_field _ _ _ cap)by(change(w2n(n2w 8:word 64))with 8 || idtac;pose proof(w2n_lt hp);lia).
change(w2n(n2w 8:word 64))with 8;lia.
Qed.

Import Qz68b Qz683 Qz5ae Qz5a4 Qz16b.
Import Qzeb3 Qzeec Qz158.
Import Qz658 Qz1458 Qz1463 Qz1460 Qz64e Qz64f Qz56 Qz54 Qz682 Qz177b.

(* a hit of htab_item also names an indexed row key of the table *)
Lemma item_result_key {F}(s t:state 64 F) tab index keys stride P ret:
has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
leaf_table_slot s tab 32 keys ->leaf_table_slot s tab 8 stride ->item_values s tab P ->
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return ret),t) ->
ret=empty_item \/exists key w,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord w] /\P w /\indexed_row_key s tab key.
Proof.
intros T I K S (count & order & nodes & C & O & N & Each) Run.
destruct(item_return_cases s t tab index count _ T I C Run)as[Empty|(Lt & Tail)];[left;exact Empty|right].
destruct(Each index Lt)as(leaf & w & Cell & Val & Pw).
destruct(item_tail_value s t tab nodes order index leaf w ret T I N O Cell Val Tail)as(k & ->).
destruct(item_tail_key s t tab keys stride order index leaf _ T I K S O Cell Tail)as(v & Ev).
injection Ev as -> _.
exists(keys+leaf*stride)%w,w;split;[reflexivity|split;[exact Pw|]].
exists index,count,keys,stride,order,leaf;auto 8.
Qed.

(* a ready table whose allocated terminals are owned has owned outer values *)
Lemma owned_outer_values {F}(s:state 64 F)hp r P:
instance_ready s hp r ->owned_terminal_table s(table_address r)(n2w(table_bytes r)*n2w 8)%w P ->
outer_values s(table_address r)P.
Proof.
intros(_ & _ & _ & Cont)(nodes & next' & N40 & N64 & Alloc).
destruct Cont as(_ & _ & _ & _ & _ & [(_ & _ & Empty)|(pos & next & RR & _)]);[left;exact Empty|right].
pose proof RR as((Lay & Head) & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _).
destruct(Head 64 next(or_intror(or_introl eq_refl)))as(_ & Nx).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as <-.
pose proof(proj2 N64)as E;rewrite Nx in E;injection E as <-.
apply(routed_terminal_values _ _ _ _ _ _ _ _ _ _ P RR).
rewrite <-word_mul_n2w;exact Alloc.
Qed.

(* the typed storage-loop invariant: Src is the fixed set of transaction inner tables named by the
   transaction outer table; every value stored in the bouter table is an insertion-ready 32-byte
   member outside Src and other than the transaction outer table *)
Definition inner_member(others:list table_instance)(v:word 64):=
exists q,List.In q others /\Qzc08.table_address q=v /\table_bytes q=32.
Definition resident_member {F}(s:state 64 F)hp(others:list table_instance)(v:word 64):=
exists q,List.In q others /\Qzc08.table_address q=v /\table_bytes q=32 /\instance_ready s hp q.
Definition typed_inv {F} owns bs ts arr(o b:panSem.v 64)(s:state 64 F):=
exists h old others(Src:word 64->Prop) bw ow,top_state s h owns bs ts arr old others /\
b=ValWord bw /\gas_cell s bs 32=panSem.Word bw /\o=ValWord ow /\gas_cell s ts 32=panSem.Word ow /\
(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>resident_member s h others v /\~Src v /\v<>ow) /\
item_values s ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty s r).
Definition typed_frame_inv {F} owns bs ts arr o b(s:state 64 F):=exists x,state_frame x=state_frame s /\typed_inv owns bs ts arr o b x.

Lemma typed_frame_closed {F} owns bs ts arr o b(s t:state 64 F):
state_frame t=state_frame s ->typed_frame_inv owns bs ts arr o b(state_frame s) ->typed_frame_inv owns bs ts arr o b(state_frame t).
Proof. intros E(x & Fx & I);exists x;split;[rewrite E;exact Fx|exact I]. Qed.

(* the typed invariant with the hit about to be merged: its key row and its grouped source *)
Definition typed_arm_inv {F} owns bs ts arr(o b:panSem.v 64)(key src:word 64)(s:state 64 F):=
exists x h old others(Src:word 64->Prop) bw ow,state_frame x=state_frame s /\top_state x h owns bs ts arr old others /\
b=ValWord bw /\gas_cell x bs 32=panSem.Word bw /\o=ValWord ow /\gas_cell x ts 32=panSem.Word ow /\
(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table x bw(n2w 20*n2w 8)%w(fun v=>resident_member x h others v /\~Src v /\v<>ow) /\
item_values x ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty x r) /\
Src src /\indexed_row_key x ow key.

Lemma ready_key_slots {F}(s:state 64 F)hp r:
reusable_instance_ready s hp r ->
exists keys stride,leaf_table_slot s(table_address r)32 keys /\leaf_table_slot s(table_address r)8 stride.
Proof.
intros(_ & _ & _ & Rep);destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & S8 & S32 & _ & _ & _);do 2 eexists;exact(conj S32 S8).
Qed.

(* the transaction outer table (ts+32) is a ready member of the group *)
Lemma tx_outer_member {F}(s:state 64 F)h owns bs ts arr old others ow:
top_state s h owns bs ts arr old others ->gas_cell s ts 32=panSem.Word ow ->
exists q,List.In q others /\table_address q=ow /\reusable_instance_ready s h q.
Proof.
intros T Cell;destruct T as(_ & _ & _ & _ & _ & _ & Tx & _ & (Items & _) & _).
destruct(Tx(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(q & In & ((_ & Slot) & _)).
exists q;split;[exact In|split].
- cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
- exact(proj1(Items q(List.in_or_app _ _ _(or_intror In)))).
Qed.

Lemma frame_memory {F}(x y:state 64 F):state_frame x=state_frame y ->memaddrs y=memaddrs x /\forall a,memory y a=memory x a.
Proof. intros E;split;[exact(eq_sym(f_equal(@memaddrs 64 F)E))|intros a;exact(eq_sym(f_equal(fun st=>memory st a)E))]. Qed.

Lemma slot_same {F}(x y:state 64 F) tab off v:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->leaf_table_slot x tab off v ->leaf_table_slot y tab off v.
Proof. intros D M[A C];split;[rewrite D;exact A|unfold gas_cell in *;rewrite M;exact C]. Qed.

Lemma row_key_same {F}(x y:state 64 F) tab key:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->indexed_row_key x tab key ->indexed_row_key y tab key.
Proof.
intros D M(i & count & keys & stride & ord & leaf & C & L & K & S & O & Cell & E).
exists i,count,keys,stride,ord,leaf;split;[exact(slot_same x y _ _ _ D M C)|split;[exact L|split;[exact(slot_same x y _ _ _ D M K)|
split;[exact(slot_same x y _ _ _ D M S)|split;[exact(slot_same x y _ _ _ D M O)|split;[rewrite M;exact Cell|exact E]]]]]].
Qed.

(* one iteration keeps the typed invariant once the lookup arm does *)
Theorem typed_iteration_to_lookup {F}(root:prog 64)(start:state 64 F) owns bs ts arr o b:
code start=guest_table ->
(forall u v r flag key src,reached root start get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v)) ->
forall s t r,reached root start storage_body s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->
evaluate(storage_body,s)=(r,t) ->normal_control r ->
typed_frame_inv owns bs ts arr o b(state_frame s) ->typed_frame_inv owns bs ts arr o b(state_frame t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(path_code _ _ C0 _ _ R)as C.
unfold merge_iteration in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:Qz81.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(merge_item_arguments s pc ls sh C Entry)as(-> & aw & idx & Ho & Lt & Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(function_body guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(merge_item_tail,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Same:state_frame u0=state_frame en)
by exact(read_only_observation(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ Qz1854.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in *.
assert(Fu:state_frame u=state_frame s)by(change(state_frame u0=state_frame s);rewrite Same;reflexivity).
assert(Ru:reached root start merge_item_tail u)
by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',state_frame z'=state_frame u ->typed_frame_inv owns bs ts arr o b(state_frame z')).
{ intros z' Fz;apply(typed_frame_closed _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(tail_cases u z r' Tail N)as[Fz|(w & r1 & z1 & G & Nz & Arm1 & N1 & Fz)];
[change(typed_frame_inv owns bs ts arr o b(state_frame z));exact(Back z Fz)|].
destruct Inv as(x0 & Fx & h & old & others & Src & bw & ow & Tx & Eb & Cb & Eo & Co & SrcP & Ov & Iv & Lnk).
assert(Ea:aw=ow)by(unfold has_word in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(frame_memory x0 en(eq_trans Fx eq_refl))as(Dm & Mm).
destruct(tx_outer_member x0 h owns bs ts arr old others ow Tx Co)as(q & _ & Aq & Rq).
destruct(ready_key_slots x0 h q Rq)as(keys & stride & K & S);rewrite Aq in K,S.
assert(Ien:item_values en ow Src)by exact(item_values_frame x0 en ow Src Dm Mm Iv).
destruct(item_result_key en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)
as[->|(key & src & -> & Psrc & Krow)].
- exfalso;apply Nz;cbn[merge_item_guard eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as <-;reflexivity.
- assert(Rg:reached root start get_outer_entry u).
{ assert(Hb:bool_decide(w=n2w 0)=false)
by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))
(branch_run _ get_outer_entry panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(typed_frame_inv owns bs ts arr o b(state_frame z));rewrite Fz.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |
exact Qz1854.one_nonzero|exact Arm1|exact N1|].
+ cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(frame_memory en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(row_key_same en x0 _ _ Dx Mx Krow)].
Qed.

(* linked-or-empty of a ready table survives writes that keep its segments *)
Lemma linked_segment_frame {F}(s t:state 64 F)hp r:
instance_ready s hp r ->linked_or_empty s r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->linked_or_empty t r.
Proof.
intros(Base & W & Wide & Cont)L Dom Byte Keep.
destruct Cont as(Min & Ak & An & Ao & End & Shape).
assert(Head:w2n(table_address r)+88<=w2n(array_nodes(table_arrays_at r))).
{ destruct Shape as[(Lay & _ & _)|(pos' & next' & ((Lay & _) & _) & _)];exact(proj1(proj1 Lay)). }
destruct L as[Empty|(pos & next & live & tag & slots & root & P & Lr)].
- left;unfold root_known_empty,gas_cell in *;rewrite <-Empty;apply(Keep(table_address r)88);[left;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
- right;exists pos,next,live,tag,slots,root;split;[exact P|].
exact(linked_row_frame s t r pos next live tag slots root Ak W Dom Byte Keep Lr).
Qed.
End Qz1855.

Module Qz1856.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Import Qz4f5 Qz1777 Qz1778.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653.
Import Qz654 Qz659.
Import Qzd4 Qz184.

Import Qz679 Qz649 Qz1c.
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qz1779 Qzc09 Qzc06 Qzc08 Qz6aa Qz6a5 Qz3b8 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz177b Qz1851 Qz1853 Qz1854 Qz1855 Qz1852.
Import Qz1463 Qz1460 Qz67b Qz67c Qz67a Qz682 Qz64e Qzef Qz145c Qz145b Qz67e.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).




Lemma get_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->Qz81.entry_call x(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]body ls rt ->
body=get_body /\exists bw key,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord bw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord key) /\
FLOOKUP ls(strlit "t")=Some(ValWord bw) /\FLOOKUP ls(strlit "key")=Some(ValWord key).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,get_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _ [_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[bw ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[key ->]end.
split;[reflexivity|exists bw,key;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Import Qz68b Qz683 Qz5ae Qz5a4 Qz16b Qz150 Qz14e Qz159 Qz189.

(* owned terminals of a ready table survive writes that keep the table's segments *)
Lemma owned_terminal_segment_frame {F}(s t:state 64 F)hp r bits P:
instance_ready s hp r ->owned_terminal_table s(table_address r)bits P ->memaddrs t=memaddrs s ->
(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
owned_terminal_table t(table_address r)bits P.
Proof.
intros(Base & W & Wide & Cont)(nodes & nx & N40 & N64 & Alloc) Dom Keep.
set(a:=table_arrays_at r)in *;set(cap:=array_capacity a)in *.
destruct Cont as(Min & Ak & An & Ao & End & Shape).
assert(Ranges:array_ranges(table_address r)(array_nodes a)(array_order a)cap /\
exists next,node_header s(table_address r)(n2w 0)next cap(table_stride r) /\w2n next<=cap+1 /\
leaf_table_slot s(table_address r)40(array_nodes a)).
{ destruct Shape as[(Lay & Hd & _)|(pos & next & ((Lay & Hd) & _) & Nx & _)].
- split;[exact(proj1 Lay)|exists(n2w 1);split;[exact Hd|split;[change(w2n(n2w 1:word 64))with 1;lia|]]].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _);exact Ns.
- split;[exact(proj1 Lay)|exists next;split;[exact Hd|split;[lia|]]].
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _);exact Ns. }
destruct Ranges as((Head & NodeEnd & OrderEnd) & next & Hd & Nx & Ns).
pose proof(proj2 N40)as E;rewrite(proj2 Ns)in E;injection E as <-.
destruct(Hd 64 next(or_intror(or_introl eq_refl)))as(_ & Next).
pose proof(proj2 N64)as E;rewrite Next in E;injection E as <-.
assert(Slot:forall off v,off+8<=88 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off[D V];split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite <-V;apply(Keep(table_address r)88);[left;auto|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(NodeKeep:forall i off,w2n i<=cap ->off<=24 ->
memory t(node_field_word(array_nodes a)i(n2w off))=memory s(node_field_word(array_nodes a)i(n2w off))).
{ intros i off Li Lo.
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
apply(Keep(array_nodes a)((cap+1)*32));[right;right;left;auto|].
unfold contained_word;rewrite(bounded_node_field _ _ _ cap);[|pose proof(w2n_lt hp);lia|exact Li|rewrite Off;lia].
rewrite Off;lia. }
exists(array_nodes a),next;split;[exact(Slot 40 _ ltac:(lia) N40)|split;[exact(Slot 64 _ ltac:(lia) N64)|]].
intros i v Li L24 L8;apply(Alloc i v Li);unfold node_link in *;
[rewrite <-NodeKeep by lia;exact L24|rewrite <-NodeKeep by lia;exact L8].
Qed.

Lemma ready_member_kept {F}(s t:state 64 F)hp h q:
instance_ready s hp q ->w2n hp<=w2n h ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,instance_segments q b n ->contained_word b n a ->memory t a=memory s a) ->instance_ready t h q.
Proof.
intros(Base & W & Wide & Cont)Grow Dom Byte Keep;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp h _ _ _(table_lanes q)_ Cont Grow W eq_refl Dom Byte Keep).
Qed.

(* the block storage outer table (bs+32) is a ready block row *)
Lemma bouter_row {F}(s:state 64 F)h owns bs ts arr old others bw:
top_state s h owns bs ts arr old others ->gas_cell s bs 32=panSem.Word bw ->
exists rb,List.In rb old /\table_address rb=bw /\table_bytes rb=20 /\instance_ready s h rb.
Proof.
intros T Cell;destruct T as(_ & _ & _ & _ & _ & Bind & _ & ReadyOld & _).
destruct(row_binding_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre & rb & post & -> & ((_ & Slot) & Bytes & _)).
assert(In:List.In rb(pre++rb::post))by(apply List.in_or_app;right;left;reflexivity).
exists rb;split;[exact In|split;[|split;[exact Bytes|exact(ReadyOld rb In)]]].
cbn[record_offset]in Slot;rewrite Cell in Slot;injection Slot as ->;reflexivity.
Qed.

Lemma union_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->Qz81.entry_call x(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]body ls rt ->
body=union_body /\exists dw sw,FLOOKUP(locals x)(strlit "binner")=Some(ValWord dw) /\eval x(RField 2(Var Local(strlit "s")))=Some(ValWord sw) /\
FLOOKUP ls(strlit "dst")=Some(ValWord dw) /\FLOOKUP ls(strlit "src")=Some(ValWord sw).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "binner")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 2(Var Local(strlit "s"))))as[k|]eqn:K in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,union_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _ [_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[dw ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[sw ->]end.
split;[reflexivity|exists dw,sw;split;[exact A|split;[exact K|split;reflexivity]]].
Qed.

Lemma outer_values_same_frame {F}(x y:state 64 F) tab P:
state_frame x=state_frame y ->outer_values x tab P ->outer_values y tab P.
Proof. intros E O;change(outer_values(state_frame y)tab P);rewrite <-E;exact O. Qed.

Lemma owned_mono {F}(s:state 64 F) tab bits(P Q:word 64->Prop):
(forall v,P v ->Q v) ->owned_terminal_table s tab bits P ->owned_terminal_table s tab bits Q.
Proof. intros PQ(nodes & next & N & X & A);exists nodes,next;split;[exact N|split;[exact X|intros i v L a b;exact(PQ v(A i v L a b))]]. Qed.

Lemma member_replace(o1 o2:list table_instance) q a q':
List.In q'(o1++q::o2) ->
(q'=q /\List.In(replace_arrays q a)(o1++replace_arrays q a::o2)) \/(q'<>q /\List.In q'(o1++o2) /\List.In q'(o1++replace_arrays q a::o2)).
Proof.
intros I;destruct(classic(q'=q))as[->|Ne];[left;split;[reflexivity|apply List.in_or_app;right;left;reflexivity]|right].
apply List.in_app_or in I;destruct I as[I|[E|I]].
- split;[exact Ne|split;apply List.in_or_app;left;exact I].
- exfalso;exact(Ne(eq_sym E)).
- split;[exact Ne|split;apply List.in_or_app;right;[exact I|right;exact I]].
Qed.

Lemma flookup_set_same {F}(x:state 64 F) k v:FLOOKUP(locals(set_var k v x))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma flookup_set_other {F}(x:state 64 F) k j v:k<>j ->FLOOKUP(locals(set_var k v x))j=FLOOKUP(locals x)j.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. Qed.

Lemma owned_cell_kept {F}(s t:state 64 F)hp owns bs ts arr old others rows base len off:
top_state s hp owns bs ts arr old others ->owns base len ->off+8<=len ->
(forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x) ->
gas_cell t base off=gas_cell s base off.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) O Small Keep.
destruct(Bounds base len O)as(Lo & _ & Up).
unfold gas_cell;apply(Keep base len);[left;exact O|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt(n2w 0:word 64));pose proof(w2n_lt hp);lia);pose proof(w2n_lt hp);lia.
Qed.

(* the lookup arm of one storage iteration: a hit unions the item's source into the grouped inner
   table named by the bouter table; the miss branch is left as an explicit obligation *)
Import Qz11bd.
Definition miss_obligation {F}(initial:state 64 F) owns bs ts arr o b:=
forall u2 v2 r2 flag key src,reached Qz1e.entry_call initial select_and_union u2 ->
FLOOKUP(locals u2)(strlit "bouter")=Some b ->
FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->
eval u2 select_inner=Some(ValWord(n2w 1)) ->
evaluate(select_and_union,u2)=(r2,v2) ->normal_control r2 ->
typed_arm_inv owns bs ts arr o b key src(state_frame u2) ->typed_frame_inv owns bs ts arr o b(state_frame v2) /\owns_kept owns(state_frame u2)(state_frame v2).

Theorem lookup_arm_words {F}(initial:state 64 F) owns bs ts arr o b:
mapped initial ->miss_obligation initial owns bs ts arr o b ->
forall u v r flag key src,reached Qz1e.entry_call initial get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v) /\owns_kept owns(state_frame u)(state_frame v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
pose proof(path_code _ _ (proj1 M) _ _ R)as C.
pose proof R as R0;unfold get_outer_entry in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:Qz81.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(get_arguments u pc ls sh C Entry)as(-> & bw' & key' & Lbw & Ek & Lt & Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in *.
destruct(evaluate(get_body,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ get_inner_cont u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(shaped_pair m S1)as(f & val & ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in *.
destruct(evaluate(get_inner_cont,u1))as[r1 z]eqn:Cont;injection E as <- <-.
assert(Ru1:reached Qz1e.entry_call initial get_inner_cont u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:state_frame g0=state_frame eg)by exact(get_return_frame eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached Qz1e.entry_call initial select_and_union u2)
by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))select_and_union u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold get_inner_cont in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm
(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))
(Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with select_and_union in Cont.
destruct(evaluate(select_and_union,u2))as[r2 z2]eqn:Body;injection Cont as <- <-.
change(typed_frame_inv owns bs ts arr o b(state_frame z2) /\owns_kept owns(state_frame u)(state_frame z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite flookup_set_other by congruence;rewrite flookup_set_other by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite flookup_set_other by discriminate;apply flookup_set_same. }
assert(G:eval u2 select_inner=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold select_inner;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{ (* miss *)
assert(Back:state_frame u=state_frame u2)by(change(state_frame u=state_frame g0);rewrite Fg;reflexivity).
rewrite Back;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N|].
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(state_frame u=state_frame g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold select_and_union in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If select_inner fresh_publication existing_inner,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold existing_inner in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1 <? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite flookup_set_same;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as <- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached Qz1e.entry_call initial inner_union_call u3)
by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=guest_table)by exact(path_code _ _ (proj1 M) _ _ Ru3).
unfold inner_union_call in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:Qz81.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(union_arguments u3 pc2 ls2 sh2 C3 Entry2)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in *.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(typed_frame_inv owns bs ts arr o b(state_frame fin) /\owns_kept owns(state_frame u)(state_frame fin)).
assert(Ren:reached Qz1e.entry_call initial union_body en2)
by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:state_frame u3=state_frame u)by(change(state_frame g0=state_frame u);rewrite Fg;reflexivity).
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx0:state_frame en2=state_frame x0)by(rewrite Fx;change(state_frame u3=state_frame u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>ow)in Own.
destruct(bouter_row x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
assert(Ov:outer_values x0 bw P).
{ pose proof(owned_outer_values x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:outer_values eg bw P)by(apply(outer_values_same_frame x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(lookup_return_value eg g0 _ Run)as[E0|(st & vl & _ & _ & E1)].
- injection E0 as -> _;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as -> _;reflexivity. }
subst f.
destruct(outer_hit_owned eg g0 bw key' val P C Lt Lk Oven Run)as((q & Iq & Aq & Bq & Rq) & NSrc & Nw).
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
destruct(List.in_split q others Iq)as(o1 & o2 & Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite <-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite flookup_set_same in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite flookup_set_other by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:has_word en2(strlit "src")(table_address qs))by(unfold has_word;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:has_word en2(strlit "dst")(table_address q))by(unfold has_word;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
destruct(inner_union_step initial x0 en2 fin fin h owns bs ts arr old o1 q o2 qs rv M Ren Fx0 eq_refl HS HD Peer
ltac:(rewrite Bqs,Bq;reflexivity) Rq T Run2)as(h' & a & Grow & T2 & Ready2 & Keep).
assert(Dom:memaddrs fin=memaddrs x0).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run2));exact(f_equal(@memaddrs 64 F)Fx0). }
assert(Byte:be fin=be x0).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run2))));exact(f_equal(@be 64 F)Fx0). }
pose proof T as T';destruct T' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OB & OT).
split.
2:{ intros base len addr O Cw;change(memory fin addr=memory u addr).
rewrite(Keep base len addr(or_introl O)Cw);exact(f_equal(fun x=>memory x addr)Fx). }
exists fin;split;[reflexivity|].
exists h',old,(o1++replace_arrays q a::o2),Src,bw,ow;split;[exact T2|split;[exact Eb|split]].
{ rewrite(owned_cell_kept x0 fin h owns bs ts arr old _ _ bs 80 32 T OB ltac:(lia) Keep);exact Cb. }
split;[exact Eo|split].
{ rewrite(owned_cell_kept x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia) Keep);exact Co. }
split.
{ intros w Sw;destruct(SrcP w Sw)as((q' & Iq' & A' & B') & Ne);split;[|exact Ne].
rewrite Eoth in Iq';destruct(member_replace o1 o2 q a q' Iq')as[(-> & I2)|(_ & _ & I2)].
- exists(replace_arrays q a);exact(conj I2(conj A' B')).
- exists q';exact(conj I2(conj A' B')). }
split.
{ apply(owned_mono fin bw _ P);[|rewrite <-Arb;apply(owned_terminal_segment_frame x0 fin h rb _ P Rrb);
[rewrite Arb;exact Own|exact Dom|intros b' n x Seg Cw;apply(Keep b' n x);[right;exists rb;split;[apply List.in_or_app;left;exact Irb|exact Seg]|exact Cw]]].
intros w((q' & Iq' & A' & B' & R') & NS & NO);split;[|split;[exact NS|exact NO]].
rewrite Eoth in Iq';destruct(member_replace o1 o2 q a q' Iq')as[(-> & I2)|(_ & I1 & I2)].
- exists(replace_arrays q a);exact(conj I2(conj A'(conj B' Ready2))).
- exists q';split;[exact I2|split;[exact A'|split;[exact B'|]]].
apply(ready_member_kept x0 fin h h' q' R'(proj1(conj Grow I))Dom Byte).
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists q';split;[apply List.in_or_app;right;exact I1|exact Seg]|exact Cw]. }
pose proof T as T'';destruct T'' as(_ & _ & _ & _ & _ & _ & _ & ReadyOld & _).
split;[|intros r' Ir Ar;apply(linked_segment_frame x0 fin h r'(ReadyOld r' Ir)(Lnk r' Ir Ar)Dom Byte);
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists r';split;[apply List.in_or_app;left;exact Ir|exact Seg]|exact Cw]].
destruct(tx_outer_member fin h' owns bs ts arr old _ ow T2
ltac:(rewrite(owned_cell_kept x0 fin h owns bs ts arr old _ _ ts 72 32 T OT ltac:(lia) Keep);exact Co))as(qt & Iqt & Aqt & Rqt).
rewrite <-Aqt;apply(item_values_segment_frame x0 fin h' qt Src);[rewrite Aqt;exact Iv|exact Rqt|exact Dom|].
intros b' n x Seg Cw;apply(Keep b' n x);[right;exists qt;split;[|exact Seg]|exact Cw].
apply List.in_or_app;right;apply List.in_app_or in Iqt;apply List.in_or_app.
destruct Iqt as[I|[E'|I]];[left;exact I|exfalso;apply Nw;rewrite <-Aq,<-Aqt,<-E';reflexivity|right;exact I].
Qed.


Theorem lookup_arm {F}(initial:state 64 F) owns bs ts arr o b:
mapped initial ->miss_obligation initial owns bs ts arr o b ->
forall u v r flag key src,reached Qz1e.entry_call initial get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v).
Proof.
intros M Miss u v r flag key src R Lo Lb Ls Nf E N Arm.
exact(proj1(lookup_arm_words initial owns bs ts arr o b M Miss u v r flag key src R Lo Lb Ls Nf E N Arm)).
Qed.
End Qz1856.

Module Qz1857.
Import Qz675 Qzd60 Qz662 Qzd4 Qz16b Qz8b8.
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
Import Qzdf2 Qzd5f Qzed2 Qzd66 Qzc08 Qz670 Qze97 Qzc0c Qzd65 Qzc06 Qz5a4 Qz189 Qz5ae.
Local Opaque guest_table guestAst evaluate.
(* Memory on all segments of a given table instance is unchanged. *)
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
(* The warm table at msg+152 or msg+160 of an owning message group, identified with a reusable instance r. *)
Definition warm_member {F}(s:state 64 F)(msg:word 64)(r:table_instance):=exists off,(off=152 \/off=160) /\gas_cell s msg off=Word(table_address r).
(* A group-member setter on a table other than r keeps r's segments. *)



(* Tracking the delegated aa row across steps by its header read. *)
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
(* A non-warm group setter keeps the segments of a tracked warm row. *)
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
End Qz1857.

Module Qz1858.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Import Qz4f5 Qz1777 Qz1778.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653.
Import Qz654 Qz659.
Import Qzd4 Qz184.

Import Qz679 Qz649 Qz1c.
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qz1779 Qzc09 Qzc06 Qzc08 Qz6aa Qz6a5 Qz3b8 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz177b Qz1851 Qz1853 Qz1854 Qz1855 Qz1852.
Import Qz1463 Qz1460 Qz67b Qz67c Qz67a Qz682 Qz64e Qzef Qz145c Qz145b Qz67e.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qz1856 Qz145f Qz6a1 Qz679 Qz17c Qz145a.
Import Permutation.

Example new_keeps_records:
keeps_key(strlit "ts")ts_keepers(function_body guestFn_htab_new)=true /\
keeps_key(strlit "bs")after_init_name(function_body guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma top_heap_base {F}(s:state 64 F)hp owns bs ts arr old others:
top_state s hp owns bs ts arr old others ->sourceBase<=w2n hp.
Proof.
intros T;pose proof T as(_ & _ & _ & _ & _ & Bind & _ & ReadyOld & _).
destruct(row_binding_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(pre & rb & post & -> & _).
destruct(ReadyOld rb ltac:(apply List.in_or_app;right;left;reflexivity))as(Base & _ & Wide & Cont).
destruct(table_contents_segments s hp _ _ _ _ Cont Base Wide(table_address rb)88 ltac:(left;auto))as(_ & _ & Up);lia.
Qed.

(* the miss allocation (htab_new for binner) keeps top_state with the fresh inner table added *)
Theorem alloc_step {F}(s t:state 64 F) hp owns bs ts arr old others:
mapped s ->top_state s hp owns bs ts arr old others ->evaluate(allocate_merge_inner,s)=(None,t) ->
exists top dst,w2n hp+88<=w2n top /\top_state t top owns bs ts arr old(dst::others) /\
FLOOKUP(locals t)(strlit "binner")=Some(ValWord(table_address dst)) /\table_address dst=hp /\table_bytes dst=32 /\
instance_ready t top dst /\(forall r,List.In r(old++others) ->table_address r<>hp) /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\
(forall k,k<>strlit "binner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M T Run.
pose proof(top_heap_base s hp owns bs ts arr old others T)as Base.
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT).
set(owns':=fun b n=>owns b n \/merge_gap bs arr b n).
assert(Grp':reusable_instance_group s hp owns'(old++others))by exact(proj2(reusable_group_with_gap s hp owns(merge_gap bs arr)_)(conj Grp Gap)).
assert(Bnd':forall b n,owns' b n ->w2n b+n<=w2n hp)
by(intros b n[O|(-> & ->)];[destruct(Bounds b n O);lia|unfold receipt_region_size;lia]).
destruct(merge_allocates_separated_inner s t hp owns'(old++others)M H Base Hi Ah Grp' Bnd' Run)
as(top & dst & Ht & At & Range & Hw & Adr & Bd & Sd & Rd & Ne & Grp2).
destruct(returning_local_call s t(Some(strlit "binner"))_ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(inner_lookup_parameters _ _ _ _ _ _ D Lookup)as(-> & _).
set(en:=set_locals ls(dec_clock s))in *.
assert(Men:mapped en)by exact M.
assert(Hen:heap_ptr_at en hp)by exact H.
assert(Below:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Bound;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(constructor_heap_prefix en mid hp rv Men Hen Hi Body a Bound). }
assert(Dom:memaddrs t=memaddrs s).
{ change(memaddrs(state_frame t)=memaddrs s);rewrite Frame;exact(proj1(evaluate_invariants _ _ _ _ Body)). }
assert(Byte:be t=be s).
{ change(be(state_frame t)=be s);rewrite Frame;exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[->| ->].
- change(FLOOKUP(globals(state_frame t))(strlit "bs")=FLOOKUP(globals en)(strlit "bs"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals en)(strlit "bs")).
exact(run_keeps_key _ _ (proj1 block_pointer_after_init)(function_body guestFn_htab_new,en)(proj1 M)(proj2 new_keeps_records)_ _ Body).
- change(FLOOKUP(globals(state_frame t))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Frame;change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals en)(strlit "ts")).
exact(run_keeps_key _ _ (proj1 union_keeps_records)(function_body guestFn_htab_new,en)(proj1 M)(proj1 new_keeps_records)_ _ Body). }
assert(Cell:forall base len off,owns base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off O Small;destruct(Bounds base len O)as(Lo & _ & Up);unfold gas_cell;apply Below.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists top,dst;split;[lia|split;[|split;[rewrite Adr;exact Hw|split;[exact Adr|split;[exact Bd|split;[exact Rd|split;[exact Ne|split;[exact Below|split;[|split;[exact Dom|exact Byte]]]]]]]]]].
2:{ intros k K;rewrite Loc;cbn[restored_bindings];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(proj1(reusable_group_with_gap t top owns(merge_gap bs arr)_)Grp2)as(G1 & G2).
split;[exact Ht|split;[exact At|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(shape_rows s t bs _ old old);[|exact Bind|apply same_shape_refl].
intros spec I;split;[rewrite Dom;reflexivity|exact(Cell bs 80 _ OB(block_record_offsets spec I))]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[right;exact Iq|split;[split;[rewrite Dom;exact Dq|rewrite Cell with(len:=72);[exact Gq|exact OT|exact(tx_record_offsets spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;destruct(ReadyOld r I)as(B & W & Wide & Cont).
apply(ready_member_kept s t hp top r(conj B(conj W(conj Wide Cont)))ltac:(lia)Dom Byte).
intros b n a Seg Cw;apply Below;destruct(table_contents_segments s hp _ _ _ _ Cont B Wide b n Seg)as(_ & _ & Up).
unfold contained_word in Cw;lia. }
split.
{ apply(group_same t top owns(dst::old++others));[|exact G1].
intros x;cbn[List.In];rewrite !List.in_app_iff;cbn[List.In];tauto. }
split.
{ rewrite List.map_app;cbn[List.map].
apply(Permutation_NoDup(Permutation_middle _ _ _)).
constructor;[rewrite <-List.map_app;intros Inm;apply List.in_map_iff in Inm as(r & Ar & Ir);exact(Ne r Ir(eq_trans Ar Adr))|rewrite <-List.map_app;exact ND]. }
split;[intros q I;apply G2;rewrite List.in_app_iff in I;cbn[List.In]in I;cbn[List.In];rewrite List.in_app_iff;tauto|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import Qz11b0 Qz671 Qz1857 Qz1458 Qz11a2 Qzebc Qz673 Qzeb3 Qze99 Qz63e Qz663 Qz68b Qz150 Qz1459 Qz66e Qz662.
Local Abbreviation set_body:=(function_body guestFn_htab_set).

Example set_keeps_records:
keeps_key(strlit "ts")ts_keepers set_body=true /\keeps_key(strlit "bs")after_init_name set_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma nodup_app_apart {A B}(f:A->B) l1 l2 a b:List.NoDup(map f(l1++l2)) ->List.In a l1 ->List.In b l2 ->f a<>f b.
Proof.
induction l1 as[|x l1 IH];intros ND Ia Ib E;[destruct Ia|].
cbn[List.app List.map]in ND;inversion ND as[|y ys Nx ND'];subst.
destruct Ia as[<-|Ia];[apply Nx;rewrite E;apply List.in_map;apply List.in_or_app;right;exact Ib|exact(IH ND' Ia Ib E)].
Qed.

Lemma owned_same {F}(x y:state 64 F) tab bits P:
memaddrs y=memaddrs x ->(forall a,memory y a=memory x a) ->owned_terminal_table x tab bits P ->owned_terminal_table y tab bits P.
Proof.
intros D Mm(nodes & next & N & X & A);exists nodes,next;split;[exact(slot_same x y _ _ _ D Mm N)|split;[exact(slot_same x y _ _ _ D Mm X)|]].
intros i v L l24 l8;apply(A i v L);unfold node_link in *;rewrite <-Mm;assumption.
Qed.

(* htab_set publishing the fresh inner table in the bouter row keeps top_state, the linked row and the
   owned terminals, and keeps every other member's segments *)
Theorem publish_step {F}(w en fin:state 64 F) top owns bs ts arr pre rb post others qt key value ret(Q:word 64->Prop):
mapped en ->state_frame en=state_frame w ->
top_state w top owns bs ts arr(pre++rb::post)others ->
linked_or_empty w rb ->owned_terminal_table w(table_address rb)(n2w 20*n2w 8)%w Q ->Q value ->table_bytes rb=20 ->
List.In qt others ->table_bytes qt=20 ->indexed_row_key w(table_address qt)key ->
has_word en(strlit "t")(table_address rb) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(set_body,en)=(Some(panSem.Return ret),fin) ->
exists stop new,w2n top<=w2n stop /\top_state fin stop owns bs ts arr(pre++replace_arrays rb new::post)others /\
linked_or_empty fin(replace_arrays rb new) /\owned_terminal_table fin(table_address rb)(n2w 20*n2w 8)%w Q /\
(forall b n x,other_segments owns(pre++post++others)b n ->contained_word b n x ->memory fin x=memory w x) /\
memaddrs fin=memaddrs w /\be fin=be w.
Proof.
intros M Fen T Lnk Own Qv Brb Iqt Bqt Key Ht Hk Hv Run.
pose proof T as(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Tp & OB & OT).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++rb::post)++others) <->List.In x(rb::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Irb:List.In rb((pre++rb::post)++others))by(apply InEq;left;reflexivity).
assert(Iqt':List.In qt((pre++rb::post)++others))by(apply List.in_or_app;right;exact Iqt).
assert(Hen:heap_ptr_at en top)by(change(heap_ptr_at(state_frame en)top);rewrite Fen;exact H).
assert(ReadyRb:instance_ready en top rb).
{ change(instance_ready(state_frame en)top rb);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:reusable_instance_group en top owns(rb::rows)).
{ apply(reusable_rows_same_frame w en top owns _ Fen);exact(group_same w top owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(rb::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Unique:forall q,List.In q rows ->table_address rb<>table_address q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n top).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
assert(Rqt:reusable_instance_ready w top qt)by exact(proj1(proj1 Grp qt Iqt')).
destruct(indexed_row_key_owned w top qt key Rqt Key)as(Fit & Cells).
rewrite Bqt in Fit,Cells.
assert(Query:forall cell,query_words key(table_bytes rb)cell ->exists b n,other_segments owns rows b n /\contained_word b n cell).
{ intros cell Qc;rewrite Brb in Qc;destruct(Cells cell Qc)as(b & n & Seg & Cw);exists b,n;split;[right;exists qt;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
destruct(reusable_insert_keeps_gap en fin top owns(merge_gap bs arr)rb rows key value ret ReadyRb GrpE GapE Unique Bounds GB Query
ltac:(rewrite Brb;exact Fit)Hen Ah Hi M Ht Hk Hv Run)
as(stop & new & Hf & Af & Range & _ & Rd2 & Grp2 & Gap2 & Frame).
assert(MemE:forall x,memory en x=memory w x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory fin x=memory w x).
{ intros b n x O C;rewrite(Frame b n x O C);exact(MemE x). }
assert(DomR:memaddrs fin=memaddrs w).
{ rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(f_equal(@memaddrs 64 F)Fen). }
assert(ByteR:be fin=be w).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(f_equal(@be 64 F)Fen). }
(* the valued setter on the same run *)
assert(Trunc:truncate_row en top rb).
{ apply(truncate_row_data w en top rb(f_equal(@memory 64 F)Fen)(f_equal(@memaddrs 64 F)Fen)(f_equal(@be 64 F)Fen)).
split;[exact(proj1(proj1 Grp rb Irb))|exact Lnk]. }
assert(SizeStride:20<=table_stride rb).
{ destruct ReadyRb as(_ & _ & _ & _ & _ & _ & _ & _ & Shape);rewrite <-Brb.
destruct Shape as[(Lay & _ & _)|(pos & next & ((Lay & _) & _) & _)];destruct Lay as(_ & _ & _ & _ & S & _);exact S. }
assert(RQ:resident_table_query(table_address rb)top(array_keys(table_arrays_at rb))(array_nodes(table_arrays_at rb))
(array_order(table_arrays_at rb))(array_capacity(table_arrays_at rb))(Qzc08.table_stride rb)key 20).
{ apply resident_from_separation;[lia|exact SizeStride|exact Fit| |].
- intros a Qa;destruct(Cells a Qa)as(b & n & Seg & Cw).
destruct Rqt as(B & _ & Wide & Rc).
destruct(reusable_table_contents_segments w top _ _ _ _ Rc B Wide b n Seg)as(_ & _ & Up);unfold contained_word in Cw;lia.
- intros a Qa Reg;destruct(Cells a Qa)as(b & n & Seg & (Lo & Up)).
assert(Ne:table_address rb<>table_address qt)by(apply Unique;unfold rows;rewrite !List.in_app_iff;tauto).
pose proof(proj2 Grp rb qt Irb Iqt' Ne)as Ap.
unfold table_regions,outside_array in Reg.
destruct Reg as[R|[R|[R|R]]];apply R;
[destruct(Ap b n(table_address rb)88 Seg ltac:(left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;left;auto))as[X|X]
|destruct(Ap b n _ _ Seg ltac:(right;right;right;auto))as[X|X]];lia. }
assert(OwnE:owned_terminal_table en(table_address rb)(n2w(table_bytes rb)*n2w 8)%w Q)
by(rewrite Brb;exact(owned_same w en _ _ Q(f_equal(@memaddrs 64 F)Fen)MemE Own)).
destruct(valued_set_resident_key en fin top rb key value ret Q Trunc Hen Ah Hi ltac:(rewrite Brb;exact RQ) M Ht Hk Hv Qv OwnE Run)as(TR & Own2).
assert(LinkedT:linked_or_empty fin(replace_arrays rb new)).
{ destruct TR as[(Rr & L)|(nodes & order & stop' & _ & _ & (Rr & L))];
[rewrite(ready_same_reusable fin stop top(replace_arrays rb new)rb Rd2 Rr eq_refl);exact L|
rewrite(ready_same_reusable fin stop stop'(replace_arrays rb new)_ Rd2 Rr eq_refl);exact L]. }
(* top_state after the setter *)
assert(Slot:forall base len off',owns base len ->off'+8<=len ->gas_cell fin base off'=gas_cell w base off').
{ intros base len off' O Small;destruct(Bounds base len O)as(Lo & _ & Up);unfold gas_cell;apply(Keep base len);[left;exact O|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt top);lia);lia. }
assert(Glob:forall k,(k=strlit "bs" \/k=strlit "ts") ->FLOOKUP(globals fin)k=FLOOKUP(globals w)k).
{ intros k[-> | ->].
- rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(set_body,en)(proj1 M)(proj2 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "bs"))Fen).
- rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(set_body,en)(proj1 M)(proj1 set_keeps_records)_ _ Run).
exact(f_equal(fun st=>FLOOKUP(globals st)(strlit "ts"))Fen). }
set(old':=pre++replace_arrays rb new::post).
assert(InEq2:forall x,List.In x(replace_arrays rb new::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
exists stop,new;split;[exact(proj1 Range)|split;[|split;[exact LinkedT|split;[rewrite <-Brb;exact Own2|split;[exact Keep|split;[exact DomR|exact ByteR]]]]]].
split;[exact Hf|split;[exact Af|split;[exact(proj2 Range)|split;[rewrite Glob by tauto;exact Bs|split;[rewrite Glob by tauto;exact Ts|split]]]]].
{ apply(shape_rows w fin bs _ (pre++rb::post)old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|exact(Slot bs 80 _ OB(block_record_offsets spec I))].
- unfold old';apply List.Forall2_app;[apply same_shape_refl|constructor;[repeat split|apply same_shape_refl]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split;[rewrite DomR;exact Dq|rewrite Slot with(len:=72);[exact Gq|exact OT|exact(tx_record_offsets spec I)]]|split;[exact Bq|exact Sq]]]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]];[| exact Rd2|].
all:apply(ready_member_kept w fin top stop r);[apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto|exact(proj1 Range)|exact DomR|exact ByteR|].
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same fin stop owns _ _ InEq2);exact Grp2|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Import Qz11c0.
Example htab_set_decl:FLOOKUP guest_table(strlit "htab_set")=
Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(set_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma set_arguments {F}(x:state 64 F) body ls rt:
code x=guest_table ->
Qz81.entry_call x(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]body ls rt ->
body=set_body /\exists tw kw vw,FLOOKUP(locals x)(strlit "bouter")=Some(ValWord tw) /\eval x(RField 1(Var Local(strlit "s")))=Some(ValWord kw) /\
FLOOKUP(locals x)(strlit "binner")=Some(ValWord vw) /\
FLOOKUP ls(strlit "t")=Some(ValWord tw) /\FLOOKUP ls(strlit "key")=Some(ValWord kw) /\FLOOKUP ls(strlit "value")=Some(ValWord vw).
Proof.
intros C(vs & Args & Look & Tick);cbn[extra.OPT_MMAP]in Args.
destruct(eval x(Var Local(strlit "bouter")))as[a|]eqn:A in Args;[|discriminate Args].
destruct(eval x(RField 1(Var Local(strlit "s"))))as[k|]eqn:K in Args;[|discriminate Args].
destruct(eval x(Var Local(strlit "binner")))as[c|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,htab_set_decl in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Shape as(_ & R);apply bool_decide_spec in R;inversion R;subst;
match goal with H:list.LIST_REL _ [_;_;_] [_;_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_;_] [_;_] |- _=>inversion H;subst end;
match goal with H:list.LIST_REL _ [_] [_] |- _=>inversion H;subst end.
match goal with H:snd (_,One)=shape_of a |- _=>destruct(shaped_one a(eq_sym H))as[tw ->]end.
match goal with H:snd (_,One)=shape_of k |- _=>destruct(shaped_one k(eq_sym H))as[kw ->]end.
match goal with H:snd (_,One)=shape_of c |- _=>destruct(shaped_one c(eq_sym H))as[vw ->]end.
split;[reflexivity|exists tw,kw,vw;split;[exact A|split;[exact K|split;[exact V|split;[reflexivity|split;reflexivity]]]]].
Qed.

Lemma top_state_same_frame {F}(x y:state 64 F) h owns bs ts arr old others:
state_frame x=state_frame y ->top_state x h owns bs ts arr old others ->top_state y h owns bs ts arr old others.
Proof.
intros E(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & Rest).
destruct(frame_memory x y E)as(Dm & Mm).
split;[change(heap_ptr_at(state_frame y)h);rewrite <-E;exact H|split;[exact Ah|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]].
- change(FLOOKUP(globals(state_frame y))(strlit "bs")=Some(ValWord bs));rewrite <-E;exact Bs.
- change(FLOOKUP(globals(state_frame y))(strlit "ts")=Some(ValWord ts));rewrite <-E;exact Ts.
- apply(List.Forall2_impl(R1:=represents_block_row x bs));[|exact Bind].
intros spec r(Sl & Rb);exact(conj(slot_same x y _ _ _ Dm Mm Sl)Rb).
- intros spec I;destruct(TxB spec I)as(q & Iq & Sl & Rb);exists q;exact(conj Iq(conj(slot_same x y _ _ _ Dm Mm Sl)Rb)).
- intros r I;exact(ready_frame x y h r(eq_sym E)(ReadyOld r I)).
- exact(reusable_rows_same_frame x y h owns _ (eq_sym E) Grp).
- exact(conj ND(conj Gap(conj Bounds Rest))).
Qed.

Lemma call_normal_none {F}(s t:state 64 F) d f args r:
evaluate(Call(Some(d,None))f args,s)=(r,t) ->normal_control r ->r=None.
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|];[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|];[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0);[injection E as <- <-;exact(False_ind _ N)|].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[[| | | |v| |]|]u];
try solve[injection E as <- <-;first[exact(False_ind _ N)|reflexivity]];
destruct d as[[[] k]|];
repeat match type of E with context[if ?c then _ else _]=>destruct c end;
injection E as <- <-;first[exact(False_ind _ N)|reflexivity].
Qed.

Lemma nodup_middle_apart {A B}(f:A->B) pre x post rest r:
List.NoDup(map f((pre++x::post)++rest)) ->List.In r(pre++post) ->f r<>f x.
Proof.
intros ND I E;rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND;rewrite <-E,<-List.map_app;apply List.in_map.
apply List.in_app_or in I;apply List.in_or_app;destruct I as[I|I];[left;exact I|right;apply List.in_or_app;left;exact I].
Qed.

Example miss_names:fresh_publication=Seq allocate_merge_inner publish_merge_inner.
Proof. reflexivity. Qed.

Import Qz11bd.
Theorem miss_arm {F}(initial:state 64 F) owns bs ts arr o b:
mapped initial ->miss_obligation initial owns bs ts arr o b.
Proof.
intros M u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm.
pose proof(path_code _ _ (proj1 M) _ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)
by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qz1854.one_nonzero X)|reflexivity]).
unfold select_and_union in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If select_inner fresh_publication existing_inner,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(allocate_merge_inner,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(call_normal_none u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(call_normal_none w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached Qz1e.entry_call initial(If select_inner fresh_publication existing_inner)u2)
by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached Qz1e.entry_call initial fresh_publication u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ fresh_publication existing_inner u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached Qz1e.entry_call initial allocate_merge_inner u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached Qz1e.entry_call initial publish_merge_inner w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached Qz1e.entry_call initial inner_union_call w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0 & h & old & others & Src & bw & ow & Fx & T & Eb & Cb & Eo & Co & SrcP & Own & Iv & Lnk & Psrc & Krow).
assert(Fx2:state_frame x0=state_frame u2)by(rewrite Fx;reflexivity).
destruct(frame_memory x0 u2 Fx2)as(Dm2 & Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(top_state_same_frame x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)
as(top1 & dst & G1 & T1 & Lbin & Adst & Bdst & Rdst & Ne1 & Below1 & Loc1 & Dom1 & Byte1).
pose proof T as(H0 & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
(* x0 to w1: everything below h is kept *)
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq & _ & Wq & Cq).
destruct(reusable_table_contents_segments x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_ & _ & Up);unfold contained_word in Cw;lia. }
destruct(bouter_row x0 h owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & Bqt & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:reusable_instance_ready x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->instance_segments q c n ->contained_word c n a ->memory w1 a=memory x0 a)
by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
(* the publication call *)
pose proof(mapped_preserved _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=guest_table)by exact(proj1 Mw1).
unfold publish_merge_inner in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:Qz81.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)
by(exists vs;auto).
destruct(set_arguments w1 pc ls sh Cw1 Es)as(-> & tw & kw & vw & Ltw & Ekw & Lvw & Lt & Lk & Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in *.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as <-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre & post & Eold).
set(P:=fun v=>resident_member x0 h others v /\~Src v /\v<>ow)in Own.
set(Q:=fun v=>resident_member w1 top1(dst::others)v /\~Src v /\v<>ow).
assert(Own1:owned_terminal_table w1(table_address rb)(n2w 20*n2w 8)%w Q).
{ apply(owned_mono w1 _ _ P Q);[|apply(owned_terminal_segment_frame x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(ready_member_kept x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q & Iq & Aq & _) & _);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:indexed_row_key w1(table_address qt)key)by(apply(indexed_row_key_frame x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:linked_or_empty w1 rb)by exact(linked_segment_frame x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(publish_step w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb
(or_intror Iqt)Bqt Key1 ltac:(unfold has_word;rewrite Arb;exact Lt)Lk Lv Rs)
as(stop & new & Gs & T2 & Lnk2 & Own2 & Keep2 & Dom2 & Byte2).
(* the union into the fresh inner table *)
set(w2:=set_locals(locals w1)fs)in *.
assert(Cw2:code w2=guest_table)by exact(path_code _ _ (proj1 M) _ _ Runion).
unfold inner_union_call in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as <- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:Qz81.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)
by(exists vs2;auto).
destruct(union_arguments w2 pc2 ls2 sh2 Cw2 Eu)as(-> & dw & sw & Ldw & Esw & Ld & Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in *.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as <- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as <- <-;exact(False_ind _ N)|injection Body as <- <-].
change(typed_frame_inv owns bs ts arr o b(state_frame fu) /\owns_kept owns(state_frame u2)(state_frame fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs & Iqs & Aqs & Bqs) & Nsw).
assert(Ren:reached Qz1e.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++replace_arrays rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))
by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:instance_ready fs stop dst).
{ apply(ready_member_kept w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(inner_union_step initial fs eu fu fu stop owns bs ts arr old' [] dst others qs rv2 M Ren eq_refl eq_refl
ltac:(unfold has_word;rewrite Aqs;exact Lsr)ltac:(unfold has_word;rewrite Adst;exact Ld)
ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru)
as(h3 & a3 & G3 & T3 & Ready3 & Keep3).
assert(Dom3:memaddrs fu=memaddrs fs)by exact(proj1(evaluate_invariants _ _ _ _ Ru)).
assert(Byte3:be fu=be fs)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ru)))).
assert(InRows3:forall q,List.In q(old'++others) ->List.In q(old'++[]++others))by(intros q I;exact I).
assert(KeepAll:forall q c n a,List.In q others ->instance_segments q c n ->contained_word c n a ->memory fu a=memory x0 a).
{ intros q c n a I Seg Cw.
rewrite(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror I))Seg)))Cw).
rewrite(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q I)Seg)))Cw).
exact(KeepX1 q c n a(List.in_or_app _ _ _(or_intror I))Seg Cw). }
assert(Irb'2:List.In(replace_arrays rb new)(old'++[]++others))by(apply List.in_or_app;left;unfold old';apply List.in_or_app;right;left;reflexivity).
pose proof T2 as(_ & _ & _ & _ & _ & _ & _ & ReadyOld2 & _).
assert(Rrb2:instance_ready fs stop(replace_arrays rb new))by(apply ReadyOld2;unfold old';apply List.in_or_app;right;left;reflexivity).
assert(KeepRb:forall c n a,instance_segments(replace_arrays rb new)c n ->contained_word c n a ->memory fu a=memory fs a)
by(intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ _(conj Irb'2 Seg)))Cw)).
pose proof(Bounds bs 80 OB)as(BL & _ & BU).
pose proof(Bounds ts 72 OT)as(TL & _ & TU).
split.
2:{ intros base len addr O Cw;change(memory fu addr=memory u2 addr).
rewrite(Keep3 base len addr(or_introl O)Cw),(Keep2 base len addr(or_introl O)Cw).
apply Below1;destruct(Bounds base len O)as(_ & _ & HiB);unfold contained_word in Cw;lia. }
exists fu;split;[reflexivity|].
exists h3,old',(replace_arrays dst a3::others),Src,bw,ow;split;[exact T3|split;[exact Eb|split]].
{ rewrite(owned_cell_kept fs fu stop owns bs ts arr old' _ _ bs 80 32 T2 OB ltac:(lia)Keep3).
rewrite(owned_cell_kept w1 fs top1 owns bs ts arr _ _ _ bs 80 32 T1 OB ltac:(lia)Keep2).
unfold gas_cell;rewrite K1;[exact Cb|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]. }
split;[exact Eo|split].
{ rewrite(owned_cell_kept fs fu stop owns bs ts arr old' _ _ ts 72 32 T2 OT ltac:(lia)Keep3).
rewrite(owned_cell_kept w1 fs top1 owns bs ts arr _ _ _ ts 72 32 T1 OT ltac:(lia)Keep2).
unfold gas_cell;rewrite K1;[exact Co|rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia]. }
split.
{ intros v Sv;destruct(SrcP v Sv)as((q & Iq & Aq & Bq) & Ne);split;[exists q;split;[right;exact Iq|split;[exact Aq|exact Bq]]|exact Ne]. }
split.
{ apply(owned_mono fu _ _ Q).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
destruct Iq as[<-|Iq].
+ exists(replace_arrays dst a3);split;[left;reflexivity|split;[exact Aq|split;[exact Bq|exact Ready3]]].
+ exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(ready_member_kept fs fu stop h3 q);[|exact G3|exact Dom3|exact Byte3|].
* apply(ready_member_kept w1 fs top1 stop q Rq Gs Dom2 Byte2).
intros c n a Seg Cw;exact(Keep2 c n a(or_intror(ex_intro _ q(conj(InRows2 q Iq)Seg)))Cw).
* intros c n a Seg Cw;exact(Keep3 c n a(or_intror(ex_intro _ q(conj(List.in_or_app _ _ _(or_intror Iq))Seg)))Cw).
- rewrite <-Arb;change(owned_terminal_table fu(table_address(replace_arrays rb new))(n2w 20*n2w 8)%w Q).
exact(owned_terminal_segment_frame fs fu stop(replace_arrays rb new)_ Q Rrb2 Own2 Dom3 KeepRb). }
split.
{ destruct(T3)as(_ & _ & _ & _ & _ & _ & _ & _ & Grp3 & _).
rewrite <-Aqt;apply(item_values_segment_frame x0 fu h3 qt Src).
- rewrite Aqt;exact Iv.
- exact(proj1(proj1 Grp3 qt ltac:(apply List.in_or_app;right;right;exact Iqt))).
- rewrite Dom3,Dom2,D1;reflexivity.
- intros c n a Seg Cw;exact(KeepAll qt c n a Iqt Seg Cw). }
intros r Ir Ar;unfold old' in Ir;apply List.in_app_or in Ir;destruct Ir as[Ir|[<-|Ir]].
- exfalso;destruct T3 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & ND3 & _).
apply(nodup_middle_apart table_address pre(replace_arrays rb new)post _ r ND3);[apply List.in_or_app;left;exact Ir|rewrite Ar;exact(eq_sym Arb)].
- exact(linked_segment_frame fs fu stop(replace_arrays rb new)Rrb2 Lnk2 Dom3 Byte3 KeepRb).
- exfalso;destruct T3 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & ND3 & _).
apply(nodup_middle_apart table_address pre(replace_arrays rb new)post _ r ND3);[apply List.in_or_app;right;exact Ir|rewrite Ar;exact(eq_sym Arb)].
Qed.
End Qz1858.

Module Qz1859.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Import Qz4f5 Qz1777 Qz1778.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653.
Import Qz654 Qz659.
Import Qzd4 Qz184.

Import Qz679 Qz649 Qz1c.
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qz1779 Qzc09 Qzc06 Qzc08 Qz6aa Qz6a5 Qz3b8 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz177b Qz1851 Qz1853 Qz1854 Qz1855 Qz1852.
Import Qz1463 Qz1460 Qz67b Qz67c Qz67a Qz682 Qz64e Qzef Qz145c Qz145b Qz67e.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qz1856 Qz1858 Qz68b Qzeb3 Qz4ff.

Lemma load_word {F}(s:state 64 F) e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[a]| | ]|];try discriminate.
cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s a)as[w];intros E;injection E as <-;exists w;reflexivity.
Qed.

(* merge_tx_into_block keeps the lowered-base rows: the five unions, then the storage loop with the
   typed invariant, from the explicit seed at after_direct_unions *)
Definition storage_seed {F}(y:state 64 F) owns bs ts arr:=
forall h old others bw ow,top_state y h owns bs ts arr old others ->
gas_cell y bs 32=panSem.Word bw ->gas_cell y ts 32=panSem.Word ow ->
exists Src:word 64->Prop,(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table y bw(n2w 20*n2w 8)%w(fun v=>resident_member y h others v /\~Src v /\v<>ow) /\
item_values y ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty y r).
End Qz1859.

Module Qz185a.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz54 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import finite_map.
Import string.
Import mlstring.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz176f Qz1656 Qzc06 Qz675.
Import Qz10d0 Qz5ff Qz1767 Qz628.
Import Qz55 Qz56 Qz1777.
Import Qz1778 Qz10e4 Qzed2 Qz662 Qz670 Qzc0c Qz6aa Qz8f2 Qz184 Qz4f Qz4a Qz6a5 Qzc08 Qz1769 Qz1620 Qz1 Qz81 Qz8f Qz64f Qz64e Qz629.
Import alignment.
Import Qz1779 Qz1439 Qz143b Qze97.
Import Qz4f5 Qz1777 Qz1778.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz64c Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653.
Import Qz654 Qz659.
Import Qzd4 Qz184.

Import Qz679 Qz649 Qz1c.
Import Qz691 Qz670 Qz662 Qz682.
Import Qz67a.
Import Qz8bf Qz690 Qz8c1 Qz652 Qz648 Qz6a3 Qz535 Qz8c Qz1af.
Import Qz1ab.
Import Qz177a Qz8c2 Qzd60 Qz1431 Qz156c Qz8c5 Qz17c Qz6ad Qz8eb Qz1779 Qzc09 Qzc06 Qzc08 Qz6aa Qz6a5 Qz3b8 Qz81.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz177b Qz1851 Qz1853 Qz1854 Qz1855 Qz1852.
Import Qz1463 Qz1460 Qz67b Qz67c Qz67a Qz682 Qz64e Qzef Qz145c Qz145b Qz67e.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Qz1856 Qz1858 Qz68b Qzeb3 Qz4ff.

Import Qz1859.

Theorem top_union_step_frame {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached Qz1e.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
top_state s hp owns bs ts arr old others ->evaluate(direct_union off,s)=(None,t) ->
exists h pre dst post a,old=pre++dst::post /\leaf_table_slot s bs off(table_address dst) /\w2n hp<=w2n h /\
top_state t h owns bs ts arr(pre++replace_arrays dst a::post)others /\
(forall b n x,other_segments owns(pre++post++others)b n ->contained_word b n x ->memory t x=memory s x) /\
memaddrs t=memaddrs s /\be t=be s.
Proof.
intros M At Ib Ob It Ot Wd(H & Ah & Hi & Bs & Ts & Bind & TxB & ReadyOld & Grp & ND & Gap & Bounds & KL & KR & Top & OB & OT) Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(row_binding_member s bs _ old bspec Bind Ib)as(pre & dst & post & -> & Rd).
destruct(TxB tspec It)as(src & Isrc & Rs).
pose proof Rd as((Dd & Sd) & Bd & Std);pose proof Rs as((Ds & Ss) & Bsr & Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
destruct(direct_union_return s t off bs ts(table_address src)(table_address dst)C Bs Ts(conj Dd Sd)(conj Ds Ss)Run)
as(en & fin & ret & Edge & Dst & Src & Fen & Eu & Ft).
assert(Root:reached Qz1e.entry_call initial union_body en)by(eapply reached_child;[exact At|exact Edge]).
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Fen;exact H).
assert(ReadyDst:instance_ready en hp dst).
{ change(instance_ready(state_frame en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:reusable_instance_group en hp owns(dst::rows)).
{ apply(reusable_rows_same_frame s en hp owns _ Fen);exact(group_same s hp owns _ _ InEq Grp). }
assert(GapE:forall q,List.In q(dst::rows) ->apart_from(merge_gap bs arr)q)by(intros q I;apply Gap;apply InEq;exact I).
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:table_bytes src=table_bytes dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->table_address dst<>table_address q).
{ intros q I E.
rewrite <-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in *;exact I. }
assert(GB:forall b n,merge_gap bs arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n(-> & ->);unfold receipt_region_size;lia. }
destruct(union_keeps_gap initial en fin hp owns(merge_gap bs arr)dst rows src ret M Root Src Dst Peer Width Unique Bounds GB Hen Ah Hi ReadyDst GrpE GapE Eu)
as(h & a & Hf & Af & Range & _ & ReadyNew & Grp2 & Gap2 & Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & ByteR & _).
assert(MemT:forall x,memory t x=memory fin x)by(intros x;exact(f_equal(fun st=>memory st x)Ft)).
assert(MemE:forall x,memory en x=memory s x)by(intros x;exact(f_equal(fun st=>memory st x)Fen)).
assert(Keep:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O W;rewrite MemT,(Frame b n x O W);exact(MemE x). }
assert(Slot:forall base len off',owns base len ->w2n base+len<=dimword 64 ->off'+8<=len ->memory t(base+n2w off')%w=memory s(base+n2w off')%w).
{ intros base len off' O Fit Small;apply(Keep base len);[left;exact O|].
destruct(Bounds base len O)as(Lo & _ & Up).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BsT:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(state_frame t))(strlit "bs")=Some(ValWord bs));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(run_keeps_key _ _ (proj1 block_pointer_after_init)(union_body,en)(eq_trans(path_code _ _ (proj1 M) _ _ Root)eq_refl)(proj2(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "bs")=Some(ValWord bs));rewrite Fen;exact Bs. }
assert(TsT:FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts)).
{ change(FLOOKUP(globals(state_frame t))(strlit "ts")=Some(ValWord ts));rewrite Ft.
change(FLOOKUP(globals fin)(strlit "ts")=Some(ValWord ts)).
rewrite(run_keeps_key _ _ (proj1 union_keeps_records)(union_body,en)(path_code _ _ (proj1 M) _ _ Root)(proj1(proj2 union_keeps_records))_ _ Eu).
change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord ts));rewrite Fen;exact Ts. }
set(old':=pre++replace_arrays dst a::post).
assert(InEq2:forall x,List.In x(replace_arrays dst a::rows) <->List.In x(old'++others)).
{ intros x;unfold rows,old';rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(HT:heap_ptr_at t h)by(change(heap_ptr_at(state_frame t)h);rewrite Ft;exact Hf).
exists h,pre,dst,post,a;split;[reflexivity|split;[exact(conj Dd Sd)|split;[lia|]]].
split;[|split;[exact Keep|split;[exact DomR|exact ByteR]]].
split;[exact HT|split;[exact Af|split;[exact(proj2 Range)|split;[exact BsT|split;[exact TsT|split]]]]].
{ apply(shape_rows s t bs _ (pre++dst::post) old');[|exact Bind|].
- intros spec I;split;[rewrite DomR;reflexivity|].
unfold gas_cell;apply(Slot bs 80);[exact OB|destruct(Bounds bs 80 OB);pose proof(w2n_lt hp);lia|exact(block_record_offsets spec I)].
- unfold old';apply List.Forall2_app;[apply same_shape_refl|constructor;[repeat split|apply same_shape_refl]]. }
split.
{ intros spec I;destruct(TxB spec I)as(q & Iq & ((Dq & Gq) & Bq & Sq)).
exists q;split;[exact Iq|split;[split|split;[exact Bq|exact Sq]]].
- rewrite DomR;exact Dq.
- unfold gas_cell in *;rewrite(Slot ts 72);[exact Gq|exact OT|destruct(Bounds ts 72 OT);pose proof(w2n_lt hp);lia|exact(tx_record_offsets spec I)]. }
split.
{ intros r I;unfold old' in I;apply List.in_app_or in I;destruct I as[I|[<-|I]].
2:{ change(instance_ready(state_frame t)h(replace_arrays dst a));rewrite Ft;exact ReadyNew. }
all:assert(Rr:instance_ready s hp r)by(apply ReadyOld;rewrite List.in_app_iff;cbn[List.In];tauto).
all:destruct Rr as(Base & W & Wide & Cont);split;[exact Base|split;[exact W|split;[exact Wide|]]].
all:apply(table_contents_frame s t hp h _ _ _(table_lanes r)_ Cont(proj1 Range)W eq_refl DomR ByteR).
all:intros b n x Seg Cw;apply(Keep b n x);[right;exists r;split;[unfold rows;rewrite !List.in_app_iff;tauto|exact Seg]|exact Cw]. }
split;[apply(group_same t h owns _ _ InEq2);exact(reusable_rows_same_frame fin t h owns _ Ft Grp2)|].
split.
{ unfold old';rewrite !List.map_app;cbn[List.map];rewrite !List.map_app in ND;cbn[List.map]in ND;exact ND. }
split;[intros q I;apply Gap2;apply InEq2;exact I|].
split;[intros b n O;destruct(Bounds b n O);lia|].
repeat split;try assumption;lia.
Qed.

Lemma slot_unique {F}(s:state 64 F) b off v v':leaf_table_slot s b off v ->leaf_table_slot s b off v' ->v=v'.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma bound_member {F}(s:state 64 F) base specs items sp:
List.Forall2(represents_block_row s base)specs items ->List.In sp specs ->exists r,List.In r items /\represents_block_row s base sp r.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros I;[destruct I|].
destruct I as[<-|I];[exists r;split;[left;reflexivity|exact R]|destruct(IH I)as(q & Iq & Rq);exists q;split;[right;exact Iq|exact Rq]].
Qed.

Lemma bound_rows_distinct {F}(s:state 64 F) base specs items:
List.Forall2(represents_block_row s base)specs items ->List.NoDup(map table_address items) ->
forall sp1 sp2 a1 a2,List.In sp1 specs ->List.In sp2 specs ->record_offset sp1<>record_offset sp2 ->
leaf_table_slot s base(record_offset sp1)a1 ->leaf_table_slot s base(record_offset sp2)a2 ->a1<>a2.
Proof.
induction 1 as[|x r xs rs R Rest IH];intros ND sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E;[destruct I1|].
cbn[List.map]in ND;apply List.NoDup_cons_iff in ND as[Nin ND'].
destruct I1 as[<-|I1];destruct I2 as[<-|I2].
- exact(Ne eq_refl).
- destruct(bound_member s base xs rs sp2 Rest I2)as(q & Iq & (Sq & _)).
pose proof(slot_unique s base _ _ _ S1(proj1 R))as X1;pose proof(slot_unique s base _ _ _ S2 Sq)as X2.
apply Nin;replace(table_address r)with(table_address q)by congruence;apply List.in_map;exact Iq.
- destruct(bound_member s base xs rs sp1 Rest I1)as(q & Iq & (Sq & _)).
pose proof(slot_unique s base _ _ _ S2(proj1 R))as X1;pose proof(slot_unique s base _ _ _ S1 Sq)as X2.
apply Nin;replace(table_address r)with(table_address q)by congruence;apply List.in_map;exact Iq.
- exact(IH ND' sp1 sp2 a1 a2 I1 I2 Ne S1 S2 E).
Qed.

(* the storage seed for given group witnesses *)
Definition seed_facts {F}(s:state 64 F) h(old others:list table_instance)(Src:word 64->Prop) bs ts bw ow:=
gas_cell s bs 32=panSem.Word bw /\gas_cell s ts 32=panSem.Word ow /\
(forall v,Src v ->inner_member others v /\v<>ow) /\
owned_terminal_table s bw(n2w 20*n2w 8)%w(fun v=>resident_member s h others v /\~Src v /\v<>ow) /\
item_values s ow Src /\(forall r,List.In r old ->table_address r=bw ->linked_or_empty s r).

(* a direct union at a record offset other than 32 keeps the seed *)
Theorem seed_union_step {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec Src bw ow:
mapped initial ->reached Qz1e.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
top_state s hp owns bs ts arr old others ->seed_facts s hp old others Src bs ts bw ow ->
evaluate(direct_union off,s)=(None,t) ->
exists h old',w2n hp<=w2n h /\top_state t h owns bs ts arr old' others /\seed_facts t h old' others Src bs ts bw ow.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb & Co & SrcP & Own & Iv & Lnk) Run.
destruct(top_union_step_frame initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h & pre & dst & post & a & Eold & Sdst & G & T2 & Keep & Dom & Byte).
pose proof T as(H & _ & _ & _ & _ & Bind & TxB & ReadyOld & Grp & ND & _ & Bounds & _ & _ & _ & OB & OT).
assert(NDold:List.NoDup(map table_address old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(bound_member s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32 & _ & (S32 & _)).
assert(A32:table_address r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:table_address dst<>bw).
{ apply(bound_rows_distinct s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto));
[rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(bouter_row s hp owns bs ts arr old others bw T Cb)as(rb & Irb & Arb & Brb & Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,instance_segments q c n ->contained_word c n x ->memory t x=memory s x)
by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt & Iqt & ((_ & Sqt) & _ & _)).
assert(Aqt:table_address qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++replace_arrays dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(owned_cell_kept s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(owned_mono t _ _(fun v=>resident_member s hp others v /\~Src v /\v<>ow)).
- intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(ready_member_kept s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite <-Arb;apply(owned_terminal_segment_frame s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_ & _ & _ & _ & _ & _ & _ & _ & Grp2 & _).
rewrite <-Aqt;apply(item_values_segment_frame s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(linked_segment_frame s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite <-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(linked_segment_frame s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.

(* the storage loop from the seed for the actual witnesses at after_direct_unions *)






Import Qz1464 Qz1466 Qz153 Qz14e.

(* the registry form of the transaction outer table gives the item values htab_item reads *)
Lemma indexed_item_values {F}(s:state 64 F)hp r sources:
reusable_instance_ready s hp r ->indexed_inner_values s r sources ->
item_values s(table_address r)(registered_storage_table sources).
Proof.
intros(Base & W & Wide & Rep)Values.
destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & Count & Ord).
exists pos,(array_order(table_arrays_at r)),(array_nodes(table_arrays_at r));split;[exact Count|split;[exact Ord|split;[exact Ns|]]].
intros j I.
destruct(memory s(order_slot(array_order(table_arrays_at r))j))as[i]eqn:Oi.
destruct(memory s(node_field_word(array_nodes(table_arrays_at r))i(n2w 8)))as[v]eqn:Vi.
exists i,v;split;[reflexivity|split;[exact Vi|]].
exact(Values j pos i v Count I Oi Vi).
Qed.

(* the merge-entry seed from the transaction storage registry: the inner tables the transaction
   published (sources, registered in the ts+32 table) are group members, and the bouter values are
   ready 32-byte members outside the registry *)
End Qz185a.

Module Qz185b.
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
Import Qz8c3 Qz184f Qz1837 Qz6aa Qzd4 Qz3 Qz1 Qz8d5 Qz1850 Qz1665 Qz1386 Qz18 Qzc0c Qz54 Qzed2 Qzefe Qz1829 Qze99 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qz185a Qz6a5 Qz159 Qzd60 Qz8c5 Qzeed Qzebc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Theorem tx_mark_mutable {F}(s t:state 64 F) bs tx msg fence first(owns:word 64->N->Prop) hp0 row name key:
runtime_tables_owning s bs tx msg fence first owns ->List.In row tx_rows ->
mapped s ->has_word s(strlit name)key ->evaluate(mark_read_call(record_offset row)name,s)=(None,t) ->
List.In (record_offset row) [8;24;40;56] -> heap_ptr_at s hp0 ->mutable_cells s t tx hp0.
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
intros Read Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(heap_fold s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(reusable_address_unique s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
assert(Ne:table_address item<>table_address q).
{ rewrite map_app in Dist.
refine(bound_rows_distinct s tx _ _ Tx(proj2(nodup_app_inv _ _ Dist))row spec _ _ Member InSpec _ Slot Sq).
intro E;apply Mut;now rewrite <-E. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(reusable_set_segment en fin hp item key (n2w 1) ret Re Ptr Limit Me T Key V Body b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.

Theorem block_mark_mutable {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop) hp0 ret:
runtime_tables_owning s bs tx msg fence first owns ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at s hp0 ->mutable_cells s t tx hp0.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready & Apart).
assert(Re:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros Ptr0 off r I SlotR Tr b len a Seg Cell.
pose proof(heap_fold s hp hp0 H Ptr0)as Eq;subst hp0.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(preR & q & postR & PartsR & (Sq & _)).
assert(Iq:List.In q fresh)by(rewrite PartsR;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Iq).
pose proof(proj1(proj1 Group q Im))as Rq.
assert(q=r)by(apply(reusable_address_unique s hp hp q r Rq(proj1 Tr));pose proof(proj2 Sq);congruence).
subst r.
rewrite map_app in ND.
pose proof(proj1(nodup_app_inv _ _ ND))as Dist.
assert(Ne:table_address item<>table_address q).
{ apply(nodup_app_distinct old fresh item q Dist);[rewrite Parts;apply in_elt|exact Iq]. }
pose proof(proj2 Group item q In Im Ne)as Peer.
destruct Rq as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
exact(reusable_set_segment en fin hp item key (n2w 1) rv Re Ptr Lim Me T K V Body b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg)Cell).
Qed.


Lemma mutable_member {F}(s:state 64 F)tx hp h off r old fresh warm owns:
List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp owns((old++fresh)++warm) ->
List.In off [16;32;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s h r ->
List.In r((old++fresh)++warm).
Proof.
intros Tx G I Slot Tr.
destruct(journal_mutable_spec off I)as(spec & InSpec & Mut & Eq);subst off.
destruct(row_binding_member s tx tx_rows fresh spec Tx InSpec)as(pre & q & post & Parts & (Sq & _)).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
assert(q=r)by(apply(reusable_address_unique s hp h q r (proj1(proj1 G q Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
now subst q.
Qed.

(* Re-identify the table at the current heap pointer. This avoids
   imposing heap monotonicity on the entire execution prefix. *)
Lemma mutable_append {F}(s u t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
mutable_cells s u tx hp ->memaddrs u=memaddrs s ->be u=be s ->
(forall off,List.In off [16;32;48;64] ->gas_cell u tx off=gas_cell s tx off) ->
runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at u stop ->mutable_cells u t tx stop ->mutable_cells s t tx hp.
Proof.
intros Past D B Slots(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _) Ptr Step off r I Slot Tr b len a Seg Cell.
pose proof(heap_fold u stop h Ptr H)as Eq;subst h.
pose proof(Past off r I Slot Tr)as Keep.
pose proof(truncate_row_segments s u hp r Tr D B Keep)as Mid.
assert(Su:gas_cell u tx off=Word(table_address r))by(now rewrite Slots).
pose proof(mutable_member u tx stop hp off r old fresh warm _ Tx G I Su Mid)as Im.
rewrite(Step off r I Su (conj(proj1(proj1 G r Im))(proj2 Mid)) b len a Seg Cell).
exact(Keep b len a Seg Cell).
Qed.

Lemma mutable_heap_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
mutable_cells s t tx hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & G & _) Ptr Keep off r I Slot Tr b len a Seg Cell.
pose proof(heap_fold s hp h Ptr H)as Eq;subst h.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx G I Slot Tr)as Im.
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp _ r b len G Im Seg)as Low.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End).
unfold contained_word in Cell;apply Keep;lia.
Qed.
End Qz185b.

Module Qz185c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz137a Qz1572 Qz1574 Qz182d Qz181c Qz6aa Qz1787 Qz107e Qz8b7 Qz114d Qz116d Qz118d Qz114f Qz6a8 Qzd4 Qz3 Qz2b5 Qz1 Qzd62 Qz4a Qzd5e Qz18 Qz143c Qzc0c Qzd5d Qzed2 Qz1395 Qze97 Qz670 Qzc08 Qzd5f Qz6a5 Qz159 Qzc06 Qzd60 Qz8c5 Qz10e4.
Import Qz1575.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem mark_runtime_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
mark_slot s bs tx dst ->supported_mark s owns dst key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
beacon_runtime_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M (Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper) Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(mark_tables s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold heap_ptr_at in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len \/instance_segments st b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|[Ix|Ix]] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(split_mark s bs tx dst old fresh Block Tx Slot)as(front & item & post & ListEq & Di & WhichItem & Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(widen_mark s hp owns extended item key (fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence) RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(mark_directory_insert s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value JK Ne ExtBounds Dir Al Limit (Strong item Item WhichItem)
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
destruct(Replace arrays)as(oldNew & freshNew & NewList & Bind & FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:instance_ready t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes st) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st))).
{ rewrite(full_globals_sound (builder_index_name true) _ (preserves_key_sound _ 10)(function_body guestFn_htab_set) ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run);exact Nx. }
assert(Bot:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(reusable_address_unique t hp' top ix st(fresh_instance_is_reusable t hp' ix I')(fresh_instance_is_reusable t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=oldNew)by(apply(reusable_bound_rows_agree t hp' top bs _ _ _ B' BoN);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(reusable_bound_rows_agree t hp' top tx _ _ _ T' TxN);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
- exact(SApart b len p bytes (or_introl Prefix)Part).
- exact(SApart b len p bytes (or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold segment_apart in *;tauto. }
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(catalog_reads_before_frame s t hp top directory parts more records zones (w2n fence) index Dir Reads _ IndexName (block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto)) IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
End Qz185c.

Module Qz185d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.
Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed Qzc0c.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qz12ae.
Theorem block_read_mark_high {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros G M Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
set(row:=account_index_table).
assert(Member:List.In row(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old row Block Member)as(pre & item & post & Parts & (Slot & _)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Parts;apply in_elt).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ptr:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact H).
assert(Ready:reusable_instance_ready en hp item).
{ pose proof(runtime_group_data_frame s en hp hp _ _ Group (N.le_refl _)
(f_equal (@memaddrs 64 F) Entry) (f_equal (@be 64 F) Entry)
(fun r b n a _ _ _=>f_equal (fun st:state 64 F=>memory st a) Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(reusable_set_high en fin hp item key (n2w 1) rv Ready Ptr Lim Me T K V Body)as High.
intros a Big;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End Qz185d.

Module Qz185e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1282 Qz1299 Qze1c Qz1288 Qz8d7 Qzcdb Qze97 Qze99 Qz185d Qzf19 Qz8c3 Qz679 Qz906 Qz81 Qz31e Qze1 Qz1c6 Qz54 Qz6a5 Qz1 Qz4f Qze3 Qz48 Qz5 Qz3 Qz67 Qz18 Qz2ac.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(linked_account_reads s tx /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/
heap_account_read initial s tx key.

Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:
state_frame t=state_frame s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof.
intros Eq[(Linked & Lo & Hi)|Heap].
- left;exact(conj(account_reads_frame s t tx Eq Linked)(conj Lo Hi)).
- right;exact(heap_account_read_frame phase s t tx key Eq Heap).
Qed.

Lemma account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->
R t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables [(Linked & Lo & Hi)|Heap] Map Key Run.
- destruct(high_account_read_mark s t bs pl rows n bo arr tx log builder msg fence first key
Tables Linked Lo Hi Map Key Run)as(Next & Reads).
split;[exact Next|intros _;left;auto].
- destruct(heap_account_read_mark phase s t bs pl rows n bo arr tx log builder msg fence first key
Tables Heap Map Key Run)as(Next & Reads).
split;[exact Next|intros ->;right;exact Reads].
Qed.

Definition returning_witness_read_cell {F} root(start:state 64 F)a:Prop:=
forall s t value,reached root start after_block_read s ->
evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->
memory t a=memory s a.

Theorem returning_block_lookup_high {F} root(start s t:state 64 F)target ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start block_lookup_tail s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")target ->scratchStart<=w2n a ->
returning_witness_read_cell root start a ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Key Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t target ret Visit (proj1 Ms)Key Run)
as[Same|(mark & marked & before & done_ & value & AtMark & Entry & K & Mark & Next & _ & AtWitness & Read & Exit)].
- exact(f_equal(fun x=>memory x a)Same).
- pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Rm.
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(block_read_mark_high mark marked bs pl rows n bo arr tx log builder msg fence first value Rm Mm Mark a Above)as Keep.
change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry.
change(memory done_ a=memory mark a).
rewrite(Witness before done_ ret AtWitness Read).
change(memory(state_frame before)a=memory mark a);rewrite Next;exact Keep.
Qed.

Lemma account_mark_keeps_bindings {F}(s t:state 64 F)key:
has_word s(strlit "addr")key ->evaluate(mark_read_call 8 "addr",s)=(None,t) ->
has_word t(strlit "addr")key.
Proof.
intros Addr Run.
destruct(returning_local_call s t None _ _ Run)as(body & ls & rt & value & last & Entry & Eval & Exit & Bind).
unfold has_word;rewrite Bind;exact Addr.
Qed.

Theorem returning_optional_account_high {F} root(start s t:state 64 F)key ret a bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_key_phase true s tx key ->has_word s(strlit "addr")key ->
scratchStart<=w2n a ->returning_witness_read_cell root start a ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Map Visit Tables Phase Addr Above Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret
eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(transaction_read_mark_high s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl) Ms Addr Mark a Above)as FirstMark.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- rewrite <-FirstMark;exact(f_equal(fun x=>memory x a)Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
pose proof(transaction_read_mark_high mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Rm (or_introl eq_refl)Mm AddrM MarkM a Above)as SecondMark.
pose proof(returning_block_lookup_high root start marked last key value a bs pl rows n bo arr tx log builder msg fence first
Map AtBlock Rmark (account_mark_keeps_bindings mark marked key AddrM MarkM)Above Witness Read)as Block.
rewrite <-FirstMark;change(memory(state_frame t)a=memory(state_frame u)a).
rewrite Exit,<-Entry;change(memory last a=memory mark a).
rewrite Block,SecondMark;reflexivity.
Qed.
End Qz185e.

Module Qz185f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz8c3 Qz1c6 Qz8d7 Qz3 Qz1 Qz1296 Qz1297 Qz1281 Qz18 Qz185e Qze1c Qz2ac Qzf19 Qzcdb Qz81 Qz54 Qze97 Qz5 Qz6a5 Qz1295 Qz4f.

Open Scope N_scope.

Definition account_block_key {F}(s:state 64 F)bs key:Prop:=
(linked_block_index s bs /\w2n heap_limit<=w2n key /\w2n key+20<=dimword 64) \/
heap_block_read s bs key.

Local Lemma account_block_key_frame {F}(s t:state 64 F)bs key:
state_frame t=state_frame s ->account_block_key s bs key ->account_block_key t bs key.
Proof.
intros Frame[(Linked & Lo & Hi)|Heap].
- left;exact(conj(block_index_frame s t bs Frame Linked)(conj Lo Hi)).
- right;exact(heap_block_read_frame s t bs key Frame Heap).
Qed.

Local Lemma account_mark_keeps_block_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->account_block_key t bs key.
Proof.
intros Tables [(Linked & Lo & Hi)|Heap] Map Key Run.
- left;split;[|exact(conj Lo Hi)].
exact(transaction_read_keeps_block_index s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Linked (or_introl eq_refl)Map Key Run).
- right.
exact(transaction_read_keeps_heap_block s t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32)"addr" key Tables Heap (or_introl eq_refl)Map Key Run).
Qed.

Definition returning_witness_tables {F} root(start:state 64 F)(R:state 64 F->Prop):Prop:=
forall en t value,reached root start after_block_read en ->R en ->
evaluate(after_block_read,en)=(Some(panSem.Return value),t) ->R t.

Theorem returning_block_lookup_tables {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start R ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(runtime_msg_state_frame s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(runtime_msg_state_frame s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(account_block_key_frame s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(runtime_msg_state_frame marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
exact(runtime_msg_state_frame done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(Witness before done_ ret AtWitness Tb Read)).
Qed.

Local Definition optional_tail:=after_account_mark(function_body guestFn_get_account_optional).

Theorem returning_optional_account_tables {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(function_body guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
returning_witness_tables root start R ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(returning_sequence (mark_read_call 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(account_mark_keeps_block_key s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(runtime_msg_state_frame u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(Rmark & _).
pose proof(account_mark_keeps_block_key mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
exact(runtime_msg_state_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit
(returning_block_lookup_tables root start marked last key value bs pl rows n bo arr tx log
builder msg fence first Map AtBlock Rmark BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM)Witness Read)).
Qed.
End Qz185f.

Module Qz1860.
Import Qz1825 Qz1824 Qz1823 Qz44f.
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
Import Qz8c3 Qzd65 Qz182c Qz1572 Qz185c Qz1574 Qz182d Qz184b Qz8b7 Qzd4 Qz3 Qz1 Qzd62 Qz4a Qzd5e Qz184 Qz18 Qz1765 Qz185e Qzd5d Qz54 Qz5 Qz670 Qzc08 Qz181a Qz6a5 Qz140e Qz159 Qz129f Qz8c5 Qzebc.
Import Qz1575 Qz8d5 Qz185f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem beacon_read_set_supported {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
mark_slot s bs tx tab ->
supported_mark s (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M (Pair & (Warm0 & Fields) & Old) Slot Target T K V Run.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(mark_runtime_set s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab key value ret owns
(fun b len O=>O) M Pair Slot Target T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold contained_word in *;lia].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros x E.
assert(C:forall b len,withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr (BuilderKeyBuffer buf) tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.


Theorem beacon_read_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
mark_slot s bs tx tab ->
mark_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M Before Slot Mark.
exact(beacon_read_set_supported head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret M Before Slot (linked_mark_support s _ tab key Mark)).
Qed.

Lemma tx_read_target {F}phase(s:state 64 F)tx key hp:
heap_ptr_at s hp ->aligned 3 hp ->account_key_phase phase s tx key ->
exists tab,leaf_table_slot s tx 8 tab /\mark_key s tab key.
Proof.
intros Hp Al [((h & r & H & Slot & R & W) & Hi & Fit)|(h & r & H & Slot & R & W & Q)];
exists(table_address r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
exact(read_query_phase phase s hp r key R Al Q).
Qed.

Theorem beacon_account_mark {F}phase(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first name key:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->account_key_phase phase s tx key ->has_word s(strlit name)key ->
evaluate(mark_read_call 8 name,s)=(None,t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(tx_read_target phase s tx key hp H A Ready)as(tab & Slot & Target).
destruct(returning_mark_read s t 8 name tx tab key (proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 8=Word tab)by(change(gas_cell(state_frame en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_intror(ex_intro _ (Build_record_table 8 20 24 32)(conj (or_introl eq_refl)(conj (or_introl eq_refl) SlotE)))) TargetE T Key V Body).
Qed.

Lemma block_read_target {F}(s:state 64 F)bs key hp:
heap_ptr_at s hp ->aligned 3 hp ->account_block_key s bs key ->
exists tab,leaf_table_slot s bs 72 tab /\mark_key s tab key.
Proof.
intros Hp Al [((h & r & H & Slot & R & W) & Hi & Fit)|(h & r & H & Slot & R & W & Q)];
exists(table_address r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
exact(read_query_phase true s hp r key R Al Q).
Qed.

Theorem beacon_block_mark {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(block_read_target s bs key hp H A Ready)as(tab & Slot & Target).
destruct(returning_block_mark s t bs tab result (proj1 M) Bs Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold has_word in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en bs 72=Word tab)by(change(gas_cell(state_frame en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(heap_ptr_at(state_frame en)h);now rewrite Entry.
- exact(conj R(conj(truncate_row_frame s en h r Entry Row)Q)). }
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_read_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key (n2w 1) ret Me Pre (or_introl SlotE) TargetE T Key V Body).
Qed.
End Qz1860.

Module Qz1861.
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
Import Qz8c3 Qzd65 Qzdef Qz662 Qz184c Qz1574 Qz1575 Qz185b Qz182c Qz184f Qz182d Qz184b Qz1860 Qz8b7 Qzd4 Qz2b5 Qz1 Qz1569 Qz1386 Qz184e Qzd52 Qz1ba Qz18 Qzdf7 Qz36e Qz54 Qzed2 Qz1829 Qz5 Qz670 Qzc08 Qz8f2 Qz16da Qz6a5 Qz134c Qzd60 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The storage read index is not a journal target. Its fresh row and
   the protected key buffer suffice, even when insertion resizes it. *)
Lemma storage_mark_support {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab (owns:word 64->N->Prop):
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
gas_cell s tx 24=Word tab ->owns(block_key_address bs)64 ->storage_key_order bs tx ->
supported_mark s owns tab (block_key_address bs).
Proof.
intros G D O (_ & Gap) h r P Eq Ready.
pose proof(proj1 G)as(_ & (hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & _) & _).
pose proof(heap_fold s hp h H P)as E;subst h.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & target & post & Parts & ((_ & Slot) & Size & _)).
change(gas_cell s tx 24=Word(table_address target))in Slot.
assert(I:List.In target(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(target=r)by(apply(reusable_address_unique s hp hp target r(proj1(proj1 Group target I))Ready);congruence).
subst target;right;split.
- apply(Strong r I);right;exists 24;split;[cbn;tauto|exact Slot].
- change(table_bytes r=52)in Size;rewrite Size.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
split;[exact Fit|intros a(j & Jj & ->)].
exists(block_key_address bs),64;split;[exact O|].
unfold contained_word;rewrite(query_cell_address(block_key_address bs)52 j Fit Jj).
assert(Al:aligned 3(block_key_address bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(block_key_address bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(block_key_address bs))8 ltac:(discriminate));lia.
Qed.

Lemma storage_mark_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(mark_read_call 24 "k",s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (mark_read_call 24 "k")
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.

Theorem storage_mark_preserves {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
G s ->R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
G t /\R t.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
split.
- apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp fin t Exit).
exact(beacon_read_set_supported head en fin bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first
tab key (n2w 1) ret Me Pre Mark (storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE (or_introl(or_introl Reg)) Order) T Key V Body).
- assert(Q:supported_mark en O tab key).
{ exact(storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE (or_introl(or_introl Reg)) Order). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark Q T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
destruct(checked_success_heap_growth (mark_read_call 24 "k") s t hp None ltac:(vm_compute;reflexivity) M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(tx_mark_mutable s t bs tx msg fence first O hp spec "k" key Tables Member M K Run
(or_intror(or_introl eq_refl)) H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->instance_segments q b len ->contained_word b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(heap_fold t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(group_owners_weaken t stop _ O _ (fun b len Own=>or_introl Own) Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(storage_mark_globals s t _ (proj1 M) Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log journal_bytes a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End Qz1861.

Module Qz1862.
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
Import Qz8c3 Qzd65 Qzdef Qz1574 Qz1575 Qz182c Qz182d Qz182f Qz184b Qz1861 Qz1860 Qz8b7 Qzd4 Qz3 Qz1 Qz8d5 Qz184e Qzd52 Qz18 Qzdf7 Qz185f Qz54 Qz1659 Qz5 Qzc08 Qz8f2 Qz16da Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz4f Qz670 Qzf0d.

(* Only words in the selected intervals must stay fixed. All registered
   intervals must remain separated, including those outside the selection. *)
Definition packet_reservations {F}(x y:state 64 F)bs tx msg fence first (sel:word 64->N->Prop):Prop:=
forall X,runtime_tables_owning x bs tx msg fence first X ->
runtime_tables_owning y bs tx msg fence first X /\
forall b len a,X b len ->sel b len ->w2n msg+176<=w2n b ->contained_word b len a ->memory y a=memory x a.

Lemma packet_reservations_frame {F}(x y:state 64 F)bs tx msg fence first sel:
state_frame y=state_frame x ->packet_reservations x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(preserve_reservations_frame x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal (@memory _ _) E:memory y=memory x).
Qed.

Lemma packet_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first sel:
packet_reservations x y bs tx msg fence first sel ->
packet_reservations y z bs tx msg fence first sel ->
packet_reservations x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry & I);destruct(B X Ry)as(Rz & J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.

Lemma packet_reservations_low {F}(x y:state 64 F)bs tx msg fence first sel:
preserves_reservations x y bs tx msg fence first ->
(forall a,w2n msg+176<=w2n a ->w2n a+8<=w2n heap_limit ->memory y a=memory x a) ->
packet_reservations x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h & _ & _ & _ & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
intros b len a O S L (Lo & Hi);destruct(Fit b len O)as(_ & _ & Bound);apply K;lia.
Qed.
End Qz1862.

Module Qz1863.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz6bd Qz1273 Qz3ab Qz18.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Parameters.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Import Qzde.
Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Import Qz4e8 Qz2c4 Qz60f Qz2c2.
Import Qz6ae Qz76 Qz67 Qz40.
Import Qz2b5 ProtectedGlobal Qz6b2 Qz6b3 Qz6b4 Qz6b1 Qz2bf.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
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
Import Qz2e3 Qz2c8 Qz2c7.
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
Import Qz327 Qz3e2 Qz1da Qz321 Qz8f Qz326 Qz1c7 Qze1 Qz1e.
Import SourceSemantics.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qzf2 Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63.
Import Qz1275 Qz1278 Qz6ba Qz1277 Qz6f5.

Import Qz127a Qz136b Qz718 Qz6b1 Qz134e Qz378 Qz1044.



Import Qz136c Qz136f Qz1368 Qz1352 Qz1369 Qz1279 Qz1350.
Import Qz76 Qz334 Qz3ab Qz335 Qz64c.

Import Qz1370 Qz1273 Qz6c0 Qz1270.

Import Qz5 Qz3 Qz1 Qz8c Qzd4 Qz4d Qz50 Qz51 Qz68 Qzd1.
Import Qz710 Qz1371 Qz8f Qz18 Qz67 Qz40.
Import Qz1128 Qz159 Qz4f Qz4a Qz2b5.

Import Qz1372 Qz134f Qz1d0 Qz1373 Qz1375 Qz1374 Qz136e.


Import Qz1376 Qz670.
Import Qzefe Qzc08 Qzc07 Qz672.

Import Qz1784 Qzf79 Qz1362 Qz135f Qz1321 Qz6aa Qzd65 Qze40 Qzc0c Qz8c5 Qzf0d Qze97.

Import Qz1377 Qz1363 Qze99.
Open Scope N_scope.
Local Opaque evaluate.

(* Clearance of the lookup layout from a frame's deletion arrays, pointwise: relocated arrays are a reserved
   segment (in owns, allocated after the message tables), original arrays lie in scratch. *)
Theorem layout_clear {F}(s:state 64 F)(bs tx msg fence first hp:word 64) rows owns (p tab ok on oo:word 64) oc size stride:
reusable_instance_group s hp owns rows ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n bs+80<=w2n tx ->w2n tx+72<=w2n fence ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n hp ->
gas_cell s p 136=panSem.Word tab ->deletion_ready s tab ok on oo oc size stride ->scratch_table_order tab ok on oo p stride oc ->
(forall b len,relocated_segment s p b len ->owns b len /\w2n msg+176<=w2n b) ->
forall a,lookup_layout_cell bs tx msg rows a ->allocated_through(w2n a+8)(globals s) /\deletion_arrays_clear s tab stride a.
Proof.
intros Gr Hp Lim B1 B2 B3 B4 B5 P136 R Order Res a A.
assert(Below:w2n a+8<=w2n hp).
{ destruct A as[Bc|[Tc|[Mc|(r & b & len & I & Seg & W)]]];unfold contained_word in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Stride & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Stride b len Seg)as(_ & _ & Limit);lia. }
split;[exists hp;split;[exact Hp|split;[lia|exact Lim]]|].
change(w2n heap_limit)with scratchStart in Lim.
apply(initial_deletion_arrays s tab ok on oo oc size stride p a R Order ltac:(lia)).
intros ns N40 Low k n o c K N O C Small.
pose proof R as(keys & nodes & ord & pos & next & root & tag & cap & (O0 & Head & Lay & Rs) & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
assert(V80:gas_cell s tab 80=panSem.Word(n2w cap))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite(proj2 Ks)in K;rewrite(proj2 Ns)in N;rewrite(proj2 Os)in O;rewrite V80 in C.
injection K as <-;injection N as <-;injection O as <-;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst c.
rewrite(proj2 Ns)in N40;injection N40 as <-.
destruct Place as[(Ek & En & Eo & Ec & Hl & _)|(Sk & KE & NO & h & H & Bound & _)].
- exfalso;change(w2n heap_limit)with scratchStart in Hl;lia.
- assert(Seg0:relocated_segment s p keys(w2n ord+(cap+1)*8-w2n keys)).
{ exists tab,keys,nodes,ord,cap;split;[exact P136|split;[exact(proj2 Ks)|split;[exact(proj2 Ns)|split;[exact(proj2 Os)|split;[exact V80|split;[exact Cb|split;[exact Low|split;[reflexivity|lia]]]]]]]]. }
destruct(Res _ _ Seg0)as(Own & Mlow).
destruct A as[Bc|[Tc|[Mc|(r & b & len & I & Seg & W)]]];unfold contained_word in *;unfold seg_apart.
+ lia.
+ lia.
+ lia.
+ pose proof(proj2(proj1 Gr r I) keys _ b len Own Seg)as Ap;unfold segment_apart in Ap;lia.
Qed.


(* The active frame's own-table htab_set keeps the runtime tables once its relocated arrays are reserved. *)
End Qz1863.

Module Qz1864.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze97 Qze99 Qzf0d Qzc08 Qz670 Qzc06 Qz1321 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qz159 Qz4f Qz6a5 Qz184 Qzc09 Qz107e.
Open Scope N_scope.

Theorem reserved_tables_across_fresh_region {F}(s t:state 64 F)bs tx msg fence first hp stop owns (after:word 64->N->Prop):
(forall b len,after b len ->owns b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n stop)) ->
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->runtime_tables_owning t bs tx msg fence first after.
Proof.
intros Cover(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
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
* split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:reusable_instance_group s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready & Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide d size Segment)as(_ & _ & End).
unfold segment_apart;right;lia. }
apply(runtime_group_data_frame s t hp stop _ _ Owned (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qz1864.

Module Qz1865.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze97 Qze99 Qzf0d Qzc08 Qz670 Qzc06 Qz1321 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qz159 Qz4f Qz6a5 Qz184 Qzc09 Qz107e.
Open Scope N_scope.

Import Qz1864 Qz6aa Qzd65 Qze40 Qzc0c Qz8c5 Qzf0d Qze97 Qz1321.
(* reserved_tables_across_fresh_region with only the lookup layout cells preserved (writers that also update
   their own reserved segment, e.g. a growing frame deletion table). *)
Theorem reserved_tables_across_fresh_layout {F}(s t:state 64 F)bs tx msg fence first hp stop owns (after:word 64->N->Prop):
(forall b len,after b len ->owns b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n stop)) ->
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first after.
Proof.
intros Cover(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Write.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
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
* split;[|split;[exact Unique|intros b len O;destruct(Cover b len O)as[Old|New];[specialize(Bounds b len Old);lia|lia]]].
assert(Owned:reusable_instance_group s hp after((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Ready & Places);split;[exact Ready|].
intros b len d size Added Segment;destruct(Cover b len Added)as[Old|Fresh];[now apply Places|].
destruct Ready as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide d size Segment)as(_ & _ & End).
unfold segment_apart;right;lia. }
apply(runtime_group_data_frame s t hp stop _ _ Owned (proj1 Span) Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Qz1865.

Module Qz1866.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.

Import Qzf2.
Import Qz562 Qz561 Qz51e Qz150.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz6cd Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz6c0 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz18 Qz6c8 Qz151 Qz14e.
Import Parameters SourceSemantics.
Import Qz169 Qz155 Qz639 Qz17e Qz16b Qz1c Qz6cc.

Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.

Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.

Import Qz1273 Qz135e.
Import Qz135f Qz1362.
Import Qz1363 Qz1272.
Open Scope N_scope.
Local Opaque evaluate.

(* htab_set on a ready deletion table either keeps the array header (keys, nodes, order, capacity) or
   grows into fresh arrays between the old and new heap pointers. *)
Theorem deletion_step_segment {F}(s t:state 64 F)(tab okeys onodes oord b:word 64) ocap size stride value ret hp:
deletion_ready s tab okeys onodes oord ocap size stride ->mapped s ->heap_ptr_at s hp ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall i,List.In i [32;40;48;80] ->gas_cell t tab i=gas_cell s tab i) \/
exists ns os stop cap,2<=cap /\cap<134217728 /\gas_cell s tab 80=panSem.Word(n2w cap) /\grown_arrays t tab hp ns os stop cap stride /\
gas_cell t tab 80=panSem.Word(n2w(2*cap)).
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place) M Hp T K V Run.
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Same:forall pos' next' root' live' tag',linked_post t tab keys nodes ord pos' next' root' size stride cap live' tag' ->
forall i,List.In i [32;40;48;80] ->gas_cell t tab i=gas_cell s tab i).
{ intros pos' next' root' live' tag' Post' i I.
destruct Post as(_ & Head & (_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os) & _).
destruct Post' as(_ & Head' & (_ & _ & _ & _ & _ & _ & _ & _ & Ks' & Ns' & _ & Os') & _).
destruct I as[<-|[<-|[<-|[<-|[]]]]].
- rewrite(proj2 Ks),(proj2 Ks');reflexivity.
- rewrite(proj2 Ns),(proj2 Ns');reflexivity.
- rewrite(proj2 Os),(proj2 Os');reflexivity.
- rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))),(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl)))));reflexivity. }
destruct(N.lt_ge_cases(w2n next)cap)as[Lt|Ge].
- destruct(linked_set_step s t tab keys nodes ord pos next root b tag size stride cap value ret Post KN Mapped Shape Lt Ev Small Bsz Width M T K V Run)
as(Dt & (pos' & next' & root' & tag' & Post' & _)).
left;exact(Same _ _ _ _ _ Post').
- assert(Eq:w2n next=cap)by lia.
destruct Shape as[(N1 & _ & _)|(Rr & Np)];[lia|].
pose proof Post as(O & Head & Lay & Rs).
destruct Floor as(h & Hpg & Lo & Up).
unfold heap_ptr_at in Hp;rewrite Hp in Hpg;injection Hpg as <-.
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hp in Hpg2;injection Hpg2 as <-;lia. }
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) ltac:(lia) Small2 Bsz Width Hp Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(Dt & [Post'|(bit & root' & ns & os & hp' & Bb & Rr' & Arr & Post')]).
+ left;exact(Same _ _ _ _ _ Post').
+ right;exists ns,os,hp',cap;split;[exact C2|split;[exact Cb|]];split;[exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))|split;[exact Arr|]].
destruct Post' as(_ & Head' & _).
exact(proj2(Head' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.

Import Qz1863 Qz1865 Qzf79 Qz1377 Qz6aa Qzd65 Qze40 Qzc0c Qz8c5 Qzf0d Qze97 Qz1321 Qz6c0.

(* The active frame's own-table htab_set keeps the runtime tables with the reservation updated to the
   frame's current relocated segment (unchanged, or freshly grown). *)
Theorem active_set_reserve {F}(s t:state 64 F) bs tx msg fence first owns p tab keys nodes ord cap size stride b value ret:
runtime_tables_owning s bs tx msg fence first owns ->frame_record p ->gas_cell s p 136=panSem.Word tab ->
deletion_ready s tab keys nodes ord cap size stride ->scratch_table_order tab keys nodes ord p stride cap ->
(forall b len,relocated_segment s p b len ->owns b len /\w2n msg+176<=w2n b) ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
let after:=fun b len=>owns b len \/relocated_segment t p b len in
runtime_tables_owning t bs tx msg fence first after /\
(forall b len,relocated_segment t p b len ->after b len /\w2n msg+176<=w2n b).
Proof.
intros Rt Fr P136 R Order Res M T K V Run after.
pose proof Rt as(hp & _ & _ & _ & H & Ah & Hi & B1 & B2 & B3 & B4 & B5 & _).
destruct(setter_layout_globals s t hp ret M H Ah Hi Run)as(G & stop & Hs & As & Span).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
assert(K136:gas_cell t p 136=gas_cell s p 136).
{ unfold gas_cell;apply(deletion_step_keep s t tab keys nodes ord b _ cap size stride value ret R M T K V Run).
- change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- unfold table_apart,seg_apart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);repeat split;right;lia. }
pose proof(deletion_step_segment s t tab keys nodes ord b cap size stride value ret hp R M H T K V Run)as Cls.
assert(Cover:(forall b len,relocated_segment t p b len ->owns b len \/(w2n hp<=w2n b /\88<=w2n b /\24<=len /\w2n b+len<=w2n stop)) /\
(forall b len,relocated_segment t p b len ->w2n msg+176<=w2n b)).
{ split;intros b0 len (tab' & k & n & o & c & Q136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len);
rewrite K136,P136 in Q136;injection Q136 as <-;
(destruct Cls as[Same|(ns & os & st & c0 & C2 & Cb0 & C80s & Arr & C80t)];
[assert(Rs:relocated_segment s p k len)by(exists tab,k,n,o,c;rewrite <-!Same by(cbn;auto);auto 12);destruct(Res _ _ Rs)as(Ow & Ml)|]).
- left;exact Ow.
- destruct Arr as(A32 & A40 & A48 & L1 & L2 & L3 & L4 & _ & _ & _ & Hst).
change(gas_cell t tab 32=panSem.Word hp)in A32;change(gas_cell t tab 48=panSem.Word os)in A48.
rewrite K32 in A32;injection A32 as ->;rewrite O48 in A48;injection A48 as ->.
rewrite C80 in C80t;assert(Ec:(n2w(2*c0):word 64)=n2w c)by congruence;apply(f_equal(@w2n 64))in Ec;
rewrite !w2n_n2w,!N.mod_small in Ec by(change(dimword 64)with 18446744073709551616 in *;lia);subst c.
unfold heap_ptr_at in Hst,Hs;rewrite Hs in Hst;injection Hst as <-.
right;lia.
- exact Ml.
- destruct Arr as(A32 & _).
change(gas_cell t tab 32=panSem.Word hp)in A32;rewrite K32 in A32;injection A32 as ->;lia. }
destruct Cover as(Cover & Msg).
split.
- apply(reserved_tables_across_fresh_layout s t bs tx msg fence first hp stop owns after);
[intros b0 len[Old|New];[now left|exact(Cover b0 len New)]|exact Rt|exact H|exact Hs|exact As|exact Span
|exact(G (strlit "bs")(or_introl eq_refl))|exact(G (strlit "ts")(or_intror(or_introl eq_refl)))
|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
intros o f w Bo Fo Wo Gr a A.
destruct(layout_clear s bs tx msg fence first hp _ owns p tab keys nodes ord cap size stride Gr H Hi B1 B2 B3 B4 B5 P136 R Order Res a A)as(Al & Cl).
exact(deletion_step_low s t tab keys nodes ord b a cap size stride value ret R M T K V Run Al Cl).
- intros b0 len S;split;[right;exact S|exact(Msg b0 len S)].
Qed.
End Qz1866.

Module Qz1867.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import alignment.

Import Qzf2.
Import Qz562 Qz561 Qz51e Qz150.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz6cd Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz6c0 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz18 Qz6c8 Qz151 Qz14e.
Import Parameters SourceSemantics.
Import Qz169 Qz155 Qz639 Qz17e Qz16b Qz1c Qz6cc.

Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.

Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.

Import Qz1273 Qz135e.
Import Qz135f Qz1362.

Import Qz1363 Qz1272 Qz1866.
Import Qz1377 Qz1376 Qz136f Qz1375 Qz1374 Qz670 Qz64c Qz6c0.
Open Scope N_scope.
Local Opaque evaluate.

(* Words of a frame's relocated segment are allocated. *)
Lemma reserved_allocated {F}(s:state 64 F) p r b len a:
pair_packet s p r ->relocated_segment s p b len ->contained_word b len a ->allocated_through(w2n a+8)(globals s).
Proof.
intros(tab & ok & on & oo & oc & size & stride & P136 & R & Order & _)(tab' & k & n & o & c & Q136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len) (Lo & Hi).
rewrite P136 in Q136;injection Q136 as <-.
destruct R as(keys & nodes & ord & pos & next & root & tag & cap & (O0 & Head & Lay & Rs) & _ & _ & _ & _ & _ & _ & Cb' & _ & _ & _ & _ & _ & _ & Place).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ks & Ns & _ & Os).
rewrite(proj2 Ns)in N40;injection N40 as <-;rewrite(proj2 Os)in O48;injection O48 as <-.
rewrite(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl)))))in C80;injection C80 as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in *;lia);subst c.
destruct Place as[(_ & _ & _ & _ & Hl & _)|(_ & _ & _ & h & H & Bound & Top)].
- exfalso;change(w2n heap_limit)with scratchStart in Hl;lia.
- exists h;split;[exact H|split;[lia|exact Top]].
Qed.

(* The active frame's own-table htab_set (growing or not) keeps every suspended frame's packet, given that the
   suspended frames' relocated segments are clear of the active table's arrays. *)
Theorem active_set_keeps_tail {F}(s t:state 64 F) root stack ev rec tail tab keys nodes ord cap size stride b value ret hp:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->heap_ptr_at s hp ->
deletion_ready s tab keys nodes ord cap size stride ->scratch_table_order tab keys nodes ord ev stride cap ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->deletion_arrays_clear s tab stride a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->tail_full t tail.
Proof.
intros N Pk Hp R Order M T K V Sep Run.
destruct(deletion_step s t tab keys nodes ord b cap size stride value ret R M T K V Run)as(_ & Dom).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
apply(tail_full_reserved s t root stack ev rec tail hp N Pk Hp Dom).
- intros low A;exact(setter_keeps_frontier low s t _ M A Run I).
- intros a A;apply(deletion_step_keep s t tab keys nodes ord b a cap size stride value ret R M T K V Run).
+ destruct(nested_frame_geometry _ _ _ N)as((Fe & _) & _);pose proof Fe as(Pf & _);change(w2n heap_limit)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
+ unfold table_apart,seg_apart;repeat split;right;lia.
- intros p r b0 len In Rs a Cw.
exact(deletion_step_low s t tab keys nodes ord b a cap size stride value ret R M T K V Run
(reserved_allocated s p r b0 len a (full_pair s p r(Pk p r In)) Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.

(* The separation premise survives the same step (also across growth of the active arrays). *)
Theorem active_set_keeps_sep {F}(s t:state 64 F) root stack ev rec tail tab keys nodes ord cap size stride b value ret:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->
deletion_ready s tab keys nodes ord cap size stride ->scratch_table_order tab keys nodes ord ev stride cap ->mapped s ->
has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
(forall p r b len,List.In(p,r)tail ->relocated_segment s p b len ->forall a,contained_word b len a ->deletion_arrays_clear s tab stride a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall p r b0 len,List.In(p,r)tail ->relocated_segment t p b0 len ->forall a,contained_word b0 len a ->deletion_arrays_clear t tab stride a.
Proof.
intros N Pk R Order M T K V Sep Run p r b0 len In Rt a Cw.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct(nested_records_above _ _ _ _ _ N p r In)as(Above & Fr).
pose proof(full_pair s p r(Pk p r In))as(tab' & ok & on & oo & oc & size' & stride' & P136 & R' & Order' & _ & Rb & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct(nested_frame_geometry _ _ _ N)as((Fe0 & Gap0 & _) & _).
assert(Keep:forall x,w2n ev+280<=w2n x ->w2n x<w2n p+280 ->memory t x=memory s x).
{ intros x A B;apply(deletion_step_keep s t tab keys nodes ord b x cap size stride value ret R M T K V Run).
- destruct(nested_frame_geometry _ _ _ N)as((Fe & _) & _);pose proof Fe as(Pf & _);change(w2n heap_limit)with scratchStart;change(scratchStart<=w2n ev)in Pf;lia.
- destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
unfold table_apart,seg_apart;repeat split;right;lia. }
assert(Hdr:forall i,i<=136 ->gas_cell t tab' i=gas_cell s tab' i /\gas_cell t p i=gas_cell s p i).
{ intros i I;unfold gas_cell;split;apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:relocated_segment s p b0 len).
{ destruct Rt as(tb & k & n & o & c & Q136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(Hdr 136 ltac:(lia)))in Q136;rewrite P136 in Q136;injection Q136 as <-.
rewrite(proj1(Hdr 32 ltac:(lia)))in K32;rewrite(proj1(Hdr 40 ltac:(lia)))in N40;
rewrite(proj1(Hdr 48 ltac:(lia)))in O48;rewrite(proj1(Hdr 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(deletion_step_arrays s t tab keys nodes ord b a cap size stride value ret R M T K V Run
(reserved_allocated s p r b0 len a (full_pair s p r(Pk p r In)) Rs Cw) (Sep p r b0 len In Rs a Cw)).
Qed.

Import Qz653 Qz655 Qz135f Qz1372 Qz6f5.
(* The union loop into the active frame's own deletion table keeps every suspended packet and the separation. *)



(* The union loop into the active frame's own table keeps its own full packet. *)
Theorem union_keeps_active {F}(s t:state 64 F) ev rec tab rv:
mapped s ->frame_record ev ->has_word s(strlit "dst")tab ->gas_cell s ev 136=panSem.Word tab ->full_packet s ev rec ->
evaluate(function_body guestFn_htab_union_into,s)=(Some(panSem.Return rv),t) ->full_packet t ev rec.
Proof.
intros M Fr Dst P136 Pk Run.
set(P:=fun st:state 64 F=>full_packet st ev rec /\gas_cell st ev 136=panSem.Word tab).
enough(H:P(state_frame t))by exact(proj1 H).
refine(union_iteration_return s P (proj1 M) _ t rv Run (conj Pk P136)).
intros entry finish v At Set_ (Pe & Q136).
destruct(union_setter_arguments s entry tab(proj1 M) Dst At)as(caller & key & val & _ & T & K & V & _).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Tl:has_word entry(strlit "t")(load_table(memory entry)ev 136)).
{ unfold load_table;change(memory entry(ev+n2w 136)%w)with(gas_cell(state_frame entry)ev 136);rewrite Q136;exact T. }
pose proof(full_table_set entry finish ev rec key(Word val) v Pe Me Fr Tl K V Set_)as Pf.
split;[exact Pf|].
destruct Pf as(tab' & _ & _ & _ & _ & _ & _ & P' & _).
destruct Pe as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P0 & R0 & O0 & _).
change(gas_cell entry ev 136=panSem.Word tab)in Q136;change(gas_cell entry ev 136=panSem.Word tab0)in P0;rewrite Q136 in P0;injection P0 as E0;subst tab0.
destruct(deletion_step entry finish tab _ _ _ key _ _ _ (Word val) v R0 Me T K V Set_)as(_ & _).
pose proof O0 as(_ & _ & _ & _ & Top).
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
change(memory finish(ev+n2w 136)%w=panSem.Word tab);rewrite(deletion_step_keep entry finish tab _ _ _ key _ _ _ _ (Word val) v R0 Me T K V Set_);[exact Q136| |].
- change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(L1 & L2 & L3 & L4 & L5);lia.
- unfold table_apart,seg_apart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);pose proof O0 as(_ & A1 & A2 & A3 & A4);repeat split;right;lia.
Qed.
End Qz1867.

Module Qz1868.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Theorem live_rows_supply_descent {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
(forall s,reached Qz1e.entry_call start erase_step s ->delete_row_operands s) ->delete_body_site_bounds start.
Proof.
intros M B Rows body At;destruct(entered_delete_descent _ _ body At) as(Visit & _).
split;[intros ext s Push;assert(G:reached Qz1e.entry_call start(allocating_push ext)s) by(eapply reached_trans;[exact Visit|exact Push]);
destruct ext;[exact(extension_push_operands_from_row start s M Rows G)|exact(branch_push_operands_from_row start s M B Rows G)]|split].
- intros s n Inv Node;exact(invalidate_extent_from_rows start (delete_start body) s n (proj1 M) Visit Rows Inv Node).
- intros off s n Member Seen Node;apply(clear_sites_from_rows start s off n (proj1 M) Rows Member);[eapply reached_trans;[exact Visit|exact Seen]|exact Node].
Qed.
End Qz1868.

Module Qz1869.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qze3 Qz937 Qz921.
Import Qz19 Qz7c Qz88 Qz94f Qz949.
Definition pushes_return_rows {F} p(s:state 64 F):=forall ds ext st u,
follows_route ds p s(allocating_push ext)st ->evaluate(allocating_push ext,st)=(None,u) ->delete_row_operands u.
Definition row_exit {F}(t:state 64 F):=inactive(strlit "go")t \/delete_row_operands t.
Definition tail_exit {F} p:=forall(s t:state 64 F),inactive(strlit "go")s ->pushes_return_rows p s ->evaluate(p,s)=(None,t) ->row_exit t.
Lemma under_route {F} d p(s:state 64 F)b u:descend d p=Some b ->child_run p s b u ->pushes_return_rows p s ->pushes_return_rows b u.
Proof. intros H E P ds ext st last Path Run;apply(P (d::ds) ext st last);[exists b,u;auto|exact Run]. Qed.
Lemma exit_framed {F} p:Qz42.framed(strlit "go")p=true ->@tail_exit F p.
Proof. intros H s t Z _ E;left;unfold inactive,has_word;rewrite(framed_sound _ _ H _ _ _ E I);exact Z. Qed.
Lemma exit_push {F} ext:@tail_exit F(allocating_push ext).
Proof. intros s t _ Post E;right;apply(Post [] ext s t);[split;reflexivity|exact E]. Qed.
Lemma exit_seq {F} a b:Qz42.framed(strlit "go")a=true ->@tail_exit F b ->@tail_exit F(Seq a b).
Proof.
intros H Next s t Z Post E;destruct(seq_done _ _ _ _ E) as(u & A & B).
apply(Next u t);[unfold inactive,has_word;rewrite(framed_sound _ _ H _ _ _ A I);exact Z|
eapply(under_route seq_second (Seq a b) s b u);[reflexivity|apply seq_right_run,A|exact Post]|exact B].
Qed.
Lemma exit_if {F} g a b:@tail_exit F a ->@tail_exit F b ->@tail_exit F(If g a b).
Proof.
intros A B s t Z Post E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as [[[w]| |]|] eqn:G;try discriminate.
pose proof(branch_run g a b s w G) as Edge;destruct(negb _).
- exact(A s t Z (under_route conditional_yes (If g a b) s a s eq_refl Edge Post) E).
- exact(B s t Z (under_route conditional_no (If g a b) s b s eq_refl Edge Post) E).
Qed.
Definition row_binder (k:mlstring):=k<>strlit "go" /\k<>strlit "node" /\k<>strlit "key" /\k<>strlit "klen".
Lemma exit_leave {F} (s t:state 64 F) k:row_binder k ->row_exit t ->row_exit(leave_local s t k).
Proof.
intros(G & Nn & K & L)[Z|(live & n & key & len & floor & N & Live & Tree & Key & Len & Slice & Cap)].
- left;apply leave_word;assumption.
- right;exists live,n,key,len,floor;split;[now apply leave_word|split;[exact Live|split;[exact Tree|split;[now apply leave_word|split;[now apply leave_word|exact(conj Slice Cap)]]]]].
Qed.
Lemma exit_decl {F} k sh e q:row_binder k ->@tail_exit F q ->@tail_exit F(Dec k sh e q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|] eqn:V;[|discriminate].
destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate];destruct(evaluate(q,_)) as[r u] eqn:R;injection E as -> <-.
apply exit_leave;[exact Bind|eapply Next;[| |exact R]].
- unfold inactive,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(under_route declaration_tail (Dec k sh e q) s q _);[reflexivity|apply dec_run;eassumption|exact Post].
Qed.
Lemma exit_binding {F} k sh f args q:row_binder k ->@tail_exit F q ->@tail_exit F(DecCall k sh f args q).
Proof.
intros Bind Next s t Z Post E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate].
destruct(clock s=?0) eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|] z] eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Body;injection E as -> <-.
assert(Enter:Qz81.entry_call s f args b ls rt) by(exists vs;auto).
apply exit_leave;[exact Bind|eapply Next;[| |exact Body]].
- unfold inactive,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[exfalso;apply(proj1 Bind);congruence|exact Z].
- eapply(under_route binding_tail (DecCall k sh f args q) s q _);[reflexivity|eapply continuation_run;eassumption|exact Post].
Qed.
Theorem installed_erase_tail_exit {F}:@tail_exit F erase_tail.
Proof.
unfold erase_tail,erase_step,outer_step;cbn [first_loop function_body guestFn__mpt_delete_node_body body].
repeat first [apply exit_framed;reflexivity|exact(exit_push true)|exact(exit_push false)|apply exit_seq;[reflexivity|]|
apply exit_if|apply exit_decl;[repeat split;discriminate|]|apply exit_binding;[repeat split;discriminate|]].
Qed.
Theorem active_erase_returns_row {F}(s t:state 64 F):pushes_return_rows erase_step s ->
evaluate(erase_step,s)=(None,t) ->active_delete t ->delete_row_operands t.
Proof.
intros Post E Active;rewrite erase_reset_site in E,Post;destruct(seq_done _ _ _ _ E) as(u & Reset & Tail).
assert(Sub:pushes_return_rows erase_tail u) by(eapply(under_route seq_second (Seq (Assign Local (strlit "go") (Const(n2w 0))) erase_tail) s erase_tail u);[reflexivity|apply seq_right_run,Reset|exact Post]).
rewrite evaluate_eqn in Reset;cbn [evaluate_body eval] in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as <-|discriminate].
assert(Z:inactive(strlit "go")(set_var(strlit "go")(ValWord(n2w 0))s)) by(unfold inactive,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(installed_erase_tail_exit _ t Z Sub Tail) as[Stop|Done];[|exact Done].
destruct Active as(w & Test & NZ);unfold inactive,has_word in Stop;cbn [descent_guard run_guard eval] in Test;rewrite Stop in Test;injection Test as <-;exfalso;apply NZ;reflexivity.
Qed.
End Qz1869.

Module Qz186a.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qz94f Qze3 Qz937 Qz921.
Import Qz961 Qz964 Qz965.
Import Qz966 Qz92b Qz2d0 Qz91d.
Theorem extension_push_transfer {F}(start row st t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->reached Qz1e.entry_call start erase_step row ->delete_row_operands row ->
follows_route(push_route true)erase_step row(allocating_push true)st ->evaluate(allocating_push true,st)=(None,t) ->delete_row_operands t.
Proof.
intros M B Pairs Seen (live & node & key & len & floor & Node & Live & Closed & K & L & Slice & Ceiling) Path Run.
pose proof(lexical_reached _ _ _ _ _ _ _ Seen Path) as At.
destruct(reached_push_top start st true M At) as(parent & Top).
pose proof(reached_delete_push_arenas start st true M B Pairs At) as Arenas.
destruct(cut_dispatch row st ext_dispatch_tail _ Path) as(d & Prefix & Tail).
destruct(live_dispatch_data row d live node key len floor (path_code _ _ (proj1 M) _ _ Seen) Node Live Closed Slice Prefix)
as(Member & Nonzero & Nd & Tag & TagMem & Tree & KeySlice & _ & Vars).
destruct Tail as(p & u & [= <-] & E1 & p2 & u2 & [= <-] & E2 & p3 & u3 & [= <-] & D1 & p4 & u4 & [= <-] & D2 & p5 & u5 & [= <-] & Bind & p6 & u6 & [= <-] & Cond & _ & <-).
destruct(checked_kind_else _ _ _ _ _ 1 Tag E1 ltac:(discriminate)) as(_ & ->).
destruct(checked_kind_yes _ _ _ _ _ 2 Tag E2 ltac:(discriminate)) as(IsExt & ->).
destruct(Tree node Member) as(_ & Ext & _);rewrite TagMem,IsExt in Ext;destruct(Ext eq_refl) as(Room & _).
assert(DispatchCode:code d=guest_table).
{ unfold dispatch_path in Prefix;destruct Prefix as(b & v1 & _ & P1 & b2 & v2 & _ & P2 & b3 & v3 & _ & P3 & b4 & v4 & _ & P4 & b5 & v5 & _ & P5 & _ & <-).
exact(child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (child_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Seen) P1) P2) P3) P4) P5). }
assert(Cu:code u4=guest_table) by(exact(child_code _ _ _ _ (child_code _ _ _ _ DispatchCode D1) D2)).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ delete_extension_route Cu Bind)
as(b & ls & rt & val & z & (vs & Args & Look & Ticks) & Call & ->).
rewrite Cu in Look.
pose proof(erase_reads_sound (strlit "common_prefix_length") eq_refl vs b ls rt Look (set_locals ls(dec_clock u4)) z _ Cu Call) as Obs.
assert(Memory:memory z=memory u4) by(exact(f_equal fst Obs)).
assert(Slice4:nibble_slice u4 key len floor) by(inversion D1;subst;inversion D2;subst;exact KeySlice).
pose proof(frame_key_slice (set_locals ls(dec_clock u4)) z b _ key len floor (fun _=>False) Call Slice4
ltac:(intros a _;rewrite Memory;reflexivity) ltac:(intros a _ Bad;exact Bad)) as SliceZ.
pose proof(Vars (strlit "key") key ltac:(discriminate) ltac:(discriminate) K) as Key.
pose proof(Vars (strlit "klen") len ltac:(discriminate) ltac:(discriminate) L) as Len.
apply else_edge in Cond;[|discriminate];destruct Cond as(-> & _).
inversion D1;subst;inversion D2;subst.
repeat match goal with Sh:One=shape_of ?v |- _=>let w:=fresh "word" in
destruct(shaped_one v(eq_sym Sh)) as(w & ->);clear Sh end.
eapply(push_supplies_next_row true _ t live node key len floor parent);[exact(path_code _ _ (proj1 M) _ _ At)|exact Arenas|exact Top| |exact Member| | | |exact SliceZ|exact Ceiling| |exact Run].
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd.
- change(delete_nodes_closed(memory z)live);rewrite Memory;exact Tree.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key.
- unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Len.
- split;[do 2 eexists;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity|change(theWord(memory z node)=n2w 2);rewrite Memory;exact(eq_trans TagMem IsExt)].
Qed.
End Qz186a.

Module Qz186b.
Import Qz8ad.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze1 Qz1e Qz5 Qz3 Qz1 Qzef Qz81 Qz3b8 Qz4f9 Qz32b Qz919 Qz918 Qz916 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1c Qz42 Qz380 Qz150 Qz40 Qz337 Qz18 Qz35c Qz91c Qz91d Qz91e Qz91f Qz5f2 Qz8c.
Import lemmas.
Import Qz920 Qzb3 Qz35b Qz2d2 Qz89 Qz5f3 Qz5f4 Qz923 Qz925 Qz7e.
Import Parameters.
Import Qz926 Qz5f4 Qz31f Qz32a Qz327 Qz31b Qzb3 Qz31e.
Import Qz921 Qz922 Qz923 Qz925 Qz88a Qz924 Qz93.
Import Qz928 Qz92a Qz929 Qz44f Qz41a Qz378 Qz416 Qz414 Qz932 Qz933 Qz930 Qz425 Qz4a Qz3ab Qz934 Qz927.
Import Parameters.
Import Qz937 Qz925 Qz923 Qz938 Qz93b Qz930 Qz93e Qz93f Qz5f4 Qz63 Qz65 Qz40 Qz42 Qz92c Qz91b Qz76 Qz44c.
Import Qz940 Qz5f1 Qz35c Qz939 Qz5dd Qz360 Qz5ec Qz5ed Qz3a2 Qz50 Qz368 Qzc3.

Import Qz942 Qz941 Qz943 Qz91c Qz91e Qz91b Qz3b8 Qz913 Qzb3.
Import Qz944 Qz51.
Import Qz31f Qz318 Qz32a Qzc Qzef Qz327 Qz93f.
Import Qz945 Qz946 Qz947 Qz94b Qz94d Qz94e Qz94a Qze3 Qz937 Qz921.
Import Qz961 Qz964 Qz965.
Import Qz94f Qz15d7 Qz1869 Qz186a Qz966.
Theorem reached_row_continuation {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->row_continuation start.
Proof.
intros M Base Pairs row t Seen Inputs Run On;eapply(active_erase_returns_row row t);[|exact Run|exact On].
intros ds ext st u Path Push;pose proof(followed_push_path ds ext row st Path) as ->.
destruct ext;[exact(extension_push_transfer start row st u M Base Pairs Seen Inputs Path Push)|
exact(branch_push_transfer start row st u M Base Pairs Seen Inputs Path Push)].
Qed.
Theorem published_trees_supply_rows {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
checked_live_saved_pairs start ->(forall s,reached Qz1e.entry_call start setter_body s ->setter_published_tree s) ->
forall row,reached Qz1e.entry_call start erase_step row ->delete_row_operands row.
Proof.
intros M B Pairs Trees row At;exact(reached_delete_row_operands start row M B Trees (reached_row_continuation start M B Pairs) At).
Qed.
End Qz186b.

Module Qz186c.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import words.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz7f Qzc Qz80 Qz81 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qz3e0 Qzcb Qz107 Qz147 Qzb5.
Import Qz60b Qz3ce.
Lemma priced_spill_loop {F} root (start s:state 64 F) price cap:
(driver_active s ->exists n,gas_potential s n /\ n<=cap) ->
spill_transitions root start ->reached_budget root start frame_iteration price ->
reached root start frame_loop s ->mapped s ->Qzcb.work_at s frame_loop (4+(4+price)*cap).
Proof.
intros Initial Pay Row Site M r t k E NT W.
assert(Entry:exists j,spill_invariant root start s j /\ j<=cap).
{ destruct(classical_dec(driver_active s)) as [On|Off].
- destruct(Initial On) as (n & Bal & Bound);exists n;split;[split;[exact Site|split;[exact M|right;exact Bal]]|exact Bound].
- exists 0;split;[split;[exact Site|split;[exact M|left;auto]]|lia]. }
destruct Entry as (j & Inv & Bound);eapply N.le_trans with (m:=4+(4+price)*j);[|nia].
refine(ranked_fine_work statement_steps frame_guard frame_iteration (spill_invariant root start) price _ j s r t Inv E NT k W).
intros a n v res u (Here & Map & Info) Guard NZ Fuel Run Good.
assert(On:driver_active a) by(exists v;auto).
destruct Info as [(Off & _)|Bal];[contradiction|];pose proof(potential_positive a n Bal) as Positive.
split.
- intros h H;apply(Row (dec_clock a) res u h);try assumption.
eapply reached_child;[exact Here|eapply while_body_run;[exact Guard|exact NZ|lia]].
- destruct res as [res|];[destruct res|];try solve[lia|exfalso;exact(frame_iteration_flow _ _ _ Run)].
assert(Next:reached root start frame_loop u) by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Run|auto]]).
pose proof(mapped_preserved _ _ _ _ Run Map) as Mu.
destruct(classical_dec(driver_active u)) as [Active|Off].
+ destruct(Pay _ _ _ Here Map On ltac:(lia) Bal Run Active) as (h & B & Less).
exists h;split;[exact Less|split;[exact Next|split;[exact Mu|right;exact B]]].
+ exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Import Qzcb Qz107 Qz147 Qzb5.
Theorem priced_spill_run_frames_from_transitions {F} root (start:state 64 F) price cap:
spill_transitions root start ->(forall s,reached root start(function_body guestFn_run_frames)s ->mapped s ->exists n,gas_potential s n /\n<=cap) ->reached_budget root start frame_iteration price ->
reached_budget root start (function_body guestFn_run_frames)(9+(4+price)*cap).
Proof.
intros Steps Initial Row s r t k Site M E NT W.
change(9+(4+price)*cap) with (9+(4+price)*cap).
replace(9+(4+price)*cap) with (2+(1+((4+(4+price)*cap)+2))) by lia.
apply(fine_decl_at (strlit "go") One (panLang.Const(n2w 1)) (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) s t r k _);[|exact E|exact NT|exact W].
intros v [= <-] u o h Run Good Work;refine(seq_after_work _ frame_loop _ (4+(4+price)*cap) 2 _ _ o u h Run Good Work).
- apply(priced_spill_loop root start _ price cap);[intro;destruct(Initial _ Site M) as(n & Pot & Bound);exists n;split;[exact(potential_memory s (set_var(strlit "go")(ValWord(n2w 1)) s) n eq_refl eq_refl Pot)|exact Bound]|exact Steps|exact Row| |exact M].
eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;reflexivity]|apply seq_left_run].
- intros mid _ res z n _ _ H;rewrite Qz11.source_work_unfold in H;injection H as <-;reflexivity.
Qed.
End Qz186c.

Module Qz186d.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Import Qz85c Qz85f Qz6eb Qz6e7 Qz51e.
Import Qzd4 Qzf Qz14c Qz14d Qz14a Qz6e1 Qz6ef Qz6ed Qz520 Qz8c Qz67 Qz85e.
Import words.

Import Qz868 Qz150 Qz10 Qzc Qz869 Qzb5 Qzb6.
Import Qz1b4 Qz5d8 Qz6f6 Qz86a Qz6f5 Qz1bd Qz3cb Qz741 Qz74a Qz752 Qz759 Qz3d2 Qz3d1 Qz749 Qz3b9 Qz3e1 Qz89c.
Import Parameters.
Import Qz89d.
Import Qz394 Qz6df Qz6db Qz6dd Qz6da Qz3a7 Qz6de Qz6d9 Qz396 Qz85b Qz336 Qze1 Qz5f6.
Import Qz89e Qz89f Qz8a0.
Import Qz8a7.
Import Qz8a8 Qz186c Qz60b Qz725 Qz721.
Definition word_driver:=9+(4+ordered_row)*word_root_cap.
Definition word_message_quote:=normal_lookup(message_table_at word_driver)(strlit "process_message_call").
Definition word_message:=Eval vm_compute in match word_message_quote with Some n=>n|None=>0 end.


Definition word_transaction_quote:=transaction_cost word_message incorporation_work.
Definition word_transaction:=Eval vm_compute in match word_transaction_quote with Some n=>n|None=>0 end.
End Qz186d.

Module Qz186e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3dd Qz3db Qz3dc Qz81 Qz54 Qz55 Qz5 Qz3 Qz40 Qz473 Qze0 Qz4d Qzf0.

Open Scope N_scope.

Local Abbreviation start_body := (function_body guestFn_frame_start).
Local Definition prologue_call:prog 64:=
Call(Some(Some(Local,strlit "done"),Some(strlit "EvmErr",(strlit "err",startup_catch))))
(strlit "frame_prologue") [].
Local Example start_body_shape:
start_body=Dec(strlit "err")One(Const(n2w 0))
(Dec(strlit "done")One(Const(n2w 0))(Seq prologue_call startup_tail)).
Proof. reflexivity. Qed.

Local Example prologue_decl:
FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.

Definition frame_start_prologue_entry {F}(s:state 64 F):state 64 F:=
set_locals FEMPTY(dec_clock s).

Theorem frame_start_reaches_prologue {F}(s:state 64 F):
code s=guest_table ->clock s<>0 ->
reached start_body s prologue(frame_start_prologue_entry s).
Proof.
intros Code Tick.
set(bound:=set_var(strlit "err")(ValWord(n2w 0))s).
set(at_call:=set_var(strlit "done")(ValWord(n2w 0))bound).
unfold frame_start_prologue_entry.
change(set_locals FEMPTY(dec_clock s))with(set_locals FEMPTY(dec_clock at_call)).
assert(Enter:Qz81.entry_call at_call(strlit "frame_prologue")[]prologue FEMPTY One).
{ exists [];split;[reflexivity|split;[|exact Tick]].
unfold lookup_code;change(code at_call)with(code s);rewrite Code,prologue_decl.
lazymatch goal with |-context[bool_decide ?P]=>
assert(Shape:bool_decide P=true)by(apply bool_decide_spec;constructor)
end;rewrite Shape;reflexivity. }
refine(reached_child _ _ prologue_call at_call _ _ _ (called_run _ _ _ _ _ _ _ Enter)).
refine(reached_child _ _ (Seq prologue_call startup_tail) at_call _ _ _
(seq_left_run _ _ _)).
refine(reached_child _ _ (Dec(strlit "done")One(Const(n2w 0))(Seq prologue_call startup_tail))
bound _ _ _ _);[|eapply dec_run;reflexivity].
rewrite start_body_shape.
refine(reached_child _ _ _ s _ _ (reached_root _ _) _).
eapply dec_run;reflexivity.
Qed.

Theorem reached_frame_start_path {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\
reached (function_body guestFn_frame_start) s prologue entry /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\memory_globals before=memory_globals z) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st) in B2 end.
cbn [evaluate_body extra.OPT_MMAP] in B2;unfold lookup_code in B2;cbn [set_var set_locals code] in B2.
assert(Fn:FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One))) by (vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0) eqn:Tick in B2;[discriminate B2|].
apply N.eqb_neq in Tick.
change(clock s<>0)in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
assert(At:reached (function_body guestFn_frame_start) s prologue entry).
{ exact(frame_start_reaches_prologue s C Tick). }
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact At|split;[left;exists v;auto|auto]]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact At|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.
End Qz186e.

Module Qz186f.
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
Import SourceSemantics Parameters.
Import Qz23 Qz173.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz3de Qz327 Qz60a Qz469.
Import Qz60e Qz611 Qz4e8.
Import Qz717 Qz186e.

Theorem reached_frame_start_mapped_root {F}(s t:state 64 F) ev rec ret:
mapped s ->empty_word s ->w2n rec+104<=w2n ev ->handler_frame_cells ev ->
(forall entry z r,reached (function_body guestFn_frame_start) s prologue entry ->
state_frame entry=state_frame s ->prologue_exit r ->evaluate(prologue,entry)=(r,z) ->singleton_root z ev rec) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->singleton_root t ev rec.
Proof.
intros M Em Gap Cells Pro Run;destruct(reached_frame_start_path _ _ _ (proj1 M) Run) as(en & z & before & last & Entry & C & At & Path & Tail & End).
apply(singleton_root_frame last t _ _ End), (startup_tail_root before last _ _ ret);[|exact Tail].
destruct Path as[(value & Body & Eq)|(exn & handler & Body & Err & Eq & Hcode & Catch)].
- exact(singleton_root_frame z before _ _ Eq (Pro en z (Some(panSem.Return value)) At Entry Logic.I Body)).
- pose proof(Pro en z (Some(Exception(strlit "EvmErr")exn)) At Entry eq_refl Body) as Credit.
destruct(caught_handler_body handler before exn Hcode Err Catch) as(err & ls & u & rv & _ & Local & Hand & Res).
set(st:=set_locals ls(dec_clock handler)) in Hand;assert(Hst:state_frame st=state_frame z) by exact Eq.
assert(Men:mapped en) by(split;[exact C|change(memaddrs(state_frame en)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Entry;exact(proj2 M)]).
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Body Men).
assert(Mst:mapped st) by(split;[exact Hcode|change(memaddrs(state_frame st)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Hst;exact(proj2 Mz)]).
assert(Een:empty_word en) by(change(empty_word(state_frame en));rewrite Entry;exact Em).
assert(Ez:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") Een Body).
assert(Est:empty_word st) by(change(empty_word(state_frame st));rewrite Hst;exact Ez).
apply(singleton_root_frame u before _ _ (f_equal (@memory_globals F) Res)).
exact(mapped_handler_root st u ev rec err rv Mst Est (singleton_root_frame z st _ _ (f_equal (@memory_globals F) Hst) Credit) Gap Cells Local Hand).
Qed.

Import Qz123e Qze3 Qzde.

Local Lemma start_call_has_clock {F}(x y:state 64 F):
evaluate(Qz321.start_call,x)=(None,y) ->clock x<>0.
Proof.
intros Run Zero;rewrite evaluate_eqn in Run;cbn[Qz321.start_call evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[body[ls sh]]|]in Run;[|discriminate Run].
rewrite Zero in Run;discriminate Run.
Qed.




Import Qz630.

Lemma reached_subrun_clock {F} root (start:state 64 F) p s r t outcome last:
reached root start p s ->evaluate(root,start)=(r,t) ->
evaluate(p,s)=(outcome,last) ->clock t<=clock last.
Proof.
intros Path Root Run.
assert(Bound:clock(snd(evaluate(root,start)))<=clock(snd(evaluate(p,s)))).
{ clear Root Run;induction Path;[reflexivity|].
exact(N.le_trans _ _ _ IHPath(child_exit_clock _ _ _ _ H)). }
rewrite Root,Run in Bound;exact Bound.
Qed.

Theorem reached_launch_with_returning_prologue input ctxt s0 k x y(s:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call(set_clock k s0)process_launch_tail x ->
evaluate(Qz321.start_call,x)=(None,y) ->memory_globals s=memory_globals y ->
(exists ev rec,singleton_root x ev rec /\w2n rec+104<=w2n ev /\handler_frame_cells ev /\
frame_record ev /\scratchStart<=w2n rec) ->
(forall en fin outcome ev rec,
reached Qz1e.entry_call (set_clock k s0) prologue en ->
state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(outcome,fin) ->
prologue_exit outcome ->clock y<=clock fin ->singleton_root fin ev rec) ->
root_structure s.
Proof.
intros D At Call End Prep Tags;set(start:=set_clock k s0)in *.
assert(Code:code start=guest_table)by(change(code s0=guest_table);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped x).
{ split;[exact(path_code _ _ Code _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(declaration_domain _ _ _ D)]. }
pose proof(installed_frame_words input ctxt s0 k Qz1e.entry_call process_launch_tail x
(strlit "evm_empty")D At(or_introl eq_refl))as Em.
destruct Prep as(ev & rec & Root & Gap & Cells & Record & Floor).
pose proof(start_call_has_clock x y Call)as Tick.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)
as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & ->).
assert(Declaration:FLOOKUP guest_table(strlit "frame_start")=
Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 M)Declaration L)as ->.
assert(En:Qz81.entry_call x(strlit "frame_start")[](function_body guestFn_frame_start)ls sh).
{ exists [];exact(conj eq_refl(conj L Tick)). }
assert(Act:reached Qz1e.entry_call start (function_body guestFn_frame_start)(set_locals ls(dec_clock x))).
{ refine(reached_child _ _ Qz321.start_call x _ _ _
(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
exists ev,rec;apply(singleton_root_frame z s ev rec End).
apply(reached_frame_start_mapped_root (set_locals ls(dec_clock x)) z ev rec ret M Em Gap Cells);
[|exact Body].
intros entry fin r Inside Frame Outcome Run.
assert(Fx:state_frame entry=state_frame x)by exact Frame.
pose proof(reached_trans _ _ _ _ _ _ Act Inside)as Real.
assert(Time:clock z<=clock fin).
{ exact(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Body Run). }
exact(Tags entry fin r ev rec Real Fx Root Record Floor Gap Run Outcome Time).
Qed.
End Qz186f.

Module Qz1870.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz326 Qz31b Qz31f Qz1da Qze1 Qz31e Qz81 Qz327 Qz321 Qz5 Qz1e Qz55.

Open Scope N_scope.

Theorem timed_driver_startup_cutoff {F}(start en:state 64 F):code start=guest_table ->
reached Qz1e.entry_call start driver_body en ->
exists x y,clock en<clock x /\clock en+1<=clock y /\reached Qz1e.entry_call start process_launch_tail x /\evaluate(start_call,x)=(None,y) /\
memory_globals en=memory_globals y.
Proof.
intros Code R;destruct driver_origins_checked as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz1e.entry_call start en driver_body Code eq_refl eq_refl R eq_refl) as(p & u & At & Edge & [Bad|(f & args & ls & rt & N & Call & Enter & ->)]);[discriminate Bad|].
assert(Tick:clock u<>0) by(destruct Enter as(vs & A & L & T);exact T).
unfold driver_named in N;apply bool_decide_spec in N;subst f.
assert(I:invokes_driver p=true).
{ destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> _];reflexivity. }
destruct(reached_incoming _ _ _ D1 P1 Qz1e.entry_call start u p Code eq_refl eq_refl At I) as(q & v & Prev & Link & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
apply driver_tail_exact in T;subst q.
assert(S:u=v).
{ unfold driver_tail in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(reached_incoming _ _ _ D2 P2 Qz1e.entry_call start v driver_tail Code eq_refl eq_refl Prev eq_refl) as(q & x & Init & Before & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as Earlier.
apply start_tail_exact in T;subst q;unfold process_launch_tail in Before;inversion Before;subst.
exists x,v;split;[change(clock v-1<clock x);lia|].
split;[change(clock v-1+1<=clock v);lia|].
split;[exact Init|split;[assumption|reflexivity]].
Qed.
End Qz1870.

Module Qz1871.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz186f Qz771 Qz60b Qz32b Qz321 Qz1a9 Qz327 Qz1e Qz81 Qz5 Qz3 Qzde Qz60e Qz2c2 Qz4e8 Qz326 Qz123e Qz54 Qz3dc Qz3e2 Qz1870.

Open Scope N_scope.







Theorem timed_launch_with_returning_prologue input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
(forall x,lower<=clock x ->reached Qz1e.entry_call start process_launch_tail x ->
exists ev rec,singleton_root x ev rec /\w2n rec+104<=w2n ev /\handler_frame_cells ev /\
frame_record ev /\scratchStart<=w2n rec) ->
(forall x en fin outcome ev rec,
lower<=clock x ->reached Qz1e.entry_call start process_launch_tail x ->
reached Qz1e.entry_call start prologue en ->state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
evaluate(prologue,en)=(outcome,fin) ->prologue_exit outcome ->lower<=clock fin ->
singleton_root fin ev rec) ->
forall s,lower<=clock s+1 ->reached Qz1e.entry_call start driver_body s ->root_structure s.
Proof.
intros D start Prepared Prologue s Cutoff At.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(timed_driver_startup_cutoff start s Code At)as(x & y & Before & After & Origin & Call & Same).
assert(Low:lower<=clock x)by lia.
exact(reached_launch_with_returning_prologue input ctxt s0 k x y s D Origin Call Same
(Prepared x Low Origin)
(fun en fin outcome ev rec P E R Fm S G Run End Time=>
Prologue x en fin outcome ev rec Low Origin P E R Fm S G Run End ltac:(lia))).
Qed.
End Qz1871.

Module Qz1872.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz326 Qzde Qz5d5 Qz3dc Qz54 Qz81 Qz321 Qz3e2 Qz60b Qz1e Qz1871 Qz60e.

Open Scope N_scope.

Definition timed_root_structure {F}(start:state 64 F):Prop:=
forall lower,unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
forall s,lower<=clock s+1 ->reached Qz1e.entry_call start driver_body s ->root_structure s.

Definition returning_prologue_roots {F}(start:state 64 F):Prop:=
forall lower,unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
forall launch en fin outcome ev rec,
lower<=clock launch ->reached Qz1e.entry_call start process_launch_tail launch ->
reached Qz1e.entry_call start prologue en ->state_frame en=state_frame launch ->
singleton_root launch ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(outcome,fin) ->prologue_exit outcome ->
lower<=clock fin ->singleton_root fin ev rec.
End Qz1872.

Module Qz1873.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Import Qz85c Qz85f Qz6eb Qz6e7 Qz51e.
Import Qzd4 Qzf Qz14c Qz14d Qz14a Qz6e1 Qz6ef Qz6ed Qz520 Qz8c Qz67 Qz85e.
Import words.

Import Qz868 Qz150 Qz10 Qzc Qz869 Qzb5 Qzb6.
Import Qz1b4 Qz5d8 Qz6f6 Qz86a Qz6f5 Qz1bd Qz3cb Qz741 Qz74a Qz752 Qz759 Qz3d2 Qz3d1 Qz749 Qz3b9 Qz3e1 Qz89c.
Import Parameters.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Import Qz85c Qz85f Qz6eb Qz6e7 Qz51e.
Import Qzd4 Qzf Qz14c Qz14d Qz14a Qz6e1 Qz6ef Qz6ed Qz520 Qz8c Qz67 Qz85e.
Import words.

Import Qz868 Qz150 Qz10 Qzc Qz869 Qzb5 Qzb6.
Import Qz1b4 Qz5d8 Qz6f6 Qz86a Qz6f5 Qz1bd Qz3cb Qz741 Qz74a Qz752 Qz759 Qz3d2 Qz3d1 Qz749 Qz3b9 Qz3e1 Qz89c.
Import Parameters.

Import Qz394 Qz6df Qz6db Qz6dd Qz6da Qz3a7 Qz6de Qz6d9 Qz396 Qz85b Qz336 Qze1 Qz5f6.
Import Qz89e Qz89f Qz8a0.
Import Qz8a7.
Import Qz8a8 Qz5d8 Qz45b Qz458.
Import Qz5f7.
Import Qz8ad Qz6e7.
Import Qz94a.
Import Qz94d.
Import Qz944 Qz1868 Qzb3.
Import Qz186b Qz937.
Import Qz14ef Qz978.

Import Qz9e4.
Import Qz921 Qz9da Qz9fc Qz9ff Qz973 Qz9b4 Qza06 Qz9b3 Qz9b5 Qz97b.
Import Qz186d Qz60b.
Import Qz469 Qz6f8 Qz5d5.
Import Qz316 Qz330 Qz6f9 Qz323 Qz89d Qz741 Qz759 Qz86a Qz1bd Qz74a Qz6f6.
Definition output_pair_checks {F}(start:state 64 F):=forall tag s,
(tag=system_pair \/tag=transaction_pair) ->reached Qz1e.entry_call start(scratch_restore tag)s ->
unpaired_releases_from Qz1e.entry_call start(clock s+1) ->saved_pair_words Qz1e.entry_call start(clock s+1) ->
pair_words_check tag s=true.


Import Qz450 Qz1872.
End Qz1873.

Module Qz1874.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 ProtectedGlobal Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz2f2 Qz319.
Import Qze3 Qz455 Qz456 Qz458 Qz459 Qz313 Qz2f4 Qz2dc Qz2e0 Qz2ef Qz2df Qz17c.
Import Qz45a Qz45b Qz45f Qz45c Qz31b Qz454.
Local Opaque guestAst guest_table evaluate.
Import Qz3e6 Qz3e7 Qz3e5 Qze1.
Import Qz460 Qz325 Qz323 Qz316 Qz314 Qz324 Qz40 Qzd4.
Import alignment.
Import Parameters.
Import Qz461.
Import Qz5f7 Qz5d5 Qz6f8 Qz330 Qz6df Qz6e0.

Import Qz463 Qz6f9 Qz60b Qz326 Qz466 Qz469 Qz31b Qz465 Qz8ad Qz23 Qz450 Qz3e1.
Import SourceSemantics.

Import Qz6f6 Qz3c3 Qz6f5.
Definition timed_driver_meter {F}(start:state 64 F):=forall lower,
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
forall s,lower<=clock s+1 -> reached Qz1e.entry_call start driver_body s ->exists n,reflected_potential 1 s=Some n.
Lemma singleton_meter_structure {F}(s:state 64 F)n:reflected_potential 1 s=Some n ->root_structure s.
Proof.
unfold reflected_potential,active_pointer;intro H.
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]| | ]|]eqn:E;try discriminate H;
destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate H.
cbn [read_frames] in H;destruct(bool_decide(load_table(memory s)rec 16=n2w 0))eqn:K;try discriminate H.
apply bool_decide_spec in K;exists ev,rec;split;[exact E|split;[exact R|]].
unfold gas_cell;rewrite <-K;apply loaded_word.
Qed.



Import Qz1873.
End Qz1874.

Module Qz1875.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz17c Qz3e4 Qz479 Qz60c Qz1068 Qz318 Qz473 Qz477 Qz55 Qz54 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz31e Qz150a Qz173 Qz2c Qz1 Qz2ac Qz1a9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.






Definition cont_stable:=keeps_key(strlit "cur_cont")leaves_active.
Fixpoint open_callee (fuel:nat) f:bool:=
if bool_decide(f=strlit "frame_open") then true else if leaves_active f then true else
match fuel with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (b,_))=>invariant_check cont_stable(open_callee d)b|None=>false end end.




Definition opened_record {F} root(start:state 64 F) rec:=exists en t v,
reached root start(function_body guestFn_frame_open)en /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return v),t) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).

Section Origins.
Context {F:Type}(root:prog 64)(start:state 64 F)(rec:word 64).
Hypothesis Code:code start=guest_table.
Let P(s:state 64 F):=FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->opened_record root start rec.













End Origins.

Import extra.
Import Qz475.
End Qz1875.

Module Qz1876.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz17c Qz3e4 Qz479 Qz60c Qz1068 Qz318 Qz473 Qz477 Qz55 Qz54 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz31e Qz150a Qz173 Qz2c Qz1 Qz2ac Qz1a9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1875 Qze76 Qz325 Qz46c Qz1b3.
Local Abbreviation previous_operand:=(panLang.Load One(increment(strlit "rec")(n2w 8)) :exp 64).
Definition pop_origin {F} root(start:state 64 F) rec:=exists en,
reached root start finish_pop_cont en /\eval en previous_operand=Some(ValWord rec).
Import asm.
Import Qz329.
Definition pop_assignment (p:prog 64):=match p with
|Assign Global k(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c]))=>
bool_decide(k=strlit "cur_cont") && bool_decide(r=strlit "rec") && bool_decide(c=n2w 8)
|_=>false end.


Definition pop_leaf p:=cont_stable p || pop_assignment p.
End Qz1876.

Module Qz1877.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz17c Qz3e4 Qz479 Qz60c Qz1068 Qz318 Qz473 Qz477 Qz55 Qz54 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz31e Qz150a Qz173 Qz2c Qz1 Qz2ac Qz1a9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1875 Qze76 Qz325 Qz46c Qz1b3.
Import Qz1876 Qzf4d Qzf4c Qz467 Qz3b8 Qz1238 Qz148 Qz330 Qzd4 Qz40 Qz1c7 Qz2dd Qz1a9 Qz1b0 Qz8c.













Import Qz46d Qz46b Qz46a Qz44a Qz1af Qz1bd Qz1b4 Qz8b1.
Lemma finish_entry_current_key {F}(s fin:state 64 F) key:
(key=strlit "ev" \/key=strlit "cur_cont") ->
code s=guest_table ->reached frame_iteration s Qz325.finish_body fin ->
FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select))s Qz325.finish_body fin) in Inside.
destruct(reach_first _ _ _ _ Inside) as [(Bad & _)|(q & en & Edge & More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s (panLang.Const _) =Some _ |- _=>injection R as <- end.
change(reached(Seq frame_step_select frame_finish_select)(before_selection s) Qz325.finish_body fin) in More.
destruct(reach_first _ _ _ _ More) as [(Bad & _)|(q & v & Next & Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _ (frame_step_no_finish (before_selection s) fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(selection_before_finish _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected) C).
destruct(cleanup_reaches_epilogue mid fin Cm Tail)as(ep & Run & Child).
pose proof(f_equal snd(choose_child_data ep fin (eq_trans(evaluate_code_invariant _ _ _ _ Run) Cm) Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ destruct Key as[->| ->];[exact(run_keeps_key _ _ (proj1 active_writer_table)(epilogue_call,mid) Cm eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 active_writer_table)(epilogue_call,mid) Cm eq_refl _ _ Run)]. }
rewrite Same.
change(FLOOKUP(globals(state_frame mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
Lemma finish_entry_current_record {F}(s fin:state 64 F):
code s=guest_table ->reached frame_iteration s Qz325.finish_body fin ->
FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof. apply finish_entry_current_key;auto. Qed.

Import Qzf51 Qz17b Qz17a.
End Qz1877.

Module Qz1878.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qz876 Qzc74.
Local Opaque functions keeps_key Qz17c.entry_ok after_fork_routine forallb.
Import Qzcc9 Qz8e9 Qz8e8 Qzab6.
Import Qzd13 Qz8f3 Qz44f.
Import Qz8d7.
Local Definition witness_tail(p:prog 64):bool:=match p with
|DecCall k _ f _ (panLang.Return (Var Local x))=>bool_decide(k=strlit "a" /\f=strlit "ws_get_account_optional" /\x=k)
|_=>false end.
Definition before_witness_read:=outside_names(map strlit ["get_pre_tx_account";"idx_start_account";"incorporate_tx_into_block";"update_builder_from_tx";"account_deployable";"account_exists";"account_exists_and_is_empty";"calculate_delegation_cost";"check_transaction";"clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"execute_block";"ext_code_of";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"get_account";"get_account_optional";"get_pre_state_account";"get_pre_state_account_optional";"increment_nonce";"is_account_alive";"move_ether";"op_balance";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"op_selfbalance";"op_selfdestruct";"op_sstore";"op_staticcall";"prepare_dispatch";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_account_balance";"set_code";"set_delegation";"set_storage";"start_child";"validate_authorization_checks"]).
Example witness_after_init_checked:
forallb(cut_entry tail_marker witness_tail before_witness_read)(functions guestAst)=true /\
before_cut tail_marker witness_tail before_witness_read Qz1e.entry_call=true /\
before_cut tail_marker witness_tail before_witness_read after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_witness_workspace_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read sys ->
reached after_block_read sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)nibble_key=Some(ValWord ptr) /\w2n ptr+64<=w2n bs /\w2n sponge_frontier<=w2n bs.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct witness_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & H & Hi & owner & tab & B' & Slot & Floor & _);rewrite B in B';injection B' as <-.
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.
End Qz1878.

Module Qz1879.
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
Import Qzaaa.
Import Qzaac.
Import Qzaae Qzaaf.
Import Qzcf7 Qzcf8 Qzcf9 Qzab0.
Import Qzab4.
Import Qzcfa Qz874 Qz873 Qz8d6 Qzcfd Qzf7 Qz1c7 Qzbcf Qzcfc Qzd01 Qzd0e Qzcf5.
Import Qz8e9 Qzd14 Qzcee Qz8d7 Qzab3 Qz378.
Import Qz330 Qzae5 Qze0 Qzbcc Qzd10 Qz318.
Section BeforeTarget.
Variable key:mlstring.
Variables (allow:funname->bool)(mark:prog 64->bool).
Hypothesis Closed:forallb(Qz17c.entry_ok key allow)(functions guestAst)=true.
Fixpoint prefix_keeps_key(p:prog 64):bool:=if mark p then true else match p with
|Dec _ _ _ q=>prefix_keeps_key q
|Seq a q=>keeps_key key allow a &&prefix_keeps_key q
|DecCall _ _ f _ q=>allow f &&prefix_keeps_key q
|_=>false end.
Lemma caller_prefix_key {F} goal (u:state 64 F)p s:
caller_path mark goal u p s ->code s=guest_table ->prefix_keeps_key p=true ->
FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros Path;induction Path;intros C Safe;[reflexivity| | |].
- cbn[prefix_keeps_key]in Safe;rewrite H in Safe;exact(IHPath C Safe).
- cbn[prefix_keeps_key]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H0);exact C).
rewrite(IHPath Cm B);exact(run_keeps_key key allow Closed (a,s) C A _ _ H0).
- cbn[prefix_keeps_key]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Cm B);change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
exact(run_keeps_key key allow Closed (pc,set_locals ls(dec_clock s)) C (allowed_callee key allow Closed _ _ _ _ _ _ C H0 A) _ _ H1).
Qed.
End BeforeTarget.
Definition predecode_names:=Eval vm_compute in grow_preparation 14 [strlit "ws_account_leaf";strlit "alloc"].
Definition predecode_member f:=existsb(fun g=>bool_decide(f=g))predecode_names.
Definition ws_optional:=function_body guestFn_ws_get_account_optional.
Example predecode_key_checks:
forallb(Qz17c.entry_ok(strlit "scratch_ptr")predecode_member)(functions guestAst)=true /\
prefix_keeps_key(strlit "scratch_ptr")predecode_member decode_seq_mark ws_optional=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition below_wrapper f:=ws_member f &&negb(bool_decide(f=strlit "ws_get_account_optional")).
Example decoder_spine_checks:
forallb(excluded_entry decode_seq_mark below_wrapper)(functions guestAst)=true /\
checked_spine decode_seq_mark below_wrapper ws_optional=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma witness_decoder_scratch_pointer {F}(s u:state 64 F):
code s=guest_table ->reached after_block_read s decode_call u ->
FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(witness_sole_parent decode_site decode_seq s u decode_call (proj1 decode_sources) eq_refl eq_refl eq_refl C At eq_refl)as(m & Visit & Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & v & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))))s q v)in Edge.
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(ws_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
exact(caller_prefix_key _ _ _ (proj1 predecode_key_checks) _ _ _ _ (spine_caller_path _ _ (proj1 decoder_spine_checks) _ (proj2 decoder_spine_checks) (set_locals ls(dec_clock s)) m decode_seq C Tail eq_refl) C (proj2 predecode_key_checks)).
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & z & Bad & _)];[discriminate Bad|inversion Bad].
Qed.
End Qz1879.

Module Qz187a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzab2 Qz8d7 Qzab1 Qz318 Qz378 Qz473 Qz7 Qz414 Qz416 Qz18 Qz67 Qz621 Qze1 Qz31e Qz81 Qz491 Qz5 Qz1e Qz697 Qz44f Qze3.

Open Scope N_scope.

Example only_witness_hash:excludes_site other_dispatch_hash dispatch_member after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached after_block_read en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_dispatch_hash) _ _ _ _ C only_witness_hash At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.

Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem witness_hash_invocation_frame {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start after_block_read en ->
reached after_block_read en p s ->calls_here p(strlit "keccak256")args ->Qz81.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(witness_hash_site en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
pose proof(marked_left_source _ _ _ _ _ _ (proj1 hash_sources) eq_refl (proj1 M) All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr") in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 6 _ hash_avoids_evm_error _ _ _ _ L (set_locals ls(dec_clock s)) t ex C Run). }
destruct(account_hash_destination start s M Base All)as(out & Out & Fit).
destruct(source_account_hash_workspace start s account_hash M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n sponge_frontier<=scratchStart) by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64) by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)account_hash_args=Some vs)in A;cbn[account_hash_args extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End Qz187a.

Module Qz187b.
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
Import Qzbcc Qz8d7 Qz17c Qzbcf Qzab1 Qz450 Qz23 Qz378 Qzd01 Qzcfc Qz18 Qzab4 Qz8e9 Qz5d5 Qz1879 Qze1 Qz630 Qz31e Qz81 Qze3 Qz5 Qz159 Qz473 Qzcf5 Qz1e Qz173 Qzcee Qzd12 Qz187a Qz4f Qzd14.

Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Theorem reached_witness_high_cell input ctxt s0 k st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start after_block_read st ->
scratchStart<=w2n addr ->heap_ptr_at st base ->w2n base<=w2n heap_limit ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
apply(witness_word_kept st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+ refine(witness_hash_invocation_frame start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
assert(Mark:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mark)as ->.
pose proof(reached_exit_clock _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
assert(Arenas:decoder_entry_room(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_ & S);rewrite(witness_decoder_scratch_pointer st u C At),Sp in S;injection S as <-;exact Cap. }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=guest_table) by exact(path_code _ _ (proj1 M) _ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(initialized_decoder_field_width start u field_state decode_call xs _ ls rt i e val (proj1 M)
(installed_root_constants input ctxt s0 k D) All Here Enter Seen Read). }
unfold tracked_word in *;rewrite(decoder_entry_frame start u t decode_call xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member (proj1 witness_nibble_key) _ _ _ _ C (proj2 witness_nibble_key) At))as G.
apply(witness_nibble_frame st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qz187b.

Module Qz187c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz458 Qz8d7 Qz3 Qz60f Qz2f2 Qz318 Qz459 Qz2db Qz332 Qz44a Qz45c Qz453 Qz18 Qze78 Qz67 Qz454 Qz3dc Qze1 Qz81 Qz5 Qze82 Qz12a6 Qz1e Qz44d Qz4f.

Open Scope N_scope.

Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(excluded_entry observe_account_witness arena_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness Qz332.writer_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness init_only)(functions guestAst)=true /\
excludes_site observe_account_witness init_only first_initializer=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example prologue_scratch_checker:
excludes_site sp_unsafe neutral prologue=true /\
check_live false prologue=true /\directly_safe prologue.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table.

Theorem prologue_witness_scratch_cap {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached prologue en after_block_read st ->scratch_order cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed & _ & _ & _ & Mark).
destruct prologue_scratch_checker as(Stable & Live & Safe).
exact(cap_reached_observer_order prologue en st cap after_block_read observe_account_witness
Closed Code Stable Live Safe Order Visit Mark).
Qed.

Theorem reached_account_witness_heap {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start after_block_read st ->heap_in_range st.
Proof.
intros Map Base Visit;destruct witness_observer_checked as(_ & Writers & Init & First & Mark).
exact(source_heap_region start st observe_account_witness after_block_read Map Base Writers Init
eq_refl eq_refl First Mark Visit).
Qed.
End Qz187c.

Module Qz187d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz458 Qz8d7 Qz3 Qz60f Qz2f2 Qz318 Qz459 Qz2db Qz332 Qz44a Qz45c Qz453 Qz18 Qze78 Qz67 Qz454 Qz3dc Qze1 Qz81 Qz5 Qze82 Qz12a6 Qz1e Qz44d Qz4f.

Open Scope N_scope.

Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(excluded_entry observe_account_witness arena_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness Qz332.writer_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness init_only)(functions guestAst)=true /\
excludes_site observe_account_witness init_only first_initializer=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz8eb Qz17c Qz1878 Qz187b Qz187c Qz5d5 Qz330 Qze97 Qz23 Qz450 Qz455 Qz1e Qz2db Qz44f Qz5 Qze3.
End Qz187d.

Module Qz187e.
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
Import Qz81 Qze1 Qz54 Qz3 Qz5 Qzdf Qz8f Qz173 Qz36d Qz8aa Qz1c6 Qzf0 Qz1 Qz18 Qz51 Qz50 Qz4a Qze3 Qz8b1 Qz8b0 Qzdc2 Qz8b2 Qz8af Qz899.
Open Scope N_scope.
Import Parameters.
Import Qz1e Qzf5 Qzf3e Qze45 Qz1ba Qz40 Qz1af Qz382 Qz36e Qze03 Qz328 Qzf3f Qzf40 Qz23 Qz5d5 Qz330 Qz2ac Qz897 Qz63 Qz2e0 Qz18.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf41 Qzf3d Qz46d Qz67 Qz4d Qz8c.
Lemma empty_restore {F}(s t:state 64 F)ret:
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(restore_body,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq restore_loop (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold restore_loop in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change (Cmp Lower (Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in *.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(journal_guard_live s w G n)as(snap & size & L & Q & Less).
unfold has_word in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite Sync in Q;injection Q as <-;rewrite w2n_n2w in Less;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma empty_restore_argument {F}(s t:state 64 F) arg:
code s=guest_table ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->state_frame t=state_frame s.
Proof.
intros C Size Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).

assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(restore_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(empty_restore en z rv);[exact(Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma empty_epilogue_state {F}(s t:state 64 F):
code s=guest_table ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(Qz46d.epilogue_call,s)=(None,t) ->state_frame t=state_frame s.
Proof.
intros C Size Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
cbv[function_body guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _ (fun x y v H=>falls_through_sound p eq_refl x y _ H) Body)as(mid & Choose & End)end.
assert(Same:state_frame mid=state_frame en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(empty_restore_argument en mid (gas_load(strlit "cur_cont")24) C Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;exact Same.
Qed.
End Qz187e.

Module Qz187f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf44 Qzf42 Qzf2e Qze93 Qze97.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz31e Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Lemma finish_route_reaches_epilogue {F}(iter site mid:state 64 F):
follows_route finish_edges frame_iteration iter finish_invocation site ->
evaluate(frame_step_select,before_selection iter)=(None,mid) ->
reached frame_iteration iter Qz46d.epilogue_call mid.
Proof.
intros(q1 & s1 & [= <-] & E1 & q2 & u & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & p & [= <-] & E4 & _) Step.
assert(S1:s1=before_selection iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad & _)|(_ & Eval)];[discriminate Bad|].
change(evaluate(frame_step_select,before_selection iter)=(None,u))in Eval;assert(Eq:u=mid)by(congruence);subst u.
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,p))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
eapply reached_child;[|apply seq_left_run];eapply reached_child;[|exact E4];eapply reached_child;[|exact E3];eapply reached_child;[|exact E2];eapply reached_child;[apply reached_root|exact E1].
Qed.
End Qz187f.
